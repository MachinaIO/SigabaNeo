#!/usr/bin/env python3
"""Check mxx CUDA sources and generated PTX loaded by Lean, and optionally export or rebuild them."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[3]


def read_catalog(root):
    def unique(pairs):
        fields = dict(pairs)
        if len(fields) != len(pairs):
            raise ValueError("duplicate catalog key")
        return fields

    return json.loads((root / "mxx.json").read_text(), object_pairs_hook=unique)


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_bytes(repo, rev, path):
    return subprocess.check_output(["git", "-C", repo, "show", f"{rev}:{path}"])


def module_name(module):
    src = Path(module["source"])
    return src.stem + (".clean.ptx" if src.parent.name == "ops" else ".ptx")


def lean_module(module, root):
    name = module["artifact"]
    filename = module_name(module)
    ptx = (root / "generated" / filename).read_bytes()
    require(digest(ptx) == module["sha256"], f"PTX digest changed in {name}")
    symbols = {e["symbol"] for e in module["entries"]}
    found = re.findall(rb"^\.visible \.entry (\w+)\(", ptx, re.M)
    require(sorted(s.encode() for s in symbols) == sorted(found), f"entry set changed in {name}")
    return ptx


def rebuild(module, ptx, tmp, root):
    src = root / module["source"]
    flags = module["flags"]
    target = tmp / f"{src.stem}.ptx"
    subprocess.run(["nvcc", "-ptx", *flags, src, "-o", target], check=True)
    built = target.read_bytes()
    if module.get("trimFinalBlank"):
        built = built.rstrip() + b"\n"
    elif module["artifact"] == "Lattice":
        # The mxx CUDA 13.1 driver compatibility step in scripts/build_ptx.sh.
        built = built.replace(b".version 9.1\n", b".version 9.0\n")
    elif src.parent.name == "ops":
        # mxx's word kernels use the *.clean.ptx artifact format.
        lines = (line.rstrip() for line in built.splitlines())
        built = b"\n".join(line for line in lines if line and not line.lstrip().startswith(b"//")) + b"\n"
    require(built == ptx, f"{src.name} rebuilt as {digest(built)}, expected {digest(ptx)}")
    target.write_bytes(ptx)
    subprocess.run(["ptxas", flags[0], target, "-o", target.with_suffix(".cubin")], check=True)


def extract_entry(ptx, symbol):
    """Keep the kernel, its reachable device functions and their shared symbols."""
    header = re.search(rb"^\.version [^\n]+\n\.target [^\n]+\n\.address_size 64\n", ptx, re.M)[0]
    entry = re.search(rb"^\.visible \.entry " + re.escape(symbol.encode()) + rb"\(.*?^}\n", ptx, re.M | re.S)[0]
    # nvcc emits a prototype before the entry and the body after it.
    # Preserve both, including the original names of call frames and labels.
    call = re.compile(rb"\bcall(?:\.uni)?\s+(?:\([^)]*\),\s*)?(\w+)\s*,")
    pending = set(call.findall(entry))
    declarations = definitions = b""
    if pending:
        functions = {}
        for m in re.finditer(rb"^\.func[ \t]+(?:\([^)]*\)\s+)?(\w+)\s*\([^)]*\)\s*(?:;\n|{.*?^}\n)",
                             ptx, re.M | re.S):
            functions.setdefault(m[1], []).append(m[0])
        used = set()
        while pending:
            name = pending.pop()
            require(name in functions, f"missing device function {name!r} for {symbol}")
            used.add(name)
            for part in functions[name]:
                pending.update(set(call.findall(part)) - used)
        for name, parts in functions.items():
            if name in used:
                for part in parts:
                    if part.endswith(b";\n"):
                        declarations += part
                    else:
                        definitions += part
    shared = b"".join(
        line for line in re.findall(rb"^(?:\.extern |\.shared )[^\n]+\n", ptx, re.M)
        if re.search(rb"\b" + re.escape(line.split()[-1].split(b"[")[0]) + rb"\b", entry + definitions)
    )
    return header + declarations + shared + entry + definitions


def pr_entries(repo, module, ptx, meta):
    """Check each retained kernel against PR 181, including its PTX control flow."""
    folder = Path(meta["source"]).parent
    original = git_bytes(repo, meta["commit"], folder / "ptx/lattice_ir_abi_v1.ptx")
    index = json.loads(git_bytes(repo, meta["commit"], folder / "kernels.json"))["opcodes"]
    expected = {e["opId"]: e for e in index if not scheme_specific(e["opId"])}
    actual = {e["opId"]: e for e in module["entries"]}
    require(actual.keys() == expected.keys() | {"mxx.row_dot_product"}, "unexpected ABI-v1 subset")

    def body(data, symbol):
        code = extract_entry(data, symbol)
        # Removing other kernels renumbers the per-function nvcc label prefix.
        # A single prefix must cover all definitions and all references.
        prefixes = set(re.findall(rb"\$L__BB[0-9]+_", code))
        require(len(prefixes) <= 1, f"ambiguous local labels in {symbol}")
        return re.sub(rb"\$L__BB[0-9]+_", b"$L__BB_", code)

    for op, item in actual.items():
        symbol = item["symbol"]
        if op == "mxx.row_dot_product":
            # Reuse the two-row multiply-accumulate implementation as an inner product.
            ref = next(e for e in index if e["symbol"] == "mxx_bgv_ks_mul_rns64")
        else:
            ref = expected[op]
        require(ref["backend"] == "ptx" and ref["symbol"] == symbol and
                ref["path"] == "ptx/lattice_ir_abi_v1.ptx" and ref["sha256"] == digest(original), op)
        require(body(ptx, symbol) == body(original, symbol), f"{symbol} differs from mxx")


def scheme_specific(op):
    return op.startswith(("mxx.bgv_", "mxx.tfhe_", "tfhe.", "bgv."))


def proof_entries(module, ptx, tmp, build, root):
    """Check the literal loaded by each Lean decoder. Share one entry among its aliases."""
    src = module_name(module)
    multi = len(module["entries"]) > 1
    out = {}
    for item in module["entries"]:
        symbol = item["symbol"]
        if multi and "standalone" not in item:
            continue
        name = item.get("standalone", module["artifact"])
        binding = item.get("decl", name[0].lower() + name[1:] + "Art")
        literal = f'include_str ".." / "cuda" / "generated" / "{src}"'
        data = ptx
        if multi:
            literal = f'ptx_entry "{symbol}" from ({literal})'
            data = extract_entry(ptx, symbol)
        (tmp / (name + "Text.ptx")).write_bytes(data)
        file = root.parent / "Artifacts" / f"{name}.lean"
        code = " ".join(file.read_text().split())
        require(f"def {name}Text : String := {literal}" in code, f"changed text for {symbol}")
        require(f'def {binding} : Artifact := ⟨"{symbol}", {name}Text.toUTF8⟩' in code,
                f"changed binding for {symbol}")
        out[symbol] = data
        if multi and build:
            subprocess.run(["ptxas", module["flags"][0], tmp / (name + "Text.ptx"), "-o",
                            tmp / (symbol + ".cubin")], check=True)
    return out


def shared_ids(repo, manifest):
    commit = manifest["sources"]["lattice_ir_abi_v1.cu"]["commit"]
    ops = git_bytes(repo, commit, "irs/lattice-ir/LatticeIR/Op.lean").decode()
    identifiers = set(re.findall(r'^[ ]*\| \.\w+\s*=> "(mxx\.\w+)"', ops, re.M))
    return {op for op in identifiers if not scheme_specific(op)}


def sampler_entries(manifest):
    """All kernels used by the two default MP12 controllers, counting shared entries once."""
    return {op for proof in manifest["proofs"]["shared"].values() if "compiled" in proof
            for op in proof["compiled"]["entries"]}


def proof_index(manifest):
    groups = manifest["proofs"]
    shared = groups["shared"]
    entries = {op for module in manifest["modules"] for item in module["entries"]
               for op in [item["opId"], *item.get("aliases", [])]}
    require(not any(map(scheme_specific, entries)), "unexpected scheme-specific CUDA binding")
    require(not (groups["additional"].keys() & shared.keys()), "repeated IR declaration")
    controllers = {"mxx.trapdoor_sample": "Keygen", "mxx.preimage_sample": "Sampler"}
    require(shared.keys() >= controllers.keys(), "missing MP12 sampler")
    for group in groups.values():
        for name, proof in group.items():
            require(not scheme_specific(name), name)
            if name in controllers:
                # Each sampler is a sequence of native launches with its own calling convention.
                require(group is shared and name not in entries, name)
                require(set(proof) == {"tapeModel", "agreement", "distribution", "compiled"}, name)
                program = proof["compiled"]
                require((program["base"], program["digits"]) == (2, 31), name)
                ns = "Trapdoor.Compiled." + controllers[name]
                parts = name.removeprefix("mxx.").split("_")
                require(program["execution"] == ns + "." + parts[0], name)
                require(program["readbackLaw"] == ns + ".distribution", name)
                kernels = program["entries"]
                require(kernels and len(kernels) == len(set(kernels)), name)
                variants = program.get("variants", [])
                require(len({v["stem"] for v in variants}) == len(variants), name)
                for v in variants:
                    require(v["entry"] in kernels and re.fullmatch(r"[a-z][a-z0-9_]*", v["stem"]), name)
                    require(2 <= v["base"] < 2**32 and 1 <= v["digits"] <= 60 and
                            v["base"]**v["digits"] >= 2013265921, name)
                stem = "Trapdoor." + parts[0] + "Sample"
                require(proof["agreement"] == stem + "_correct", name)
            else:
                require("compiled" not in proof and "tapeModel" not in proof, name)
                require(proof["bindings"] and set(proof["bindings"]) <= entries, name)
                stem = proof["certificate"].removesuffix("_correct")
                require(stem + "_correct" == proof["certificate"], name)
            if name.endswith("_sample") or name.endswith(".coin_tile"):
                require(proof.get("distribution") == stem + "_distribution", name)
    generated = ROOT.parent / "Trapdoor" / "cuda" / "generated"
    # The two-component path has its own base-256 entry proof.
    require({p.stem for p in generated.glob("*.ptx")} == sampler_entries(manifest) | {"combine"},
            "unexpected MP12 kernel set")


def check(args, tmp, root, manifest):
    """Check the CUDA sources, generated images and bindings owned by one package."""
    proof_index(manifest)
    sources = {str(p.relative_to(root)) for ext in ("*.cu", "*.cuh") for p in root.rglob(ext)}
    require(sources == manifest["sources"].keys(), "CUDA source set does not match the catalog")
    for dst, meta in manifest["sources"].items():
        data = (root / dst).read_bytes()
        require(digest(data) == meta["sha256"], f"{dst} changed")
        if args.mxx and "fragments" in meta:
            def fragment(spec):
                if isinstance(spec, str):
                    return spec.encode()
                path, lo, hi = spec
                src = git_bytes(args.mxx, meta["commit"], path)
                return b"".join(src.splitlines(keepends=True)[lo-1:hi])
            require(data == b"".join(map(fragment, meta["fragments"])), dst)
        elif args.mxx:
            require(data == git_bytes(args.mxx, meta["commit"], meta["source"]), dst)
    generated = {p.name for p in (root / "generated").glob("*.ptx")}
    require(generated == set(map(module_name, manifest["modules"])), "unexpected generated PTX")
    entries = {}
    native = set()
    for module in manifest["modules"]:
        src = manifest["sources"][module["source"]]
        path = Path(src.get("source", module["source"]))
        is_word = path.parent.name == "ops"
        module_dir = path.parent.parent if is_word else path.parent
        filename = module_name(module)
        ptx = lean_module(module, root)
        if args.mxx and module["artifact"] == "Lattice":
            pr_entries(args.mxx, module, ptx, src)
        elif args.mxx and "fragments" not in src:
            if "ptxLiteral" in module:
                code = git_bytes(args.mxx, src["commit"], module["ptxLiteral"])
                if b'ptxChars r#"' in code:
                    original = code.split(b'ptxChars r#"')[1].split(b'"#')[0]
                else:
                    literal = next(line.split(b":= ", 1)[1] for line in code.splitlines()
                                   if line.startswith(b"def source :="))
                    original = json.loads(literal).encode()
            else:
                original = git_bytes(args.mxx, src["commit"], module_dir / "ptx" / filename)
            require(original == ptx, f"{filename} differs from mxx")
        if args.rebuild:
            rebuild(module, ptx, tmp, root)
        images = proof_entries(module, ptx, tmp, args.rebuild, root)
        for item in module["entries"]:
            symbol = item["symbol"]
            if symbol not in images:
                require(re.fullmatch(r"mxx_rns_mod_(up|down)_p[1-4]_64", symbol), symbol)
                continue
            image = images[symbol]
            target = symbol + ".ptx" if len(module["entries"]) > 1 else filename
            if args.export:
                (tmp / target).write_bytes(image)
            for op in [item["opId"], *item.get("aliases", [])]:
                if module.get("nativeArgs"):
                    variant = op, item.get("wordBytes")
                    require(variant not in native, f"duplicate native variant {variant}")
                    native.add(variant)
                    continue
                require(op not in entries, f"duplicate ABI-v1 opcode {op}")
                entries[op] = dict(opId=op, backend="ptx", path="ptx/" + target,
                                   symbol=symbol, sha256=digest(image))
    if args.lean:
        subprocess.run(["lake", "env", "lean", "--run", PROJECT / "tests/GPU.lean",
                        "--images", tmp], cwd=PROJECT, check=True)
    if args.export:
        out = args.export
        (out / "ptx").mkdir(exist_ok=True, parents=True)
        for path in {tmp / Path(e["path"]).name for e in entries.values()}:
            (out / "ptx" / path.name).write_bytes(path.read_bytes())
        data = {"opcodes": list(entries.values())}
        (out / "kernels.json").write_text(json.dumps(data, indent=2) + "\n")
    profiles = manifest["proofs"]["shared"]
    controllers = sum("compiled" in proof for proof in profiles.values())
    print(f"Checked {len(manifest['sources'])} sources, {len(manifest['modules'])} PTX modules, "
          f"{len(entries)} ABI-v1 entries, {len(native)} native entries and "
          f"{len(profiles)} shared IR mappings ({len(profiles)-controllers} kernel or controller certificates, "
          f"{controllers} MP12 launch sequences).")


def parse_args(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--mxx", type=Path, help="compare with original Git objects in an mxx checkout")
    parser.add_argument("--rebuild", action="store_true", help="run CUDA 13.1 nvcc and ptxas")
    parser.add_argument("--lean", action="store_true", help="compare every PTX literal with its built Lean definition")
    parser.add_argument("--export", type=Path, help="export the exact PTX checked here and kernels.json")
    return parser.parse_args()


def main():
    args = parse_args(__doc__)
    manifest = read_catalog(ROOT)
    profiles = manifest["proofs"]["shared"]
    require(len(profiles) == 32, "expected 32 shared IR profiles in the standard library")
    if args.mxx:
        require(shared_ids(args.mxx, manifest) == set(profiles), "unexpected shared IR coverage")
        pr = manifest["sources"]["lattice_ir_abi_v1.cu"]["commit"]
        current = manifest["sources"]["ops/extract.cu"]["commit"]
        shared = git_bytes(args.mxx, current, "irs/lattice-ir/LatticeIR/Op.lean").decode()
        audit = git_bytes(args.mxx, current, "schemes/fhe/tfhe/audit/TfhePtxAudit.lean").decode()
        rns = git_bytes(args.mxx, current, "schemes/fhe/bgv/Bgv/Encoding.lean").decode()
        for module in manifest["modules"]:
            src = manifest["sources"][module["source"]]
            for item in module["entries"]:
                if "fragments" in src and module["artifact"] != "Lattice":
                    for op in [item["opId"], *item.get("aliases", [])]:
                        require('"' + op + '"' in shared, op)
                    continue
                if src["commit"] == pr:
                    if "irId" in item:
                        require('"' + item["irId"] + '"' in shared, item["irId"])
                    continue
                for op in [item["opId"], *item.get("aliases", [])]:
                    if item["symbol"].startswith("bgv_"):
                        require('"' + op + '"' in rns, op)
                    else:
                        require('"' + op + '"' in shared and 'opId := "' + op + '"' in audit, op)
    with tempfile.TemporaryDirectory() as tmpdir:
        check(args, Path(tmpdir), ROOT, manifest)


if __name__ == "__main__":
    main()
