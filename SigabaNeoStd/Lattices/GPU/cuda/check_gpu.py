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
    return json.loads((root / "mxx.json").read_text())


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
    """Select a kernel with the target header and the shared symbols it uses."""
    header = re.search(rb"^\.version [^\n]+\n\.target [^\n]+\n\.address_size 64\n", ptx, re.M)[0]
    entry = re.search(rb"^\.visible \.entry " + re.escape(symbol.encode()) + rb"\(.*?^}\n", ptx, re.M | re.S)[0]
    external = b"".join(
        line for line in re.findall(rb"^\.extern [^\n]+\n", ptx, re.M)
        if re.search(rb"\b" + re.escape(line.split()[-1].split(b"[")[0]) + rb"\b", entry)
    )
    return header + external + entry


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


def proof_index(manifest):
    groups = manifest["proofs"]
    shared = groups["shared"]
    entries = {op for module in manifest["modules"] for item in module["entries"]
               for op in [item["opId"], *item.get("aliases", [])]}
    require(not any(map(scheme_specific, entries)), "unexpected scheme-specific CUDA binding")
    require(not (groups["additional"].keys() & shared.keys()), "repeated IR declaration")
    for group in groups.values():
        for name, proof in group.items():
            require(not scheme_specific(name), name)
            require(proof["bindings"] and set(proof["bindings"]) <= entries, name)
            stem = proof["certificate"].removesuffix("_correct")
            require(stem + "_correct" == proof["certificate"], name)
            if name.endswith("_sample") or name.endswith(".coin_tile"):
                require(proof.get("distribution") == stem + "_distribution", name)


def check(args, tmp, root, manifest, *, project=PROJECT, lean_args=()):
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
                        *lean_args, "--images", tmp], cwd=project, check=True)
    if args.export:
        out = args.export
        (out / "ptx").mkdir(exist_ok=True, parents=True)
        for path in {tmp / Path(e["path"]).name for e in entries.values()}:
            (out / "ptx" / path.name).write_bytes(path.read_bytes())
        data = {"opcodes": list(entries.values())}
        (out / "kernels.json").write_text(json.dumps(data, indent=2) + "\n")
    print(f"Checked {len(manifest['sources'])} sources, {len(manifest['modules'])} PTX modules, "
          f"{len(entries)} ABI-v1 entries, {len(native)} native entries and "
          f"{len(manifest['proofs']['shared'])} shared IR mappings.")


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
    require(len(profiles) == 30, "expected 30 shared IR profiles in the standard library")
    if args.mxx:
        require(set(profiles) <= shared_ids(args.mxx, manifest), "unregistered shared IR profile")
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
