#!/usr/bin/env python3
"""Check or export the runtime CUDA module and audit a chosen GPU submission."""

import argparse
import hashlib
import json
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from gpu_runtime import KERNELS, export_manifest, extract_entry, runtime_bindings

ROOT = Path(__file__).resolve().parent
PROJECT = ROOT.parents[3]
IR_REV = "3f183da88fa25da2e48ae7aa663cdf12973c315c"
FLAGS = ["-arch=sm_80", "-std=c++17", "-O3"]


def read_catalog(root):
    def unique(pairs):
        fields = dict(pairs)
        if len(fields) != len(pairs):
            raise ValueError("duplicate catalog key")
        return fields

    return json.loads((root / "catalog.json").read_text(), object_pairs_hook=unique)


def require(test, message):
    if not test:
        raise ValueError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def shared_ids(repo):
    """Compare operation names independently of the upstream namespace."""
    path = "irs/lattice-ir/LatticeIR/Op.lean"
    ops = subprocess.check_output(["git", "-C", repo, "show", f"{IR_REV}:{path}"], text=True)
    names = re.findall(r'^\s*\| \.\w+\s*=> "\w+\.(\w+)"', ops, re.M)
    return {"lattice." + op for op in names if not op.startswith(("bgv_", "tfhe_"))}


def runtime_sources(root):
    files = sorted(p for ext in ("*.cu", "*.cuh") for p in root.rglob(ext))
    require(all(p == root / "runtime.cu" or root / "runtime" in p.parents for p in files),
            "unexpected CUDA source outside runtime")
    return {str(p.relative_to(root)): digest(p.read_bytes()) for p in files}


def runtime_module(root, meta):
    require(set(meta) == {"artifact", "source", "flags", "sources", "sha256", "bindings"}
            and meta["source"] == "runtime.cu" and meta["artifact"] == "Runtime"
            and meta["flags"] == FLAGS,
            "invalid runtime module metadata")
    require(meta["sources"] == runtime_sources(root), "runtime source drift")
    require(meta["bindings"] == runtime_bindings(), "runtime dispatch drift")
    path = root / "generated" / "runtime.ptx"
    require(list((root / "generated").rglob("*.ptx")) == [path], "unexpected PTX module")
    data = path.read_bytes()
    require(meta["sha256"] == digest(data), "runtime PTX digest changed")
    symbols = re.findall(rb"^\.visible \.entry (\w+)\(", data, re.M)
    require(sorted(x.decode() for x in symbols) == sorted(set(KERNELS.values())),
            "unexpected runtime entry set")
    return data


def compile_runtime(root, tmp):
    target = tmp / "runtime.ptx"
    subprocess.run(["nvcc", "-ptx", *FLAGS, root / "runtime.cu", "-o", target], check=True)
    data = target.read_bytes().rstrip() + b"\n"
    target.write_bytes(data)
    subprocess.run(["ptxas", FLAGS[0], target, "-o", tmp / "runtime.cubin"], check=True)
    symbols = re.findall(rb"^\.visible \.entry (\w+)\(", data, re.M)
    require(sorted(x.decode() for x in symbols) == sorted(set(KERNELS.values())),
            "unregistered runtime kernel")
    return data


def update_runtime(root, manifest, data):
    meta = dict(source="runtime.cu", flags=FLAGS, artifact="Runtime",
                sources=runtime_sources(root), sha256=digest(data), bindings=runtime_bindings())
    path = root / "catalog.json"
    require(read_catalog(root) == manifest, "catalog changed during runtime build")
    manifest["runtime"] = meta
    # Lake's module trace does not track the file read by include_str.
    # Change the source trace with the PTX. The audit compares the actual literals.
    images = root.parent / "Runtime" / "Images.lean"
    bindings, count = re.subn(r"(?m)^-- runtime.ptx sha256 [a-f0-9]{64}$",
                              "-- runtime.ptx sha256 " + meta["sha256"], images.read_text())
    require(count == 1, "expected one runtime PTX stamp in Images.lean")
    (root / "generated" / "runtime.ptx").write_bytes(data)
    path.write_text(json.dumps(manifest, indent=2) + "\n")
    images.write_text(bindings)


def export_runtime(root, out, meta, data):
    (out / "ptx").mkdir(exist_ok=True, parents=True)
    (out / "ptx" / "runtime.ptx").write_bytes(data)
    for path in ("gpu_runtime.py", "gpu_driver.py"):
        shutil.copyfile(root / path, out / path)
    info = export_manifest(meta["sha256"])
    (out / "kernels.json").write_text(json.dumps(info, indent=2) + "\n")


def check(args, tmp, root, manifest):
    shared = check_dispatch(root, manifest)
    if args.upstream:
        require(shared_ids(args.upstream) == shared, "unexpected shared IR coverage")
    if args.update_runtime or args.rebuild:
        built = compile_runtime(root, tmp)
        if args.update_runtime:
            update_runtime(root, manifest, built)
    runtime = manifest["runtime"]
    data = runtime_module(root, runtime)
    if args.rebuild:
        require(built == data, f"rebuilt PTX is {digest(built)}, expected {digest(data)}")
        for name in sorted(set(KERNELS.values())):
            entry = tmp / f"{name}.ptx"
            entry.write_bytes(extract_entry(data, name))
            subprocess.run(["ptxas", FLAGS[0], entry, "-o", entry.with_suffix(".cubin")], check=True)
    if args.lean:
        run = ["lake", "env", "lean", "-s", "131072", "--run", PROJECT / "tests/GPU.lean"]
        subprocess.run([*run, "--self-test"], cwd=PROJECT, check=True)
        subprocess.run([*run, "--submission", *args.submission], cwd=PROJECT, check=True)
    if args.export:
        export_runtime(root, args.export, runtime, data)
    print(f"Checked {len(shared)} shared opcodes, {len(runtime['bindings'])} runtime bindings, "
          f"{len(set(KERNELS.values()))} runtime entries and {len(manifest['controllers'])} controllers.")
    if not args.lean:
        print("No submission verdict requested.")


def parse_args(description):
    parser = argparse.ArgumentParser(description=description)
    parser.add_argument("--upstream", type=Path, help="compare shared IR operation names with the upstream checkout")
    parser.add_argument("--rebuild", action="store_true", help="run CUDA 13.1 nvcc and ptxas")
    parser.add_argument("--lean", action="store_true", help="audit the requested submission at every index")
    parser.add_argument("--submission", nargs=6,
                        metavar=("OWNER", "SUBMISSION", "PROOF_MODULE", "BACKEND", "IMAGES", "THEOREM"),
                        help="bind the audit to a closed submission and GPU proof")
    parser.add_argument("--export", type=Path, help="export runtime PTX, launch planner and kernels.json")
    parser.add_argument("--update-runtime", action="store_true", help="regenerate runtime PTX and its manifest")
    args = parser.parse_args()
    if args.lean != bool(args.submission):
        parser.error("--lean requires --submission OWNER SUBMISSION PROOF_MODULE BACKEND IMAGES THEOREM")
    return args


def check_dispatch(root, manifest):
    """Check source coverage only. The Lean audit never consults these mappings."""
    require(set(manifest) == {"sharedOps", "controllers", "runtime"}, "unexpected catalog fields")
    shared_ops = set(manifest["sharedOps"])
    require(len(shared_ops) == len(manifest["sharedOps"]) == 32, "unexpected shared opcode set")
    native = root.parent / "Trapdoor"
    controllers = manifest["controllers"]
    functions = re.findall(r"^cudaError_t (\w+)\(", (native / "cuda/mp12.cu").read_text(), re.M)
    require(controllers == {"lattice.trapdoor_sample": ["prepare"],
                            "lattice.preimage_sample": ["propose", "refine_once", "finish"]}
            and controllers.keys() <= shared_ops and
            sorted(f for steps in controllers.values() for f in steps) == sorted(functions),
            "native CUDA controller coverage changed")
    module_hash = digest((native / "cuda/generated/mp12.ptx").read_bytes())
    source = (native / "Compiled/Source.lean").read_text()
    require(re.findall(r"^SHA256 (\w+)$", source, re.M) == [module_hash], "native PTX digest changed")
    implementations = runtime_bindings()
    require(all((op in implementations) != (op in controllers) for op in shared_ops),
            "each shared operation requires exactly one runtime driver")
    require(KERNELS["gaussian_sample"] != KERNELS["cbd_sample"], "Gaussian/CBD alias")
    return shared_ops


def main():
    args = parse_args(__doc__)
    with tempfile.TemporaryDirectory() as tmpdir:
        check(args, Path(tmpdir), ROOT, read_catalog(ROOT))


if __name__ == "__main__":
    try:
        main()
    except subprocess.CalledProcessError as failure:
        # The checker/compiler already printed the diagnostic.
        raise SystemExit(failure.returncode) from None
