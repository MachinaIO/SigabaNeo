#!/usr/bin/env python3
"""Check the MP12 fixed-point path, upstream fragments, PTX decoding and device runs."""

import argparse
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from decimal import Decimal, localcontext
from graphlib import TopologicalSorter
import os
from pathlib import Path
import random
import re
import sys
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
MXX = "474fd52a4a488f9ada5a2190889ebfa5bafbd3fb"
MASK = (1 << 64) - 1


def upstream(repo):
    def lines(filename):
        path = f"crates/backends/gpu/src/matrix/{filename}.cu"
        return subprocess.check_output(
            ["git", "-C", repo, "show", f"{MXX}:{path}"]
        ).splitlines(keepends=True)

    utils, ntt = lines("MatrixUtils"), lines("MatrixNTT")
    fragments = utils[402:414] + ntt[7:47] + ntt[130:152] + ntt[332:600] + ntt[832:910]
    source = (HERE / "mxx.cuh").read_bytes().splitlines(keepends=True)
    if source[7:-1] != fragments:
        raise ValueError(f"mxx.cuh differs from mxx {MXX}")
    print(f"Matched {len(fragments)} original lines from mxx {MXX}")


def cases():
    rng = random.Random(0x4D503132)
    for bucket in range(16):
        for w in (16, 1 << 52):
            for d in (0, 1, w - 1, w, 8*w - 1, 8*w, 8*w + 1):
                yield d, 1, 1, w, bucket
        for _ in range(8):
            a, b = rng.randrange(1, 1 << 63), rng.randrange(1, 1 << 63)
            w = 1 << rng.randrange(4, 35)
            yield rng.randrange(1 << 64, 1 << 76), a, b, w, bucket
        # The exact numerator can have nonzero bits in both 64-bit halves.
        yield (1 << 75) - 1, (1 << 63) - 1, (1 << 62) - 1, 1 << 12, bucket
        for d in ((1 << 97) - 1, 1 << 97, (1 << 101) - 1):
            yield d, 1 << 63, 1 << 63, 1 << 34, bucket


def fixed(tmp, lean):
    exe = tmp / "test_fixed_gpu"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall",
                    "-Wextra", "-Werror", "test_fixed_gpu.cpp", "-o", exe], cwd=HERE, check=True)
    inputs = list(cases())
    text = "".join(f"{d >> 64} {d & MASK} {a} {b} {w} {k}\n" for d, a, b, w, k in inputs)
    outputs = subprocess.check_output([exe], input=text, text=True).splitlines()
    if len(outputs) != len(inputs):
        raise ValueError("incomplete fixed-point test output")
    vectors = tmp / "vectors.txt"
    with localcontext() as ctx, vectors.open("w") as out:
        ctx.prec = 120
        pi = Decimal("3.141592653589793238462643383279502884197169399375105820974944592307816406286208998628034825342117067982148086513282306647")
        for (d, a, b, w, k), line in zip(inputs, outputs):
            r, t = (int(x, 16) for x in line.split())
            n, m = d*d, a*b*w*w
            if r != min(64 << 224, (n << 224) // m):
                raise ValueError(f"wrong quotient for {n}/{m}")
            prob = min(1, (1 << k) * (-pi * n / m).exp())
            if not 0 <= prob - Decimal(t) / (1 << 192) <= Decimal(1) / (1 << 190):
                raise ValueError(f"cutoff outside the error bound for {n}/{m} bucket {k}")
            print(n, m, k, r, t, file=out)
    print(f"Checked {len(inputs)} host cases against the real probabilities", flush=True)
    if lean:
        subprocess.run(["lake", "env", "lean", "--run", "tests/MP12.lean", vectors],
                       cwd=ROOT, check=True)


def nvcc(arch, base, digits):
    cmd = ["nvcc", "-std=c++17", "-O3", f"-arch={arch}", f"-DSIGABA_MP12_BASE={base}"]
    if digits is not None:
        cmd.append(f"-DSIGABA_MP12_DIGITS={digits}")
    return cmd


def compile_ptx(tmp, arch, base, digits):
    path = tmp / f"mp12-{base}-{digits}.ptx"
    cmd = nvcc(arch, base, digits) + ["-ptx", "mp12.cu", "-o", str(path)]
    subprocess.run(cmd, cwd=HERE, env=dict(os.environ, TMPDIR=str(tmp)), check=True)
    return path


def isolate(ptx, name, arch, tmp):
    # Include all reachable device functions in the checked entry.
    from check_gpu import extract_entry

    templates = {
        "ntt_forward": "raw_ntt_blocked_kernelILb1E",
        "ntt_inverse": "raw_ntt_blocked_kernelILb0E",
        "decision_first": "decision_kernelILb1E",
        "decision_refill": "decision_kernelILb0E",
    }
    symbol = templates.get(name, name + "_kernel")
    entries = re.findall(rb"^\.visible \.entry (\w+" + re.escape(symbol.encode()) + rb"\w*)\(", ptx, re.M)
    if len(entries) != 1:
        raise ValueError(f"expected a single {name} kernel")
    symbol = entries[0].decode()
    isolated = tmp / f"{name}.ptx"
    isolated.write_bytes(extract_entry(ptx, symbol))
    subprocess.run(["ptxas", f"-arch={arch}", isolated, "-o",
                    isolated.with_suffix(".cubin")], check=True)
    return symbol, isolated


def literals(manifest):
    """Map each selected build to its catalog artifacts, including compiler variants."""
    from check_gpu import sampler_entries

    files = HERE / "generated"
    result = {}
    for name in sorted(sampler_entries(manifest)):
        # The default profile has no merge launch. Its template comes from the split build.
        profile = (256, 4) if name == "combine" else (2, 31)
        result.setdefault(profile, {})[name] = name, files / f"{name}.ptx"
    for row in manifest["proofs"]["shared"].values():
        for v in row.get("compiled", {}).get("variants", []):
            base, digits, name = v["base"], v["digits"], v["entry"]
            path = files / "profiles" / f"{base}-{digits}" / f"{name}.ptx"
            result.setdefault((base, digits), {})[name] = v["stem"], path
    return result


def decode_ptx(tmp, arch, write, manifest):
    fixtures = literals(manifest)
    profiles = list(fixtures)
    if not write:
        profiles.append((4294967295, 60))
    for base, digits in profiles:
        path = compile_ptx(tmp, arch, base, digits)
        if arch == "sm_89":
            ptx = path.read_bytes()
            for name, (_, literal) in fixtures.get((base, digits), {}).items():
                symbol, isolated = isolate(ptx, name, arch, tmp)
                data = isolated.read_bytes()
                if write:
                    literal.parent.mkdir(parents=True, exist_ok=True)
                    if not literal.exists() or literal.read_bytes() != data:
                        literal.write_bytes(data)
                elif data != literal.read_bytes():
                    raise ValueError(f"{literal} differs from the compiled kernel")
                print(f"Checked sm_89 entry {symbol} at {base}/{digits}", flush=True)
        if not write:
            subprocess.run(["lake", "env", "lean", "--run", "tests/MP12.lean",
                            "--ptx", path], cwd=ROOT, check=True)


def check_certificates(tmp, units, jobs):
    """Build temporary Lean modules in dependency order with bounded parallelism."""
    path = subprocess.check_output(["lake", "env", "printenv", "LEAN_PATH"], cwd=ROOT, text=True)
    env = dict(os.environ, LEAN_PATH=str(tmp) + os.pathsep + path.strip())

    def build(name):
        imports, body = units[name]
        source = [f"import {dep}" for dep in imports]
        source.append("""namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Selected
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front
set_option maxHeartbeats 80000000
set_option maxRecDepth 500000
set_option cbv.maxSteps 60000000
attribute [local cbv_eval] commasStep
""")
        source.extend(body)
        source.append("end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Selected")
        file = tmp / f"{name}.lean"
        file.write_text("\n".join(source) + "\n")
        subprocess.run(["lean", "-s", "131072", "-R", tmp, "-o", file.with_suffix(".olean"), file],
                       env=env, cwd=ROOT, check=True)
        print(f"Checked {name}", flush=True)
        return name

    graph = TopologicalSorter({name: [dep for dep in deps if dep in units]
                               for name, (deps, _) in units.items()})
    graph.prepare()
    pending = set()
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        while graph.is_active():
            pending.update(pool.submit(build, name) for name in graph.get_ready())
            done, pending = wait(pending, return_when=FIRST_COMPLETED)
            for task in done:
                graph.done(task.result())


def certify(tmp, arch, base, digits, manifest, op, module, controller, jobs):
    """Prove that this build selects the entry bodies used by the controller."""
    ptx = compile_ptx(tmp, arch, base, digits).read_bytes()
    known = literals(manifest)
    program = manifest["proofs"]["shared"][op]["compiled"]
    units, source, proofs, args = {}, [], [], []
    imports = [f"SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.{module}"]
    single = base <= 64
    for name in program["entries"]:
        symbol, isolated = isolate(ptx, name, arch, tmp)
        data = isolated.read_bytes()
        prefix = "built_" + name
        args.append(prefix + "Art")
        declarations = [f'def {prefix}Text : String := include_str "{isolated.name}"',
                        f'def {prefix}Art : Artifact := ⟨"{symbol}", {prefix}Text.toUTF8⟩']
        # Even a reused proof must typecheck against the new symbol and bytes.
        for variants in known.values():
            if name in variants and variants[name][1].read_bytes() == data:
                stem = variants[name][0]
                source.extend(declarations)
                break
        else:
            stem = prefix
            unit = "Entry_" + name
            imports.append(unit)
            entry = f'{stem} from {prefix}Text entry "{symbol}" stage'
            parts = {"white": 3, "decision_refill": 4, "gadget": 5}.get(name)
            if parts:
                # Use the same proof boundaries as the archived device-call certificates.
                def stage(label):
                    return f'certify_ptx_calls {entry} "{label}" {parts}'

                defs, parse = unit + "Defs", unit + "Parse"
                steps = [unit + f"Steps{i}" for i in range(parts)]
                units[defs] = ["SigabaNeoStd.GPU.PTX.DecodeCallsGen"], declarations + [stage("defs")]
                units[parse] = [defs], [stage("parse")]
                for i, step in enumerate(steps):
                    units[step] = [parse], [stage(i)]
                units[unit] = steps, [stage("final")]
            else:
                units[unit] = (["SigabaNeoStd.GPU.PTX.DecodeGen"],
                               declarations + [f'certify_ptx {entry} "all" 1 native_args'])
        proof = stem + "_ptx_decoded"
        # Discharge the selector in Lean before comparing the large instruction
        # lists. Unfolding the conditional during unification can overflow the stack.
        if name in ("lift", "norm_v"):
            selector = "Lift.kernel" if name == "lift" else "Sum.NormV.selected"
            branch = "ite_eq_left" if single else "ite_eq_right"
            proof = f"(by rw [{selector}, {branch} (by decide)]; exact {proof})"
        elif name == "combine":
            proof = "(by intro h; exact (h (by decide)).elim)" if single else f"(fun _ => {proof})"
        proofs.append(proof)
    source.append(f"theorem checked : {controller}.Decoded {base} {digits} {' '.join(args)} :=")
    source.append("  ⟨" + ",\n   ".join(proofs) + "⟩")
    units["Selected"] = imports, source
    check_certificates(tmp, units, jobs)
    print(f"Proved all {controller} entry identities (base {base}, digits {digits})", flush=True)


def reject_invalid_profiles(tmp, arch):
    # A narrowing conversion could turn an invalid radix or width into 2 or 31.
    for base, digits in [(2, 30), (2, 61), (2, 2**32 + 31), (2**32 + 2, 31),
                         (2, 31.5), (2.5, 31)]:
        cmd = nvcc(arch, base, digits) + ["-ptx", "mp12.cu", "-o", tmp / "invalid.ptx"]
        result = subprocess.run(cmd, cwd=HERE, capture_output=True, text=True)
        if result.returncode == 0:
            raise ValueError(f"accepted invalid base {base} and digit count {digits}")
        if "static assertion" not in result.stderr:
            raise RuntimeError(result.stderr)
    print("Rejected invalid radices and digit counts", flush=True)


def device(tmp, arch, samples, lean):
    # At 64/60 and 65/6 the numbers of proposal components and correction
    # primes differ. The largest radix at width 60 exercises 59 extra draws.
    common = [(2, None), (3, 22), (10, None), (64, 60), (65, 6), (256, None),
              (65536, None), (2013265921, None), (4294967295, None), (2, 60),
              (4294967295, 60)]
    extra = [(2, 32), (5, 14), (16384, 7)]
    for src, profiles in [("test_gpu.cu", common), ("test_sampler.cu", common + extra)]:
        for base, digits in profiles:
            exe = tmp / f"{Path(src).stem}-{base}-{digits or 'min'}"
            cmd = nvcc(arch, base, digits) + ["-lineinfo", src, "-o", str(exe)]
            print(" ".join(cmd), flush=True)
            subprocess.run(cmd, cwd=HERE, check=True)
            subprocess.run([exe, str(samples)], check=True)
            # The comparator has no base or digit parameter.
            if lean and src == "test_gpu.cu" and (base, digits) == (2, None):
                rows = tmp / "prefix.txt"
                with rows.open("w") as out:
                    subprocess.run([exe, "--prefix"], stdout=out, check=True)
                subprocess.run(["lake", "env", "lean", "--run", "tests/MP12.lean",
                                "--prefix", rows], cwd=ROOT, check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mxx", type=Path, help="compare NTT and matrix code with mxx")
    parser.add_argument("--lean", action="store_true", help="check host results and any device comparisons against Lean")
    parser.add_argument("--ptx", action="store_true", help="compile and decode MP12 kernels in Lean")
    parser.add_argument("--certify-key", type=int, nargs=2, metavar=("BASE", "DIGITS"),
                        help="prove the specialized sm_89 TrapGen entries against the execution theorem")
    parser.add_argument("--certify-preimage", type=int, nargs=2, metavar=("BASE", "DIGITS"),
                        help="prove the specialized sm_89 SamplePre entries against the execution theorem")
    parser.add_argument("--jobs", type=int, default=3,
                        help="maximum concurrent Lean processes for entry certificates")
    parser.add_argument("--write-entries", action="store_true",
                        help="regenerate the sm_89 entry literals used by Lean with CUDA 13.1")
    parser.add_argument("--device", action="store_true", help="also build and run CUDA tests")
    parser.add_argument("--arch", default="sm_89", help="nvcc GPU architecture")
    parser.add_argument("--samples", type=int, default=3, help="samples per device profile")
    args = parser.parse_args()
    checks = [(args.certify_key, "mxx.trapdoor_sample", "KeyGeneration", "Keygen"),
              (args.certify_preimage, "mxx.preimage_sample", "Sampler", "Sampler")]
    selected = [check for check in checks if check[0]]
    if (args.write_entries or selected) and args.arch != "sm_89":
        parser.error("entry literals require --arch sm_89")
    for (base, digits), op, _, _ in selected:
        if not (2 <= base < 2**32 and 1 <= digits <= 60 and base**digits >= 2013265921):
            parser.error(f"invalid radix or digit count for {op}")
    if args.jobs < 1:
        parser.error("--jobs must be positive")
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.mxx:
        upstream(args.mxx)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        fixed(tmp, args.lean)
        if args.ptx or args.write_entries or selected:
            sys.path.insert(0, str(HERE.parents[1] / "cuda"))
            from check_gpu import ROOT as catalog, read_catalog
            manifest = read_catalog(catalog)
            if args.ptx or args.write_entries:
                decode_ptx(tmp, args.arch, args.write_entries, manifest)
            for profile, op, module, controller in selected:
                certify(tmp, args.arch, *profile, manifest, op, module, controller, args.jobs)
        if args.ptx:
            reject_invalid_profiles(tmp, args.arch)
        if args.device:
            device(tmp, args.arch, args.samples, args.lean)


if __name__ == "__main__":
    main()
