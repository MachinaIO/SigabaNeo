#!/usr/bin/env python3
"""Check the MP12 fixed-point path, upstream fragments, PTX decoding and device runs."""

import argparse
from decimal import Decimal, localcontext
import os
from pathlib import Path
import random
import re
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[4]
UPSTREAM_COMMIT = "474fd52a4a488f9ada5a2190889ebfa5bafbd3fb"
MASK = (1 << 64) - 1


def upstream(repo):
    def lines(filename):
        path = f"crates/backends/gpu/src/matrix/{filename}.cu"
        return subprocess.check_output(
            ["git", "-C", repo, "show", f"{UPSTREAM_COMMIT}:{path}"]
        ).splitlines(keepends=True)

    utils, ntt = lines("MatrixUtils"), lines("MatrixNTT")
    fragments = utils[402:414] + ntt[7:47] + ntt[130:152] + ntt[332:600] + ntt[832:910]
    source = (HERE / "transforms.cuh").read_bytes().splitlines(keepends=True)
    # Only the descriptor namespace and the optional HIP switch differ.
    fragments = [re.sub(rb"\b\w+RawMatrixLimb\b", b"RawMatrixLimb",
                        re.sub(rb"\b\w+_GPU_BACKEND_HIP\b", b"SIGABA_GPU_BACKEND_HIP", line))
                 for line in fragments]
    if source[7:-1] != fragments:
        raise ValueError(f"transforms.cuh differs from upstream {UPSTREAM_COMMIT}")
    print(f"Matched {len(fragments)} original lines from upstream {UPSTREAM_COMMIT}")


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


def nvcc(arch):
    return ["nvcc", "-std=c++17", "-O3", f"-arch={arch}"]


def decode_ptx(tmp, arch, write):
    path = tmp / "mp12.ptx"
    env = dict(os.environ, TMPDIR=str(tmp))
    subprocess.run(nvcc(arch) + ["-ptx", "mp12.cu", "-o", path], cwd=HERE, env=env, check=True)
    subprocess.run(["ptxas", f"-arch={arch}", path, "-o", tmp / "mp12.cubin"], check=True)
    subprocess.run(["lake", "env", "lean", "--run", "tests/MP12Ptx.lean", path], cwd=ROOT, check=True)
    if arch == "sm_89":
        literal = HERE / "generated/mp12.ptx"
        if write:
            literal.write_bytes(path.read_bytes())
        elif path.read_bytes() != literal.read_bytes():
            raise ValueError(f"{literal} differs from the compiled module")


def device(tmp, arch, samples, lean):
    # At 64/60 and 65/6 the numbers of proposal components and correction
    # primes differ. The largest radix at width 60 exercises 59 extra draws.
    common = [(2, None), (3, 22), (10, None), (64, 60), (65, 6), (256, None),
              (65536, None), (2013265921, None), (4294967295, None), (2, 60),
              (4294967295, 60)]
    extra = [(2, 32), (5, 14), (16384, 7)]
    for src, cases in [("test_gpu.cu", common), ("test_sampler.cu", common + extra)]:
        exe = tmp / Path(src).stem
        cmd = nvcc(arch) + ["-lineinfo", src, "-o", str(exe)]
        subprocess.run(cmd, cwd=HERE, check=True)
        for base, digits in cases:
            if digits is None:
                digits = 1
                while base**digits < 2013265921:
                    digits += 1
            args = [exe, str(samples), str(base), str(digits)]
            if src == "test_sampler.cu":
                args.extend(["1024", "2013265921"])
            subprocess.run(args, check=True)
            # The comparator has no base or digit parameter.
            if lean and src == "test_gpu.cu" and (base, digits) == (2, 31):
                rows = tmp / "prefix.txt"
                with rows.open("w") as out:
                    subprocess.run([exe, "--prefix"], stdout=out, check=True)
                subprocess.run(["lake", "env", "lean", "--run", "tests/MP12.lean",
                                "--prefix", rows], cwd=ROOT, check=True)

    # Run the same binary with ordered public CRT bases of different sizes.
    large = 1152921504606584833
    other = 576460752301785089
    many = [p for p in range(17, 4096, 16) if all(p % d for d in range(2, int(p**0.5)+1))][:64]
    assert len(many) == 64
    for base, digits, degree, primes in [
            (3, 5, 2, [17, 97]), (4096, 1, 8, many), (2, 60, 128, [large, other]),
            (1024, 6, 256, [other, large]), (256, 8, 2048, [large, 1125899904679937, 2013265921]),
            (1 << 30, 2, 8192, [large, other])]:
        subprocess.run([tmp / "test_sampler", str(samples), str(base), str(digits),
                        str(degree), *map(str, primes)], check=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="compare NTT and matrix code with upstream")
    parser.add_argument("--lean", action="store_true", help="check host results and any device comparisons against Lean")
    parser.add_argument("--ptx", action="store_true", help="compile and decode MP12 kernels in Lean")
    parser.add_argument("--write-ptx", action="store_true",
                        help="refresh the single sm_89 module using CUDA 13.1")
    parser.add_argument("--device", action="store_true", help="also build and run CUDA tests")
    parser.add_argument("--arch", default="sm_89", help="nvcc GPU architecture")
    parser.add_argument("--samples", type=int, default=3, help="samples per device profile")
    args = parser.parse_args()
    if args.write_ptx and args.arch != "sm_89":
        parser.error("--write-ptx requires --arch sm_89")
    if args.samples < 1:
        parser.error("--samples must be positive")
    if args.upstream:
        upstream(args.upstream)
    with tempfile.TemporaryDirectory() as directory:
        tmp = Path(directory)
        fixed(tmp, args.lean)
        if args.lean and not (args.ptx or args.write_ptx):
            subprocess.run(["lake", "env", "lean", "--run", "tests/MP12Ptx.lean",
                            HERE / "generated/mp12.ptx"], cwd=ROOT, check=True)
        if args.ptx or args.write_ptx:
            exe = tmp / "parameters"
            subprocess.run(nvcc(args.arch) + ["test_parameters.cu", "-o", exe], cwd=HERE, check=True)
            rows = tmp / "parameters.txt"
            with rows.open("w") as out:
                subprocess.run([exe], stdout=out, check=True)
            subprocess.run(["lake", "env", "lean", "--run", "tests/MP12Parameters.lean", rows],
                           cwd=ROOT, check=True)
            decode_ptx(tmp, args.arch, args.write_ptx)
        if args.device:
            device(tmp, args.arch, args.samples, args.lean)


if __name__ == "__main__":
    main()
