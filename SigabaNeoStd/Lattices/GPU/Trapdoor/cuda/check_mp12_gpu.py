#!/usr/bin/env python3
"""Check the MP12 fixed-point path, upstream fragments, PTX decoding and device runs."""

import argparse
import hashlib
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
    # Check the upstream kernels byte for byte after accounting for the
    # descriptor name, HIP switch and MP12's by-value integer reciprocals.
    fragments = [re.sub(rb"\b\w+RawMatrixLimb\b", b"RawMatrixLimb",
                        re.sub(rb"\b\w+_GPU_BACKEND_HIP\b", b"SIGABA_GPU_BACKEND_HIP", line))
                 for line in fragments]
    expected = b"".join(fragments[6:345] + [
        b"    // The MP12 caller supplies the same precomputed integer reciprocal as\n",
        b"    // the twiddle and gadget kernels for each active limb.\n",
        b"    struct RawReciprocals { Reciprocal limb[kRawNttLimbs]; };\n\n",
    ] + fragments[345:])
    expected = expected.replace(b"return mul_mod_u64(value, multiplier, modulus);",
        b"const uint64_t quotient = __umul64hi(value, multiplier_shoup);\n"
        b"            const UInt128 r = UInt128(value) * multiplier - UInt128(quotient) * modulus;\n"
        b"            return uint64_t(r >= modulus ? r - modulus : r);")
    expected = expected.replace(b"mul_mod_u64(lhs, rhs, modulus)",
                                b"reciprocals.limb[blockIdx.z].reduce(UInt128(lhs) * rhs, modulus)")
    expected = expected.replace(b"__int128 value, uint64_t modulus)",
                                b"__int128 value, uint64_t modulus, Reciprocal mu)")
    expected = expected.replace(b"return value % modulus;", b"return mu.reduce(value, modulus);")
    expected = expected.replace(b"bool transpose_rhs)", b"bool transpose_rhs, RawReciprocals reciprocals)")
    expected = expected.replace(b"raw_wide_mod(wide, modulus)",
                                b"raw_wide_mod(wide, modulus, reciprocals.limb[blockIdx.z])")
    if b"".join(source[10:-1]) != expected:
        raise ValueError(f"transforms.cuh differs from upstream {UPSTREAM_COMMIT}")
    print(f"Checked {len(fragments)} upstream lines and the reciprocal adapter at {UPSTREAM_COMMIT}")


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
        for shift in [127, 128, 135, 163, 166]:
            yield (1 << shift)-1, (1 << 128)-1, (1 << 126)-1, 1 << 35, bucket


def fixed(tmp, lean):
    exe = tmp / "test_fixed_gpu"
    subprocess.run([os.environ.get("CXX", "c++"), "-std=c++17", "-O2", "-Wall",
                    "-Wextra", "-Werror", "test_fixed_gpu.cpp", "-o", exe], cwd=HERE, check=True)
    inputs = list(cases())
    text = "".join(f"{d >> 128} {(d >> 64) & MASK} {d & MASK} {a >> 64} {a & MASK} "
                   f"{b >> 64} {b & MASK} {w} {k}\n" for d, a, b, w, k in inputs)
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


def check_source(write):
    # Lake does not track the file read by include_str. Invalidate all
    # dependent decoder proofs when a CUDA rebuild changes the module.
    digest = hashlib.sha256((HERE / "generated/mp12.ptx").read_bytes()).hexdigest()
    source = HERE.parent / "Compiled/Source.lean"
    text = source.read_text()
    updated, n = re.subn(r"(?m)^SHA256 [0-9a-f]{64}$", f"SHA256 {digest}", text)
    if n != 1:
        raise ValueError(f"missing module digest in {source}")
    if updated != text:
        if not write:
            raise ValueError("stale MP12 module digest, run --write-ptx")
        source.write_text(updated)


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


class DeviceAudit:
    """Require the real argument record and all successful replies from every run."""
    def __init__(self, tmp):
        self.tmp = tmp
        self.parameters = tmp / "device.parameters"
        self.checker = tmp / "check_replies"
        self.count = 0
        # Native Lean runs the full independent NTT on every result.
        source = tmp / "device.c"
        subprocess.run(["lake", "env", "lean", "-c", source, "tests/MP12Device.lean"],
                       cwd=ROOT, check=True)
        subprocess.run(["lake", "env", "leanc", "-O3", "-o", self.checker, source],
                       cwd=ROOT, check=True)

    def run(self, name, samples, base, digits, degree, primes, options=()):
        result = self.tmp / f"device-{self.count}"
        args = [samples, base, digits]
        oracle = name == "test_gpu"
        if not oracle:
            args.extend([degree, *primes, *options])
        subprocess.run([self.tmp / name, *map(str, args)], check=True,
                       env={**os.environ, "SIGABA_MP12_VECTORS": str(result)})
        line, = Path(str(result)+".parameters").read_text().splitlines()
        words = list(map(int, line.split()))
        count = len(primes)
        sampling = dict(zip(options[::2], options[1::2]))
        flags = ["columns", "radius", "public-trials", "secret-trials", "proposals",
                 "refinements", "white-rounds", "white-ties", "gadget-trials", "gadget-ties"]
        defaults = [136, 2, 5, 3, 128, 224, 24, 24, 576, 24]
        expected = [sampling.get("--"+k, v) for k, v in zip(flags, defaults)]
        basis = words[16:16+2*count]
        if (words[:4] != [base, degree, digits, count] or basis[::2] != primes or
                words[6:16] != expected):
            raise ValueError(f"device arguments differ from request: {args}")
        # The sampler also accepts a forced refinement and two calls after rekeying.
        replies = [samples] if oracle else [samples+1, 2]
        spec = [degree, expected[0]+count*digits, count, *basis, *replies]
        subprocess.run([self.checker, result, *map(str, spec)], check=True)
        with self.parameters.open("a") as out:
            print(line, file=out)
        result.unlink()
        self.count += 1

    def finish(self):
        if not self.count or len(self.parameters.read_text().splitlines()) != self.count:
            raise ValueError("missing device cases")
        subprocess.run(["lake", "env", "lean", "--run", "tests/MP12Parameters.lean",
                        self.parameters], cwd=ROOT, check=True)
        # This comparator accepts binary64 intervals and has no shape argument.
        rows = self.tmp / "prefix.txt"
        with rows.open("w") as out:
            subprocess.run([self.tmp / "test_gpu", "--prefix"], stdout=out, check=True)
        subprocess.run(["lake", "env", "lean", "--run", "tests/MP12.lean",
                        "--prefix", rows], cwd=ROOT, check=True)


def device(tmp, arch, samples):
    audit = DeviceAudit(tmp)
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
            audit.run(exe.name, samples, base, digits, 1024, [2013265921])

    # Run the same binary with ordered public CRT bases of different sizes.
    large = 1152921504606584833
    other = 576460752301785089
    many = [p for p in range(17, 4096, 16) if all(p % d for d in range(2, int(p**0.5)+1))][:64]
    assert len(many) == 64
    for base, digits, degree, primes in [
            (3, 5, 2, [17, 97]), (4096, 1, 8, many), (2, 60, 128, [large, other]),
            (1024, 6, 256, [other, large]), (256, 8, 2048, [large, 1125899904679937, 2013265921]),
            (1 << 30, 2, 8192, [large, other])]:
        audit.run("test_sampler", samples, base, digits, degree, primes)

    gold = 18446744069414584321
    for base, digits, degree, primes, columns, radius in [
            (3, 5, 8, [17, 97], 11, 0),
            (2, 64, 16, [gold], 7, 4),
            (4294967295, 3, 128, [gold, large], 11, 8),
            (257, 8, 256, [large, gold], 2, 1536),
            (3, 6, 2, [17, 97], 10, 32),
            (256, 9, 128, [gold], 293, 1)]:
        options = ["--columns", columns, "--radius", radius, "--public-trials", 17,
                   "--secret-trials", 8, "--proposals", 17, "--refinements", 23,
                   "--white-rounds", 32, "--white-ties", 32, "--gadget-trials", 896,
                   "--gadget-ties", 32]
        audit.run("test_sampler", samples, base, digits, degree, primes, options)
    audit.finish()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--upstream", type=Path, help="compare NTT and matrix code with upstream")
    parser.add_argument("--lean", action="store_true", help="check the fixed-point vectors against Lean")
    parser.add_argument("--ptx", action="store_true", help="compile and decode MP12 kernels in Lean")
    parser.add_argument("--write-ptx", action="store_true",
                        help="refresh the single sm_89 module using CUDA 13.1")
    parser.add_argument("--device", action="store_true", help="run CUDA tests and compare every device case with Lean")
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
        check_source(args.write_ptx)
        if args.device:
            device(tmp, args.arch, args.samples)


if __name__ == "__main__":
    main()
