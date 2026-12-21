"""Compare the mxx driver with the evaluated Lean records, including exact widths."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import os
import re
import subprocess


HERE = Path(__file__).resolve().parent


def read_lean():
    code = """import PE.ExpLUT.Practical
import Lean.Data.Json
open AdvancedEncryption.ExpLUT.Practical
#eval IO.println <| Lean.Json.compress <| Lean.toJson <| [small, smallNoisy, calendar].map fun p => [p.n, p.tau, p.mB, p.helperIndices.length,
  p.keyLength, p.sigma.num.toNat, p.sigma.den, p.keyCutoff, p.errorCutoff,
  p.betaG, p.B, p.W, p.crtBits, p.baseBits, p.ell, p.alphabet, p.w, p.tMax, p.r,
  p.mc, p.sigmaChi.num.toNat, p.sigmaChi.den, p.sigmaFl.num.toNat, p.sigmaFl.den,
  p.sigmaT.num.toNat, p.sigmaT.den, p.qPrimes.length] ++ p.qPrimes ++ p.pPrimes
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Profiles.lean"
        path.write_text(code)
        return ast.literal_eval(subprocess.check_output(
            ["lake", "env", "lean", str(path)], cwd=HERE.parents[1] / "AdvancedEncryption", text=True))


def compare(profile, values, tables):
    (n, digits, m_b, helpers, length, num, den, key_cut, error_cut, base, radix, width,
     crt, bits, ell, alphabet, states, steps, rounds, mc, chi_n, chi_d, fl_n, fl_d,
     trap_n, trap_d, depth, *qs) = values
    date = profile == "calendar"
    assert (n, digits, m_b, helpers, length, key_cut, base, radix, width, crt, bits,
            ell, alphabet, states, steps, rounds, mc, depth) == (
        (32768, 30, 295, 45, 774716, 2610114297, 4096, 16, 256, 24, 12, 2, 32, 8, 2, 2, 1, 15)
        if date else (16, 21, 147, 3, 1222, 10505694, 1024, 2, 4, 30, 10, 2, 2, 2, 2, 2, 1, 7))
    assert len(qs) == len(set(qs)) == 2*depth
    assert Fraction(trap_n, trap_d) == Fraction.from_float(4.578)
    assert Fraction(chi_n, chi_d) == Fraction(fl_n, fl_d) == (
        0 if profile == "small" else Fraction(319, 100))
    assert error_cut == {"small": 0, "smallNoisy": 27, "calendar": 31}[profile]
    assert key_cut == (13*num)//(2*den)
    # Compare both bases and each Q64.64 sampler width in the CUDA generator.
    prefix = "calendar" if date else "small"
    for label, expected in [("q", qs[:depth]), ("p", qs[depth:])]:
        raw = re.search(rf" {prefix}_{label}\[\] = {{([^}}]+)}};", tables)[1]
        assert list(map(int, raw.split(","))) == expected
    for label, expected in [("s", Fraction(num, den)), ("r", Fraction(trap_n, trap_d)),
                            ("g", (base+1)*Fraction(trap_n, trap_d))]:
        raw = re.search(rf" {prefix}_{label} = {{([0-9]+)ULL,([0-9]+)ULL}};", tables)
        assert (int(raw[1]) << 64) + int(raw[2]) == int(expected * (1 << 64))
    if not date:
        assert f"int {profile}_errorCutoff = {error_cut};" in tables
    print(profile, "Lean layout, generated bases, sampler widths and fresh noise checked")
    # The mxx selection driver only supports the two noisy configurations.
    if profile == "small" or not os.getenv("MXX_ROOT"):
        return
    profile = "date" if date else profile
    out = subprocess.check_output(["./run.sh", "cpu", profile, "check"], cwd=HERE, text=True)
    fields = dict(re.findall(r"(\w+)=(\[[^\]]*\]|[\d.]+)", out))
    assert [int(fields[k]) for k in ("n", "D", "m_B", "helpers", "key_length")] == [
        n, digits, m_b, helpers, length]
    assert ast.literal_eval(fields["q"]) == qs[:depth]
    assert ast.literal_eval(fields["p"]) == qs[depth:]
    assert Fraction(fields["sigma"]) == Fraction(num, den)
    print(profile, "Lean and mxx layouts and preimage widths agree")


if __name__ == "__main__":
    small, noisy, calendar = read_lean()
    # All fields except errorCutoff, sigmaChi, sigmaFl must agree, including
    # both ordered CRT bases and the exact rational preimage width.
    assert small[:8] + small[9:20] + small[24:] == noisy[:8] + noisy[9:20] + noisy[24:]
    tables = subprocess.check_output(["python3", "preimage_tables.py"], cwd=HERE, text=True)
    compare("small", small, tables)
    compare("smallNoisy", noisy, tables)
    compare("calendar", calendar, tables)
    if not os.getenv("MXX_ROOT"):
        print("Set MXX_ROOT for the additional mxx driver comparison")
