"""Compare the mxx driver with the evaluated Lean records, including exact widths."""
from fractions import Fraction
from pathlib import Path
from tempfile import TemporaryDirectory
import ast
import re
import subprocess


HERE = Path(__file__).resolve().parent


def read_lean():
    code = """import PE.ExpLUT.Practical
open AdvancedEncryption.ExpLUT.Practical
#eval [smallNoisy, calendar].map fun p => [p.n, p.tau, p.mB, p.helperIndices.length,
  p.keyLength, p.sigma.num.toNat, p.sigma.den, p.keyCutoff, p.errorCutoff,
  p.betaG, p.B, p.W, p.qPrimes.length] ++ p.qPrimes ++ p.pPrimes
"""
    with TemporaryDirectory() as tmp:
        path = Path(tmp) / "Profiles.lean"
        path.write_text(code)
        return ast.literal_eval(subprocess.check_output(
            ["lake", "env", "lean", str(path)], cwd=HERE.parents[1] / "AdvancedEncryption", text=True))


def compare(profile, values):
    n, digits, m_b, helpers, length, num, den, key_cut, error_cut, base, radix, w, depth, *qs = values
    out = subprocess.check_output(["./run.sh", "cpu", profile, "check"], cwd=HERE, text=True)
    fields = dict(re.findall(r"(\w+)=(\[[^\]]*\]|[\d.]+)", out))
    assert [int(fields[k]) for k in ("n", "D", "m_B", "helpers", "key_length")] == [
        n, digits, m_b, helpers, length]
    assert ast.literal_eval(fields["q"]) == qs[:depth]
    assert ast.literal_eval(fields["p"]) == qs[depth:]
    assert Fraction(fields["sigma"]) == Fraction(num, den)
    assert key_cut == (13*num)//(2*den)
    assert (base, radix, w, error_cut) == (
        (4096, 16, 256, 31) if profile == "date" else (1024, 2, 4, 27))
    print(profile, "Lean and mxx layouts and preimage widths agree")


if __name__ == "__main__":
    small, calendar = read_lean()
    compare("small", small)
    compare("date", calendar)
