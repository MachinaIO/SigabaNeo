"""Generate independent Appendix B vectors from the checked-in Lean calendar row."""
from pathlib import Path
from math import prod, isqrt
import ast
import re

source = Path("../../AdvancedEncryption/PE/ExpLUT/Practical/Params.lean").read_text()
calendar = source.split("def calendar : Params where")[1].split("def small")[0]


def field(name):
    return ast.literal_eval(re.search(rf"  {name} := (\[[^\]]+\]|\d+)", calendar)[1])


def emit(name, values):
    print("constexpr Word", name, "[] = {", ", ".join(map(str, values)), "};")


qs, ps = field("qPrimes"), field("pPrimes")
n = field("n")
assert n == 32768 and field("W") == field("B") ** field("r") == 256
assert len(set(qs + ps)) == 30 and len(qs) == len(ps) == 15
for prime in qs + ps:
    assert prime % (2*n) == 1 and all(prime % i for i in range(2, isqrt(prime)+1))
q, p = prod(qs), prod(ps)
emit("moduli", qs + ps)
# Both sides of the rounding boundary and wraparound, plus dense residues.
xs = [0, 1, p//2, p//2+1, q*p-1, q*p-p//2-1, q*p//2, 17**199 % (q*p)]
gs = [1]
for l in qs:
    for u in (1, field("betaG")):
        y = (q//l * pow(q//l, -1, l) * u) % q
        gs.append(y if y <= q//2 else y-q)
emit("entries", [x % l for l in qs + ps for x in xs])
emit("weights", [g % l for g in gs for l in qs + ps])
emit("expected", [((x*g+p//2)//p) % l for g in gs for l in qs for x in xs])
