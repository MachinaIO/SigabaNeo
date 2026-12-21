"""Generate integer Gaussian weight factors and independent arithmetic vectors."""
import re
import sys
from ast import literal_eval
from fractions import Fraction
from pathlib import Path
from math import factorial, isqrt
from random import Random

# 1/e via the reciprocal of a 128-term series for e. Keep 256 fractional
# bits through 64 square roots and powers up to e^(-32).
S = 1 << 256
den = factorial(127)
u = (S * den) // sum(den // factorial(i) for i in range(128))
roots = [u]
for _ in range(64):
    roots.append(isqrt(roots[-1] * S))
powers = roots[::-1]
for _ in range(5):
    powers.append((powers[-1] * powers[-1]) // S)
print("static constexpr U weights[] = {")
print(",\n".join(f"0x{x >> 192:016x}ULL" for x in powers))
print("};")

# Raw 128-bit magnitudes and expected scaled products, quotients, roots.
unit = 1 << 64


def check_grid():
    """Lower-bound accepted triples for the actual 48-bin white grid."""
    step = 1 << 48
    factors = [x >> 192 for x in powers]
    assert len(factors) == 70 and all(0 <= f < unit for f in factors)

    def product(bits):
        w = unit - 1
        for i, factor in enumerate(factors):
            if bits >> i & 1:
                w = w * factor // unit
        return w

    def exponent(x):
        # inv = 2^16 raw, hence floor(t^2 / 2) in raw units.
        return x*x >> 33

    def envelope(x):
        return product(exponent(x)) if x < 10*step else 0

    starts = [i//2*step + i%2 for i in range(48)]
    bins = list(map(envelope, starts))
    total = sum(bins)
    chunks = 64
    # For a fixed prefix, setting every lower bit minimizes the product:
    # each optional factor only decreases w, and each step is monotone in w.
    # This avoids assuming that integer mass is monotone in the distance.
    floors = [product((i << 56) | ((1 << 56)-1)) for i in range(50 << 8)]
    accepted = cumulative = previous = 0
    for x, mass in zip(starts, bins):
        cumulative += mass
        cut = (cumulative*unit + total-1)//total
        ranks, previous = cut-previous, cut
        if not ranks:
            continue
        for j in range(chunks):
            lo = x + j*(step//chunks)
            hi = lo + step//chunks - 1
            if hi >= 10*step:
                continue
            lower = min(floors[exponent(lo) >> 56:(exponent(hi) >> 56)+1])
            coins = min(unit, (lower*unit + mass-1)//mass)
            accepted += ranks*(unit//chunks)*coins
    assert previous == unit and 10*accepted >= 7*unit**3
    print("White grid: accepted triples >=", accepted, "of", unit**3,
          "(rho <= 3/10)", file=sys.stderr)
    print("static constexpr Pair gridTotal = {%dULL,%dULL};" % divmod(total, unit))


check_grid()


def pair(x):
    return "{%dULL,%dULL}" % ((x >> 64) % unit, x % unit)


rng = Random(940)
print("static constexpr Vector vectors[] = {")
for i in range(1024):
    a = rng.getrandbits(i % 129)
    b = rng.getrandbits(rng.randrange(1, 129)) or 1
    m = a * b // unit
    d = a * unit // b
    print("{%s,%s,%s,%s,%s,%d,%d}," % (
        pair(a), pair(b), pair(m), pair(d), pair(isqrt(a * unit)),
        m >= unit * unit, d >= unit * unit))
print("};")

# Extract exact widths and both ordered bases from the same records as profiles.py.

params = (Path(__file__).resolve().parents[2] /
          "AdvancedEncryption/PE/ExpLUT/Practical/Params.lean").read_text()
trap = re.search(r"trapdoorStdDev : ℚ := (\d+) / 10 \^ (\d+)", params)
r = Fraction(int(trap[1]), 10**int(trap[2]))


def emit_profile(name, radix):
    body = params.split(f"def {name} : Params", 1)[1].split("def ", 1)[0]
    sigma = re.search(r"sigma :=\s+(\d+) /\s+10 \^ (\d+)", body)
    s = Fraction(int(sigma[1]), 10**int(sigma[2]))
    for basis in ("q", "p"):
        primes = literal_eval(re.search(rf"{basis}Primes := (\[[^\]]+\])", body)[1])
        print(f"static constexpr U {name}_{basis}[] = {{{', '.join(map(str, primes))}}};")
    for suffix, value in (("s", s), ("r", r), ("g", r*(radix+1))):
        print(f"static constexpr Pair {name}_{suffix} = {pair(int(value * unit))};")


# smallNoisy inherits both bases and all sampler widths from small.
emit_profile("small", 1024)
for suffix in ("q", "p", "s", "r", "g"):
    print(f"static constexpr auto &smallNoisy_{suffix} = small_{suffix};")
for profile in ("small", "smallNoisy"):
    body = params.split(f"def {profile} : Params", 1)[1].split("def ", 1)[0]
    cutoff = int(re.search(r"errorCutoff := (\d+)", body)[1])
    print(f"static constexpr int {profile}_errorCutoff = {cutoff};")
emit_profile("calendar", 4096)
