"""Generate integer Gaussian weight factors and independent arithmetic vectors."""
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
