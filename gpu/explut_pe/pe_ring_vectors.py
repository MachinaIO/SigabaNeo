"""Integer reference vectors for pe_ring_check.cu, written as little-endian words."""
import ast
import math
import random
import re
import struct
import sys
from pathlib import Path


PARAMS = (Path(__file__).resolve().parents[2] /
          "AdvancedEncryption/PE/ExpLUT/Practical/Params.lean").read_text()
N = 16
CASES = 32


def write(words):
    sys.stdout.buffer.write(struct.pack(f"<{len(words)}Q", *words))


def center(x, modulus):
    return (x + modulus // 2) % modulus - modulus // 2


def digit(x, tower, place, base):
    x = center(x, tower)
    for _ in range(place + 1):
        h, r = divmod(x, base)
        if 2*r > base or (2*r == base and h % 2):
            r -= base
        x = (x-r) // base
    return r


def basis(profile, digits, base, rng):
    name = "small" if profile == "legacy" else profile
    section = PARAMS.split("def " + name + " : Params")[1].split("\ndef ")[0]
    qs, ps = [ast.literal_eval(re.search(name + r" := (\[[^\]]+\])", section)[1])
              for name in ("qPrimes", "pPrimes")]
    if profile == "legacy":
        qs, ps = qs[:4], (qs + ps)[4:8]
    moduli = qs + ps
    limbs = len(qs)
    q, p = math.prod(qs), math.prod(ps)
    Q = p*q
    write(moduli)

    def send(poly, big=False):
        write([x % m if big or t < limbs else 0
               for t, m in enumerate(moduli) for x in poly])

    edge = [0, 1, -1, q//2, q//2+1, q//4, q//4+1, q-q//4, q-q//4-1,
            p//2, p//2+1, Q-1, Q//2]
    for j in range(CASES):
        a, b = [[rng.randrange(Q) for _ in range(N)] for _ in range(2)]
        if j < len(edge):
            a[0] = edge[j] % Q
        if j == 0:
            a[1:9] = [s * v // 2 % Q for v in (base, 3*base, base*base, 5*base)
                      for s in (1, -1)]
        send(a, True)
        send(b, True)

        # Schoolbook convolution in Z[X]/(X^N+1), before RNS projection.
        c = [sum(x*b[(i-k) % N] * (1 if i >= k else -1)
                 for k, x in enumerate(a)) for i in range(N)]
        send(c, True)
        send([x+y for x, y in zip(a, c)], True)
        send([x+y for x, y in zip(a, c)])
        auto = [0]*N
        for i, x in enumerate(a):
            auto[9*i % N] = x*(-1)**(9*i // N)
        send(auto, True)
        send(auto)
        send([(x+p//2)//p for x in a])
        send([center(x, q) for x in a], True)
        send([x-y for x, y in zip(a, b)], True)
        send([x+y for x, y in zip(a, b)])
        write([int(4*abs(center(a[0], q)) >= q)] + [0]*(2*limbs*N-1))

        for d in range(limbs*digits):
            m = qs[d // digits]
            g = center(q//m * pow(q//m, -1, m) * base**(d % digits), q)
            send([(x*g+p//2)//p for x in a])
        for d in range(limbs*digits):
            send([digit(x, qs[d // digits], d % digits, base) for x in a])


if __name__ == "__main__":
    stream = random.Random(100)
    basis("legacy", 3, 1024, stream)
    basis("small", 3, 1024, stream)
    # Small-degree dense vectors with the actual calendar basis and radix.
    basis("calendar", 2, 4096, stream)
