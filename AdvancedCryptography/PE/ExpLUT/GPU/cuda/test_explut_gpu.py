"""Device checks for the ExpLUT CUDA tiles and both sampler controllers."""

from pathlib import Path
import struct
import sys

from gpu_tiles import Preimage, scalar_product, trapdoor

ROOT = Path(__file__).resolve().parent
sys.path.insert(0, str(ROOT.parents[4] / "SigabaNeoStd/Lattices/GPU/cuda"))

from test_gpu import run


def u32(xs):
    return struct.pack(f"<{len(xs)}I", *(x % 2**32 for x in xs))


def pe_tiles(gpu, rng):
    for val in (0, 1, 128, 255):
        coin = bytes([val])
        gpu.check("explut_coin_tile", [], [], coin, coins=coin)
    for xs, ys in [([65535] * 256, [65535] * 256), (list(range(256)), [0] * 256),
                   (list(range(256)), [65535-i for i in range(256)]),
                   ([rng.randrange(65536) for _ in range(256)], [rng.randrange(65536) for _ in range(256)])]:
        inputs = [struct.pack("<256H", *plane) for plane in [xs, ys]]
        outputs = tuple(u32([x*y % q for x, y in zip(xs, ys)]) for q in [65537, 786433])
        gpu.check("explut_digit_mul", [], inputs, outputs, block=256)


def samplers(gpu, rng):
    # Include a full graph, reuse it with different data, and launch a singleton tail.
    for k, degree, rows in [(3, 4, 2), (17, 2, 5), (8, 1, 128), (8, 1, 257)]:
        tape = rng.randbytes((rows*k + 7)//8)
        bits = int.from_bytes(tape, "little")
        expected = sum(((bits >> i) & 1) << (i*k*degree) for i in range(rows*k))
        before = gpu.submissions
        assert trapdoor(gpu, k, degree, rows, tape) == expected
        assert gpu.submissions - before == (len(tape) + 127) // 128

    # 257 squared products cross two graph boundaries, with one valid lane in the last tile.
    k = 4097
    x, y = rng.getrandbits(k), rng.getrandbits(k)
    before = gpu.count
    assert scalar_product(gpu, k, x, y) == (x*y) % ((1 << k) - 1)
    assert gpu.count - before == (257*257 + 255)//256

    def run(p, m, f, proposal, expected):
        def pack(xs):
            return sum((a % p.q) << (p.k * (i*p.degree + j))
                       for i, poly in xs.items() for j, a in enumerate(poly))

        count = p.short*p.degree
        tape = sum((proposal.get(i, 0) + (1 << (p.box-1))) << (p.box*i) for i in range(count))
        before = gpu.count
        coins = tape.to_bytes((count*p.box + 7)//8, "little")
        got = p.sample(gpu, pack(m), pack(f), coins)
        n = (p.k+15)//16
        lanes = p.rows * p.degree**2 * n**2
        calls = (p.short*lanes + 255)//256 + (p.mb*p.k*lanes + 255)//256
        assert gpu.count - before == len(coins) + calls
        assert got == pack(expected)

    # X^2 = -1. B*(1-X) + X*2 - X = 7 + 2X. The two T columns
    # shift the short coordinate by X*z_0 + (1-X)*z_16.
    p = Preimage(17, 2, 0, 1, 0, 4, 4)
    q = p.q
    base = p.master_size - p.k
    m = {0: (3, 4), base-2: (q-1, 97123), base: (0, 1), base+16: (1, -1)}
    f = {0: (0, 1), 1: (-1, 0)}
    v = {0: 1, 1: -1, 2: 2, 5: 1}
    z = [(((q-8) >> c) & 1, (97121 >> c) & 1) for c in range(p.k)]
    a, b = z[0]
    c, d = z[16]
    want = {0: (1-b+c+d, -1+a+d-c), 18: (2, 0), 19: (0, 1)}
    want.update({i+1: poly for i, poly in enumerate(z)})
    run(p, m, f, v, want)
    run(p, m, f, {**v, 6: -5}, {})

    # W=2. The only nonzero proposal is the forward helper of row 1.
    # sigma_1(X) = X^5 = -X. Subtracting the first gadget column
    # in row 0 leaves residuals (1,X), both represented by bit zero.
    p = Preimage(5, 4, 1, 1, 1, 3, 2)
    m = {2*(1+p.k): (0, 1), p.master_size-p.k: (0, 1)}
    j = 2 + 2*p.cols
    run(p, m, {}, {4*j: 1}, {0: (0, 1), 1: (1,), 6: (0, 0, -1), 7: (0, 1), j+2*p.k: (1,)})

    # A 3-by-3 digit product straddles the first tile boundary. No short
    # correction rows exist, and the large unused master tensors are zero.
    p = Preimage(33, 1, 0, 0, 1, 5, 9)
    want = {j: (((p.q - 6) >> j) & 1,) for j in range(p.k)}
    want[p.k + 28] = (-3,)
    run(p, {}, {28: (-2,)}, {28: -3}, want)


if __name__ == "__main__":
    sys.exit(run([pe_tiles, samplers], ROOT, [ROOT / "gpu_tiles.py", Path(__file__)]))
