"""Driver-level regression tests. Run directly on a CUDA host with an idle GPU."""

import argparse
import ctypes as ct
import os
import random
import struct
import subprocess
import sys
import traceback

from check_gpu import ROOT, digest
from gpu_driver import Buffers, Driver, MASK, U64, words
from gpu_tiles import Preimage, scalar_product, trapdoor


def norm(q):
    shift = 64 - q.bit_length()
    d = q << shift
    return [1 << shift, shift, d, ((1 << 128) - 1) // d - (1 << 64)]


class TestDriver(Driver):
    def check(self, name, params, inputs, expected, **options):
        views = expected if isinstance(expected, tuple) else (expected,)
        want = [v if isinstance(v, bytes) else words(v) for v in views]
        out = self.launch(name, params, inputs, [len(v) for v in want], **options)
        for slot, (actual, ref) in enumerate(zip(out, want, strict=True)):
            if actual != ref:
                i = next(i for i, (x, y) in enumerate(zip(actual, ref, strict=True)) if x != y)
                raise AssertionError(f"{name}, output {slot}, byte {i}, "
                                     f"got {actual[i]}, expected {ref[i]}")

    def check_images(self, params, inputs, cases, *, grid=1, block=1, shared=0,
                     cooperative=False, scratch=0, initial_status=0xFFFFFFFF):
        """Test full modules and isolated entries with the same read-only inputs."""
        buffers = Buffers()
        src = buffers.views(inputs)
        calls, expected = [], []
        for name, indices, values in cases:
            args = [src[i] for i in indices]
            ref = values if isinstance(values, bytes) else words(values)
            for standalone in (False, True):
                row = buffers.append((), [len(ref)], b"", params=params, shared=args,
                                     initial_status=initial_status, scratch=scratch)
                calls.append((self.function(name, standalone), row))
                expected.append((ref,))
        before = self.readbacks
        results = self.submit(cases[0][0], buffers, calls, block=block, grid=grid,
                              shared=shared, cooperative=cooperative)
        assert self.readbacks - before == 1
        for i, (actual, ref) in enumerate(zip(results, expected, strict=True)):
            assert actual == ref, (cases[i//2][0], "standalone" if i % 2 else "full")


def matrices(gpu, rng):
    # Include an incomplete final CTA, an exact boundary, and multiple polynomials and limbs.
    for degree, limbs, polys in [(1, 1, 1), (255, 1, 1), (256, 1, 1), (257, 1, 1),
                                 (97, 3, 2), (8192, 2, 2)]:
        n = degree * limbs * polys
        moduli = [(1 << 55) - 8191, (1 << 54) + 1, (1 << 56) - 7][:limbs]
        table = [0] * (49168 * limbs)
        table[::49168] = moduli
        qs = [moduli[i // degree % limbs] for i in range(n)]
        a = [rng.randrange(q) if i % 4 else 0 for i, q in enumerate(qs)]
        b = [rng.randrange(q) if i % 4 else q - 1 for i, q in enumerate(qs)]
        cases = []
        for op, vals in [("add", [x + y for x, y in zip(a, b)]),
                         ("sub", [x - y for x, y in zip(a, b)]), ("neg", [-x for x in a])]:
            indices = (0, 2) if op == "neg" else (0, 1, 2)
            cases.append((f"mxx_matrix_{op}_rns64", indices, [v % q for v, q in zip(vals, qs)]))
        gpu.check_images([limbs, degree, polys], [a, b, table], cases, block=256, grid=(n+255)//256)


def automorphism(gpu, rng):
    # Odd k permutes the slots. Check the runtime word semantics on even inputs too.
    for d, rows in [(0, 1), (3, 33), (8, 1), (13, 3)]:
        n = 1 << d
        rev = [int(f"{i:0{d}b}"[::-1], 2) for i in range(n)]
        xs = [rng.getrandbits(64) for _ in range(rows*n)]
        exponents = [0, 1, 3, 2*n-1, MASK, rng.getrandbits(64)]
        requests = (([rows*n, n], [[k]], b"") for k in exponents)
        outputs = gpu.batch("mxx_ring_automorphism", requests, [8*rows*n],
                            block=256, grid=(rows*n+255)//256, shared_inputs=[xs])
        for k, (out,) in zip(exponents, outputs, strict=True):
            gather = [rev[((2*j+1)*k % (2*n))//2] for j in rev]
            expected = [xs[r*n+i] for r in range(rows) for i in gather]
            assert out == words(expected)


def row_dot_product(gpu, rng):
    # Use exact integer modular arithmetic as a reference for Barrett multiplication.
    degree = 8192
    qs = [(1 << 51) + 13, (1 << 57) - 13]
    limbs = len(qs)
    n = limbs * degree
    table = [0] * (49168 * limbs)
    table[::49168] = qs
    table[1::49168] = [(1 << 114) // q for q in qs]
    mod = [q for q in qs for _ in range(degree)]

    def sample(count):
        return [rng.randrange(q) if i % 4 else q - 1 for i, q in enumerate(mod * count)]

    # One odd tail, one full pass, pass + tail, and several unrolled passes.
    for d in [1, 2, 3, 4, 7]:
        digits, weights = sample(d), sample(2*d)
        result = [sum(digits[k*n+i] * weights[(j*d+k)*n+i] for k in range(d)) % q
                  for j in range(2) for i, q in enumerate(mod)]
        gpu.check_images([d, limbs, degree], [digits, weights, table],
                         [("mxx_bgv_ks_mul_rns64", (0, 1, 2), result)], block=256, grid=n//256)


def rns(gpu, rng):
    n, q, m, t = 17, 65537, 79873, 257
    a = [0, q-1, q//2, q//2+1] + [rng.randrange(q) for _ in range(n-4)]
    b = [rng.randrange(q) for _ in range(n)]
    c = [rng.randrange(m) for _ in range(n)]
    for flag in [0, 1, 255]:
        gpu.check("bgv_rns_select", [n], [bytes([flag]), a, b], a if flag else b)
    for scalar in [0, 1, 123, q-1, q, MASK]:
        gpu.check("bgv_rns_scale", [n, q, scalar, *norm(q)], [a], [x*scalar % q for x in a])
    gpu.check("bgv_rns_base_lift", [n, *norm(q)], [c], [x % q for x in c])
    gpu.check("bgv_rns_centered_lift_mod", [n, q, m], [a],
              [x if x*2 < q else x + m - q for x in a])
    gpu.check("bgv_rns_negacyclic_mul", [n, q, *norm(q)], [a, b],
              [sum(x * b[(i-j) % n] * (1 if j <= i else -1)
                   for j, x in enumerate(a)) % q for i in range(n)])
    ti, mi = pow(t, -1, m), pow(m, -1, q)
    gpu.check("bgv_rns_mod_down_limb", [n, q, m, t, ti, mi, m//2, *norm(m), *norm(q)], [a, c],
              [(x - ((y*ti + m//2) % m - m//2) * t) * mi % q for x, y in zip(a, c)])
    qi = pow(q, -1, m)
    vals = [x + q * ((y - x) * qi % m) for x, y in zip(a, c)]
    gpu.check("bgv_rns_decode_2limb", [n, q, m, t, 11, qi, q % t, q*m % t, m//2, *norm(m), *norm(t)],
              [a, c], [(x if 2*x < q*m else x - q*m)*11 % t for x in vals])
    for eta in [1, 8, 13, 256]:
        half = (eta+7)//8
        parts = [rng.randrange(1 << (8*half)) for _ in range(2*n)]
        counts = [(x % (1 << eta)).bit_count() for x in parts]
        gpu.check("bgv_rns_cbd_sample", [n, q, eta, half], [],
                  [(x-y) % q for x, y in zip(counts[::2], counts[1::2])],
                  coins=b"".join(x.to_bytes(half, "little") for x in parts))
    lim = (1 << 64) // q * q
    for abort in [False, True]:
        trials = [[lim, lim-1, 0], [0, MASK, MASK], [lim, lim, MASK if abort else 7]]
        gpu.check("bgv_rns_uniform_sample", [3, q, 3, lim, *norm(q)], [],
                  [q-1, 0, 0 if abort else 7], coins=words(sum(trials, [])), status=int(abort))


def basis(gpu, rng):
    # Coefficient-limb batches from the mxx plan, packed limb-major.
    moduli = [65537, 79873, 114689, 12289]
    t = 17
    for n in (1, 257, 8192):
        d = [rng.randrange(moduli[0]) for _ in range(n)]
        d[:3] = [0, 1, moduli[0]-1][:n]
        requests = (([n, *norm(q)], (), b"") for q in moduli)
        before = gpu.submissions
        lifted = gpu.batch("bgv_rns_base_lift", requests, [8*n], shared_inputs=[d])
        for (out,), q in zip(lifted, moduli, strict=True):
            assert out == words([x % q for x in d])
        assert gpu.submissions - before == 1
        for count in (4, 3):
            m = moduli[count-1]
            y = [rng.randrange(m) for _ in range(n)]
            y[:4] = [m-1, 0, m//2, m//2+1][:n]
            ti = pow(t, -1, m)
            correction = [((v*ti + m//2) % m - m//2)*t for v in y]
            requests, expected = [], []
            for q in moduli[:count-1]:
                a = [rng.randrange(q) for _ in range(n)]
                mi = pow(m, -1, q)
                params = [n, q, m, t, ti, mi, m//2, *norm(m), *norm(q)]
                requests.append((params, [a], b""))
                expected.append((words([(x-c)*mi % q for x, c in zip(a, correction)]),))
            before = gpu.submissions
            outputs = gpu.batch("bgv_rns_mod_down_limb", requests, [8*n], shared_inputs=[y])
            assert list(outputs) == expected
            assert gpu.submissions - before == 1


def word_ops(gpu, rng):
    n, q, m = 16, 65537, 79873
    a = [0, 1, (1 << 32) - 1, MASK] + [rng.getrandbits(32) for _ in range(n-4)]
    for b in [0, 1]:
        gpu.check("tfhe_pack_poly_coeffs", [], [[b]], [(1 if b else 7) << 29])
    gpu.check("tfhe_modulus_switch", [n], [a],
              [((x * 2048 + (1 << 31)) & MASK) >> 32 for x in a])
    gpu.check("tfhe_gadget_decompose", [8*n], [a],
              [(((x + 32768) & MASK) >> (16 + 2*k)) & 3 for x in a for k in range(8)])
    limbs = [rng.randrange([q, m][j % 2]) for j in range(2*n)]
    gpu.check("tfhe_transpose", [2*n], [limbs],
              [limbs[i] if i < 2 else -limbs[2*n - i + 2*(i % 2)] % [q, m][i % 2]
               for i in range(2*n)])
    z = [x + q * ((y - x) * pow(q, -1, m) % m) for x, y in zip(limbs[::2], limbs[1::2])]
    gpu.check("tfhe_extract", [n, 1, MASK, 0], [limbs], [((x << 32) + q*m//2)//(q*m) for x in z])
    gpu.check("tfhe_extract", [n, 0, 0, MASK], [limbs], limbs[::2])
    # The slice and both coefficient-extraction profiles share this entry.
    mask = (1 << 32) - 1
    full = limbs * 64
    sl = [((x << 32) + q*m//2)//(q*m) & mask for x in z] * 64
    gpu.check("tfhe_extract", [1024, 1, mask, 0], [full], sl)
    gpu.check("tfhe_extract", [1, 1, mask, 0], [full], sl[:1])
    gpu.check("tfhe_extract", [1, 0, 0, mask], [[MASK]], [mask])
    for sign in [0, 1]:
        gpu.check("tfhe_multiply_monomial", [2048], [[321], [sign]],
                  [((1 if ((i//2 < 321) ^ sign) else -1) * (q*m//8)) % [q, m][i % 2]
                   for i in range(2048)])
    for cols in (9, 630):
        mat = [rng.getrandbits(32) for _ in range(n*cols)]
        vec = [rng.getrandbits(1) for _ in range(cols)]
        result = [sum(x*y for x, y in zip(mat[i*cols:(i+1)*cols], vec)) % (1 << 32)
                  for i in range(n)]
        if cols == 630:
            gpu.check("tfhe_inner_product", [1], [mat[:cols], vec], result[:1])
            gpu.check("tfhe_inner_product", [n], [mat, vec], result)
        gpu.check("tfhe_row_select_sum", [n, cols], [mat, vec], result)
    n = 5
    bits = rng.randbytes((n*258 + 7)//8)
    tape = int.from_bytes(bits, "little")
    pop = lambda j: ((tape >> j) % (1 << 129)).bit_count()
    gpu.check("tfhe_gaussian_sample", [n, q], [],
              [(pop(258*i) - pop(258*i+129)) % q for i in range(n)], coins=bits)
    src = [rng.randrange([q, m][j % 2]) for j in range(2048)]
    sel = [1, 0, 1, 1]
    gpu.check("tfhe_matrix_mul", [2048, 11, 2047, 4, 2048, 0, 0, q, MASK//q+1, m, MASK//m+1],
              [src, sel], [sum(s * (1 if k//2 >= t else -1) * src[(k - 2*t) % 2048]
                              for t, s in enumerate(sel)) % [q, m][k % 2] for k in range(2048)])
    for side in [0, 1]:
        size = 12 * 2048
        expected = []
        for k in range(size):
            row = k // 2048
            on = (row < 6) == bool(side) and (side or k % 2048 < 2) and row//3 % 2 == k % 2
            expected.append(1 << (6*(row % 3)) if on else 0)
        gpu.check("tfhe_matrix_mul", [size] + [0]*10, [[side], [1]], expected)


def byte_views(gpu, rng):
    for val in (0, 1, 128, 255):
        coin = bytes([val])
        gpu.check("tfhe_coin_tile", [], [], coin, coins=coin)
    for src in (b"\0", b"\1", b"\2", b"\1\2", b"\0\1", b"\1\1", rng.randbytes(257)):
        flag = src[0] == 0 or src[-1] == 2
        gpu.check_images([], [src], [("tfhe_threshold", (0,), bytes([flag])),
                                     ("tfhe_lift", (0,), src)], initial_status=1)
    q = 65537 * 79873
    for reject, val in [(0, 0), (0, q-1), (1, 65537), (127, 79873), (128, 0)]:
        draws = [q] * reject + [val | (1234 << 33)] + [0] * 127
        gpu.check("tfhe_uniform_residue", [], [], struct.pack("<II", val % 65537, val % 79873),
                  coins=words(draws[:128]), status=int(reject == 128), initial_status=int(reject < 128))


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


def root(q, n):
    for x in range(2, q):
        r = pow(x, (q-1)//(2*n), q)
        if pow(r, n, q) == q-1:
            return r
    raise ValueError("no primitive 2n-th root")


def ntt(xs, q, *, stop=1):
    """Radix-2 negacyclic transform, bit-reversed output. Stop early for a phase boundary."""
    n = len(xs)
    psi = root(q, n)
    xs = [x * pow(psi, i, q) % q for i, x in enumerate(xs)]
    m = n
    while m > stop:
        h = m // 2
        for i in range(h):
            tw = pow(psi, i*(2*n//m), q)
            for j in range(i, n, m):
                x, y = xs[j], xs[j+h]
                xs[j] = (x+y) % q
                xs[j+h] = (x-y)*tw % q
        m = h
    return xs


def ntt_table(q, n, constants):
    inv = pow(n, -1, q)
    psi = root(q, n)

    def shoup(x):
        return (x << 64) // q

    def pair(k, length, factor=1):
        vals = [pow(psi, i*k, q)*factor % q for i in range(length)]
        return vals + list(map(shoup, vals))

    tw = pair(2, n//2) + pair(-2, n//2)
    hdr = [q, (1 << 114)//q] + [v for x in constants for v in (x, shoup(x))] + [0]*6
    return hdr + tw + pair(1, n) + pair(-1, n, inv)


def table_switch(gpu, rng):
    n, t = 8192, 1032193
    moduli = [18014398507892737, 18014398508138497, 18014398508400641, 72057594037616641]

    def centered(x, q):
        return (x + q//2) % q - q//2

    def phases(kind, params, grid, inputs, first, second, third, result):
        name = f"mxx_rns_mod_{kind}_64"
        gpu.check_images(params, inputs, [(name, range(len(inputs)), result)],
                         grid=grid, block=256, shared=16896, scratch=8*len(second),
                         cooperative=True, initial_status=0)

        # The actual previous output is an input to the next kernel. Inspect
        # every intermediate, status and guard after the four launches.
        buffers = Buffers()
        src = buffers.views(inputs)
        previous, calls, expected = [], [], []
        for i, values in enumerate([first, second, third, result], 1):
            row = buffers.append((), [8*len(values)], b"", params=params,
                                 shared=src+previous, initial_status=1)
            calls.append((gpu.function(f"mxx_rns_mod_{kind}_p{i}_64"), row))
            previous = buffers.results[-1]
            expected.append((words(values),))
        before = gpu.readbacks
        outputs = gpu.submit(name, buffers, calls, grid=grid, block=256, shared=16896, ordered=True)
        assert gpu.readbacks - before == 1
        for i, (out, ref) in enumerate(zip(outputs, expected, strict=True), 1):
            assert out == ref, (name, i)

    for limbs in (1, 3):
        qs = moduli[:limbs] + [moduli[-1]]
        p = qs[-1]
        qprod = 1
        for q in qs[:-1]:
            qprod *= q
        table = []
        for q in qs:
            inv = pow(qprod//q, -1, q) if q != p else 0
            constants = (inv, pow(-t, -1, q), pow(p, -1, q) if q != p else 0, t)
            table.extend(ntt_table(q, n, constants))

        # Generate known coefficients before the inverse transform. After seven
        # inverse stages only the six outer forward stages remain, scaled by 128.
        def staged(row, q):
            return [128*x % q for x in ntt(row, q, stop=128)]

        rows = [[rng.randrange(q) for _ in range(n)] for q in qs[:-1]]
        src, phase1, phase2, phase3, result = [], [], [], [], []
        for i, (row, q) in enumerate(zip(rows, qs)):
            src += ntt([x*(qprod//q) for x in row], q)
            phase1 += staged(row, q)
            row = [centered(x, q) for x in row]
            phase2 += [x & MASK for x in row]
            for j, r in enumerate(qs):
                phase3 += [0]*n if j == i else ntt(row, r, stop=128)
                result += ntt(row, r)
        phases("up", [limbs, limbs+1], 4*limbs*(limbs+1), [src*3, table],
               phase1, phase2, phase3, result)

        for add in (0, 1):
            src, phase1, phase2, phase3, result = [], [], [], [], []
            base = [rng.randrange(q) for q in qs[:-1]*3 for _ in range(n)]
            for k in range(2):
                row = [rng.randrange(p) for _ in range(n)]
                phase1 += staged(row, p)
                lift = [centered(x*pow(-t, -1, p), p) for x in row]
                phase2 += [x & MASK for x in lift]
                for j, q in enumerate(qs[:-1]):
                    vals = [rng.randrange(q) for _ in range(n)]
                    src += vals
                    phase3 += ntt(lift, q, stop=128)
                    start = ((k+1)*limbs + j)*n
                    addend = base[start:start+n] if add else [0]*n
                    invp = pow(p, -1, q)
                    result += [((x+t*y)*invp+z) % q
                               for x, y, z in zip(vals, ntt(lift, q), addend)]
                src += ntt(row, p)
            phases("down", [limbs, add], 8*limbs, [src, table, base],
                   phase1, phase2, phase3, result)


def raw_limb(buf, i, addr, columns, degree, width, limb, modulus):
    buf[6*i:6*i+6] = [addr, width*columns*degree, width*degree, width,
                       width + (limb << 32), modulus]


def wide_arg(xs):
    return ct.create_string_buffer(words(xs), len(xs)*8)


def concat(gpu, rng):
    for degree, limbs in [(1, 1), (255, 3), (256, 8), (257, 2), (8192, 2)]:
        for width in [4, 8]:
            fmt = "I" if width == 4 else "Q"
            mask = (1 << (width*8))-1
            for axis in ["rows", "columns", "diagonal"]:
                r, c, s, d = 2, 3, 1 if axis != "columns" else 2, 1 if axis != "rows" else 3
                rows = r if axis == "columns" else r+s
                cols = c if axis == "rows" else c+d
                a = [rng.getrandbits(8*width) for _ in range(r*c*degree*limbs)]
                b = [rng.getrandbits(8*width) for _ in range(s*d*degree*limbs)]
                out = []
                for l in range(limbs):
                    for i in range(rows):
                        for j in range(cols):
                            if i < r and j < c:
                                k = ((l*r+i)*c+j)*degree
                                out.extend(a[k:k+degree])
                            elif i >= rows-s and j >= cols-d:
                                k = ((l*s+i-rows+s)*d+j-cols+d)*degree
                                out.extend(b[k:k+degree])
                            else:
                                out.extend([0]*degree)

                def args(ins, outs):
                    batch = [0]*224
                    for side, (h, w, off) in enumerate([(r, c, 0), (s, d, (rows-s)*cols+cols-d)]):
                        for l in range(limbs):
                            z = side*limbs+l
                            raw_limb(batch, z, ins[side]+width*l*h*w*degree, w, degree,
                                     width, l, mask-2*l)
                            raw_limb(batch, z+16, outs[0]+width*(l*rows*cols+off)*degree,
                                     cols, degree, width, l, mask-2*l)
                            batch[192+z] = w
                            batch[208+z] = h*w
                    return [wide_arg(batch), U64(degree), U64(0)]

                def pack(xs):
                    return struct.pack(f"<{len(xs)}{fmt}", *xs)

                gpu.check("raw_matrix_copy_batch_kernel", [], [pack(a), pack(b)], pack(out),
                          grid=((degree+255)//256, max(r*c, s*d), 2*limbs), block=256,
                          native=args, clear=axis == "diagonal")


def gather(gpu, rng):
    # Each coefficient is a column in the scalar case. The original
    # kernel reads the position from device memory, including for misses.
    for width in (4, 8):
        for m, n, k in [(21, 1, 21), (71, 1, 33), (1, 1, 1), (8192, 1, 300),
                        (7*255, 7, 255), (8*256, 8, 256), (9*257, 9, 257)]:
            data = rng.randbytes(m*width)

            def args(ins, outs):
                a, b = [0]*96, [0]*96
                raw_limb(a, 0, ins[1], n, k, width, 0, (1 << (8*width))-1)
                raw_limb(b, 0, outs[0], 1, k, width, 0, (1 << (8*width))-1)
                return [wide_arg(a), wide_arg(b), U64(ins[0]), U64(0), U64(1), U64(n),
                        U64(n), U64(1), U64(1), U64(k)]

            name = "raw_matrix_column_gather_kernel"
            buffers = Buffers()
            src = buffers.views([data])
            calls, expected = [], []
            for i in sorted({0, 1, n-1, n, MASK}):
                out = data[i*k*width:(i+1)*k*width] if i < n else bytes(k*width)
                row = buffers.append([[i]], [len(out)], b"", shared=src, native=args,
                                     clear=n != 1 or i != 0)
                calls.append((gpu.function(name), row))
                expected.append((out,))
            outputs = gpu.submit(name, buffers, calls, native=args, block=256, grid=(k+255)//256)
            assert outputs == expected


def project(gpu, rng):
    for width, monomorph, fmt, prime in [(4, "Ij", "I", 4294967291), (8, "Im", "Q", 18446744073709551557)]:
        mask = (1 << (width * 8)) - 1
        name = next(s for s in gpu.symbols if "raw_modulus_conversion_rows_kernel" + monomorph in s)
        for n, cols, degree, keep in [(1, 1, 1, [0]), (2, 1, 127, [1]), (3, 2, 128, [2, 0]),
                                      (5, 3, 129, [3, 4]), (8, 1, 257, [3, 5, 2, 1]),
                                      (17, 1, 8192, [1, 13]), (64, 2, 7, [63, 0, 32])]:
            qs = [prime, 97, 65537, 2013265921, 998244353 if width == 4 else (1 << 49) + 7] + [1009+2*k for k in range(59)]
            count = degree*cols*2
            xs = [rng.getrandbits(width * 8) for _ in range(count*n)]
            xs[:4] = [0, mask, qs[0], qs[0]-1][:len(xs)]
            ys = [xs[i*count+j] % qs[i] for i in keep for j in range(count)]
            meta = [0]*16965
            meta[:5] = [n, len(keep), n-len(keep), 0, int(width == 4)]
            for i in range(n):
                meta[133+i], meta[16837+i] = qs[i], mask//qs[i]
            for j, i in enumerate(keep):
                meta[5+j], meta[197+j], meta[16901+j] = i, qs[i], mask//qs[i]

            def args(ins, outs):
                src, dst = [0]*384, [0]*384
                for i in range(n):
                    raw_limb(src, i, ins[0]+width*count*i, cols, degree, width, i, qs[i])
                for j, i in enumerate(keep):
                    raw_limb(dst, j, outs[0]+width*count*j, cols, degree, width, j, qs[i])
                return [wide_arg(src), wide_arg(dst), U64(ins[1]), U64(cols), U64(degree),
                        U64(count), U64(0), ct.c_uint8(0)]

            gpu.check(name, [], [struct.pack(f"<{len(xs)}{fmt}", *xs), meta],
                      struct.pack(f"<{len(ys)}{fmt}", *ys), grid=(count+127)//128, block=128, native=args)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", type=int, default=1, help="identical seeded round trips")
    tests = [matrices, rns, basis, word_ops, byte_views, row_dot_product, table_switch,
             automorphism, concat, gather, project, pe_tiles, samplers]
    parser.add_argument("--only", choices=[test.__name__ for test in tests],
                        help="run the same selected group in every round")
    args = parser.parse_args()
    if args.only:
        tests = [test for test in tests if test.__name__ == args.only]
    if args.repeat <= 0:
        parser.error("--repeat must be positive")
    if not __debug__:
        parser.error("test assertions require Python without -O")
    print("command", *sys.orig_argv)
    for path in ["mxx.json", "gpu_driver.py", "gpu_tiles.py", "test_gpu.py", "check_gpu.py"]:
        print(path, "sha256", digest((ROOT / path).read_bytes()))
    for key in ["CUDA_VISIBLE_DEVICES", "CUDA_MODULE_LOADING", "CUDA_LAUNCH_BLOCKING"]:
        print(key, os.getenv(key, "<unset>"))
    for tool in ["ptxas", "nvcc"]:
        print(subprocess.check_output([tool, "--version"], text=True).strip().splitlines()[-2])
    gpu = TestDriver()
    failures = 0
    try:
        for repeat in range(1, args.repeat+1):
            rng = random.Random(181)
            failed = False
            for test in tests:
                before, submits, reads = gpu.count, gpu.submissions, gpu.readbacks
                try:
                    test(gpu, rng)
                except Exception:
                    traceback.print_exc()
                    print(f"round {repeat} {test.__name__} failed")
                    failed = True
                else:
                    print(f"round {repeat} {test.__name__} passed {gpu.count - before} kernels "
                          f"in {gpu.submissions - submits} submissions, {gpu.readbacks - reads} readbacks")
            failures += int(failed)
    finally:
        gpu.close()
    print(f"{args.repeat} repetitions, {failures} failed, {gpu.count} kernels, "
          f"{gpu.submissions} submissions, {gpu.readbacks} readbacks")
    return int(failures > 0)


if __name__ == "__main__":
    sys.exit(main())
