"""Reference host for the two mxx tile instructions used by the samplers.

Arguments and results are little-endian integers with the exact bit widths
of the Fixed ports. Every digit pair goes to the original CUDA entry,
including zero factors and the padding of the last group of 256 lanes.
"""

import struct
from dataclasses import dataclass


def _draw(gpu, bits, tape):
    if len(tape) != (bits + 7) // 8:
        raise ValueError("wrong number of coin bytes")
    requests = (((), bytes([b])) for b in tape)
    buf = b"".join(out for (out,) in gpu.tiles("explut_coin_tile", requests, [1], block=1))
    return int.from_bytes(buf, "little") % (1 << bits)


def trapdoor(gpu, k, degree, rows, tape):
    if k < 2 or degree <= 0 or rows <= 0:
        raise ValueError("invalid dimensions")
    entries = k * rows
    bits = _draw(gpu, entries, tape)
    return sum(((bits >> i) & 1) << (i * k * degree) for i in range(entries))


_Q0, _Q1 = 65537, 786433
_INV = pow(_Q0, -1, _Q1)


def _scalar_products(gpu, k, pairs):
    n = (k + 15) // 16
    blocks = (n + 255) // 256

    def requests():
        for x, y in pairs:
            padded = y.to_bytes(blocks * 512, "little")
            for i in range(n):
                left = struct.pack("<H", (x >> (16*i)) & 65535) * 256
                for j in range(0, n, 256):
                    yield (left, padded[2*j:2*j+512]), b""

    total = 0
    for idx, (a, b) in enumerate(gpu.tiles("explut_digit_mul", requests(), [1024, 1024], block=256)):
        i, tile = divmod(idx % (n*blocks), blocks)
        j = tile * 256
        for lane in range(min(256, n - j)):
            u = struct.unpack_from("<I", a, 4*lane)[0]
            v = struct.unpack_from("<I", b, 4*lane)[0]
            digit = u + _Q0 * (((v - u) * _INV) % _Q1)
            total += digit << (16 * (i + j + lane))
        if i == n-1 and tile == blocks-1:
            yield total % ((1 << k) - 1)
            total = 0


def scalar_product(gpu, k, x, y):
    (value,) = _scalar_products(gpu, k, [(x, y)])
    return value


@dataclass(frozen=True)
class Preimage:
    k: int
    degree: int
    address: int
    mb: int
    layers: int
    box: int
    radius: int

    @property
    def q(self):
        return (1 << self.k) - 1

    @property
    def rows(self):
        return 1 << self.address

    @property
    def cols(self):
        return 2 * self.k

    @property
    def short(self):
        return self.rows * (self.mb + 2*self.address*self.cols) + self.cols

    @property
    def master_size(self):
        # B, H, a, A0, Ain, Aaut, d, T
        tensor = 2*self.cols*self.k
        return (2*(self.mb + self.k) + 2*self.address*2*self.cols +
                self.layers*self.cols + 2*self.cols +
                (self.layers + self.address)*tensor*2*self.cols + 2 + self.mb*self.k)

    def __post_init__(self):
        if (self.k < 2 or self.degree <= 0 or min(self.address, self.mb, self.layers) < 0 or
                self.box <= 0 or self.radius < 0 or not 2*self.radius < 1 << self.box <= self.q):
            raise ValueError("invalid dimensions or box")

    def _unpack(self, word, count, width, offset=0):
        if word < 0 or word.bit_length() > count*self.degree*width:
            raise ValueError("input exceeds port width")
        data = word.to_bytes((word.bit_length()+7)//8, "little")

        def coeff(bit):
            chunk = int.from_bytes(data[bit//8:(bit+width+7)//8], "little")
            return (((chunk >> (bit % 8)) % (1 << width)) - offset) % self.q

        return [tuple(coeff(width*(self.degree*i+j)) for j in range(self.degree)) for i in range(count)]

    def _dot(self, gpu, pairs):
        q, n = self.q, self.degree
        coeffs = ((a[i-j] if i >= j else (-a[i-j]) % q, b[j])
                  for a, b in pairs for i in range(n) for j in range(n))
        result = [0] * n
        for t, value in enumerate(_scalar_products(gpu, self.k, coeffs)):
            i = t // n % n
            result[i] = (result[i] + value) % q
        return result

    def _sigma(self, i, x):
        n, q = self.degree, self.q
        g = pow(1 + 2*n // self.rows, i, 2*n)
        out = [0]*n
        for j, a in enumerate(x):
            t = g*j % (2*n)
            out[t % n] = (out[t % n] + (a if t < n else -a)) % q
        return tuple(out)

    def _row(self, i, master, evaluated):
        zero = (0,)*self.degree
        for j in range(self.rows):
            for w in range(self.mb):
                yield self._sigma(j, master[w]) if i == j else zero
        for j in range(self.rows):
            for h in range(2*self.address):
                step = 1 << (h//2)
                shift = (j + (step if h % 2 == 0 else -step)) % self.rows
                for c in range(self.cols):
                    x = master[2*(self.mb+self.k) + h*2*self.cols + c]
                    a = self._sigma(j, x) if i == j else zero
                    if i == shift and c < self.k:
                        a = ((a[0] - (1 << c)) % self.q, *a[1:])
                    yield a
        for c in range(self.cols):
            yield evaluated[c] if i == 0 else zero

    def sample(self, gpu, master, evaluated, tape):
        m = self._unpack(master, self.master_size, self.k)
        f = self._unpack(evaluated, 2*self.cols, self.k)
        bits = _draw(gpu, self.box*self.degree*self.short, tape)
        v = self._unpack(bits, self.short, self.box, 1 << (self.box - 1))
        z = []
        for i in range(self.rows):
            y = m[-self.mb*self.k-2] if i == 0 else (0,)*self.degree
            row = self._dot(gpu, zip(self._row(i, m, f), v, strict=True))
            y = tuple((u-t) % self.q for u, t in zip(y, row, strict=True))
            z.append([tuple((u >> j) & 1 for u in y) for j in range(self.k)])
        key = []
        for i in range(self.rows):
            for w in range(self.mb):
                index = i*self.mb + w
                ts = (self._sigma(i, m[(w-self.mb)*self.k+c]) for c in range(self.k))
                row = self._dot(gpu, zip(ts, z[i], strict=True))
                v[index] = tuple((u+t) % self.q for u, t in zip(v[index], row, strict=True))
                key.extend(v[index])
            for a in z[i]:
                key.extend(a)
        if any(min(a, self.q-a) > self.radius for row in v for a in row):
            return 0
        for a in v[self.rows*self.mb:]:
            key.extend(a)
        return sum(a << (i*self.k) for i, a in enumerate(key))
