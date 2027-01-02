#pragma once
#include <cstdint>

// ABI v1. The planner validates sizes and keeps input and output views
// disjoint. Status starts at zero. Any sampler may flag exhaustion.
namespace lattice {
using Word = uint64_t;
using Wide = unsigned __int128;

struct View {
    Word ptr, bytes;

    __device__ Word load(Word i, Word width = 8) const {
        return width == 4 ? reinterpret_cast<const uint32_t *>(ptr)[i]
                          : reinterpret_cast<const Word *>(ptr)[i];
    }
    __device__ uint8_t byte(Word i) const { return reinterpret_cast<const uint8_t *>(ptr)[i]; }
    __device__ void store(Word i, Word x, Word width = 8) const {
        if (width == 4) reinterpret_cast<uint32_t *>(ptr)[i] = x;
        else reinterpret_cast<Word *>(ptr)[i] = x;
    }
};

#define KERNEL(name) extern "C" __global__ void lattice_rt_##name( \
    const Word *params, const View *in, const View *out, Word *scratch, \
    const Word *coins, uint32_t *status)
#define FOR_EACH(i, count) \
    for (Word i = Word(blockIdx.x) * blockDim.x + threadIdx.x; i < (count); \
         i += Word(gridDim.x) * blockDim.x)

// The planner passes floor((2^128-1)/m) once for each public divisor.
// Keeping the high and low halves of the estimate handles the full range
// of products. The estimate is exact or one too small.
struct Reciprocal {
    Word lo, hi;

    __device__ Wide estimate(Wide x) const {
        Word a = x, b = x >> 64;
        Wide mid = Wide(a) * hi + __umul64hi(a, lo);
        Wide cross = Wide(b) * lo + Word(mid);
        return Wide(b) * hi + (mid >> 64) + (cross >> 64);
    }
};

__device__ inline Wide modulus(Word q) { return q ? Wide(q) : Wide(1) << 64; }

// A single-word dividend needs only the upper word of the reciprocal.
// Comparing the untruncated remainder also works for d = 1.
struct Divider {
    Word d, mu;
    __device__ operator Word() const { return d; }
};
__device__ inline Word operator/(Word x, Divider m) {
    Word t = __umul64hi(x, m.mu);
    return t + Word(x - t * m.d >= m.d);
}
__device__ inline Word operator%(Word x, Divider m) {
    Word r = x - __umul64hi(x, m.mu) * m.d;
    return r >= m.d ? r - m.d : r;
}

// A zero word represents the modulus 2^64, including for wide division.
struct Divisor {
    Word q;
    Reciprocal inv;
    __device__ Word reduce(Wide x) const {
        Wide r = x - inv.estimate(x) * q;
        return Word(r) - (r >= q ? q : 0);
    }
    __device__ Word mul(Word a, Word b) const { return reduce(Wide(a) * b); }
    __device__ Word divide(Wide x, Word &rem) const {
        if (!q) {
            rem = x;
            return x >> 64;
        }
        Wide t = inv.estimate(x);
        Wide r = x - t * q;
        Word high = r >= q;
        rem = Word(r) - (high ? q : 0);
        return Word(t) + high;
    }
};

// Contiguous [row][column][limb][coefficient], in coefficient or evaluation form.
struct Matrix {
    const Word rows;
    const Divider cols, n, limbs, step;
    const Word width;
    const Word *q, *arg;

    __device__ explicit Matrix(const Word *p) :
        rows(p[0]), cols{p[1], p[5]}, n{p[2], p[6]}, limbs{p[3], p[7]},
        step{p[2] * p[3], p[8]}, width(p[4]), q(p + 9), arg(q + 3 * limbs) {}

    __device__ Word polys() const { return rows * cols; }
    __device__ Divider stride() const { return step; }
    __device__ Word size() const { return polys() * stride(); }
    __device__ Divider field(Word l) const { return {q[l], q[limbs + 2*l + 1]}; }
    __device__ Divider mod(Word i) const { return field(i / n % limbs); }
    __device__ Divisor divisor(Word l) const {
        return {q[l], {q[limbs + 2*l], q[limbs + 2*l + 1]}};
    }
    __device__ Word at(View v, Word i) const { return v.load(i, width); }
    __device__ void put(View v, Word i, Word x) const { v.store(i, x, width); }
};

// Add and subtract take reduced operands.
__device__ inline Word norm(Word x, Divider q) { return x % q; }
__device__ inline Word neg(Word x, Word q) { return x ? q - x : 0; }
__device__ inline Word add(Word a, Word b, Word q) {
    Word c = a + b;
    return c < a || c >= q ? c - q : c;
}
__device__ inline Word sub(Word a, Word b, Word q) { return a < b ? a - b + q : a - b; }
__device__ inline Word residue(int64_t x, Divider q) {
    return x < 0 ? neg(norm(Word(0) - Word(x), q), q) : norm(Word(x), q);
}
// Each integer consists of a sign word followed by little-endian magnitude words.
__device__ inline Word integer(View input, Word i, Word words, Divisor m) {
    Word first = i * (words + 1), x = 0;
    #pragma unroll 1
    for (Word j = words; j; --j)
        x = m.reduce((Wide(x) << 64) | input.load(first + j));
    return input.load(first) ? neg(x, m.q) : x;
}
__device__ inline Word power(Word a, Word e, Divisor m) {
    Word y = 1;
    #pragma unroll 1
    for (; e; e >>= 1) {
        if (e & 1) y = m.mul(y, a);
        a = m.mul(a, a);
    }
    return y;
}
__device__ inline Word reverse(Word x, Word n) {
    return n == 1 ? 0 : __brevll(x) >> __clzll(n - 1);
}
} // namespace lattice
