#pragma once
#include <stdint.h>

namespace sigaba::mp12 {
using u128 = unsigned __int128;
using i128 = __int128;

template<int L> struct Wide {
    uint32_t x[L];

    __host__ __device__ int cmp(const Wide &other) const {
        for (int i = L; i--;) {
            if (x[i] != other.x[i]) return x[i] < other.x[i] ? -1 : 1;
        }
        return 0;
    }

    __host__ __device__ void add(uint32_t v) {
        for (int i = 0; i < L && v; ++i) {
            x[i] += v;
            v = x[i] < v;
        }
    }

    __host__ __device__ void sub(const Wide &b) {
        uint64_t borrow = 0;
        for (int i = 0; i < L; ++i) {
            uint64_t t = uint64_t(x[i]) - b.x[i] - borrow;
            x[i] = uint32_t(t);
            borrow = t >> 63;
        }
    }

    __host__ __device__ void shl() {
        for (int i = L - 1; i > 0; --i) x[i] = (x[i] << 1) | (x[i-1] >> 31);
        x[0] <<= 1;
    }
};

template<int L>
__host__ __device__ inline Wide<L * 2> product(const Wide<L> &a, const Wide<L> &b) {
    Wide<2 * L> z{};
    for (int i = 0; i < L; ++i) {
        uint64_t carry = 0;
        for (int j = 0; j < L; ++j) {
            uint64_t v = uint64_t(a.x[i]) * b.x[j] + z.x[i+j] + carry;
            z.x[i+j] = uint32_t(v);
            carry = v >> 32;
        }
        z.x[i+L] = uint32_t(carry);
    }
    return z;
}

using Fixed = Wide<8>;    // unsigned Q32.224
using Coin = Wide<6>;     // integer in [0,2^192)

__host__ __device__ inline Wide<4> from128(u128 a) {
    return {{uint32_t(a), uint32_t(a >> 32), uint32_t(a >> 64), uint32_t(a >> 96)}};
}

// Low 192 bits, including the high limb of each signed difference.
// A 128-bit norm can occur with a 64-bit prime. Even the distance
// of a small digit from its center can then require more than 128 bits.
struct Triple {
    u128 low;
    uint64_t high;

    __host__ __device__ static Triple times(u128 x, uint64_t y) {
        u128 p = u128(uint64_t(x))*y;
        u128 q = (x>>64)*y+(p>>64);
        return {uint64_t(p)+(q<<64), uint64_t(q>>64)};
    }
    __host__ __device__ Triple operator+(Triple b) const {
        u128 l = low+b.low;
        return {l,high+b.high+(l<low)};
    }
    __host__ __device__ Triple operator-(Triple b) const {
        return {low-b.low,high-b.high-(low<b.low)};
    }
    __host__ __device__ bool negative() const { return high>>63; }
    __host__ __device__ Wide<6> words() const {
        return {{uint32_t(low),uint32_t(low>>32),uint32_t(low>>64),uint32_t(low>>96),
                 uint32_t(high),uint32_t(high>>32)}};
    }
};

// floor(2^224 n / d), saturated at 64. Called only after a prefix tie.
// Callers provide at least seven spare bits above the denominator.
template<int L>
__host__ __device__ inline Fixed quotient(Wide<L> n, Wide<L> b) {
    Fixed a{};
    for (int i = 0; i < 6; ++i) b.shl();
    if (n.cmp(b) >= 0) {
        a.x[7] = 64;
        return a;
    }
    for (int i = 229; i >= 0; --i) {
        n.shl();
        if (n.cmp(b) >= 0) {
            n.sub(b);
            a.x[i / 32] |= 1u << (i % 32);
        }
    }
    return a;
}

// The two factors may occupy 128 bits each. The squared power of two
// needs at most 70 more bits for the gadget, or 118 for a unit norm.
__host__ __device__ inline Fixed exponent(Triple distance, u128 a, u128 b, uint64_t width) {
    auto squared = product(distance.words(),distance.words());
    auto d = product(from128(a),from128(b));
    Wide<12> divisor{};
    for (int i = 0; i < 8; ++i) divisor.x[i] = d.x[i];
    for (uint64_t w = width; w > 1; w >>= 1) { divisor.shl(); divisor.shl(); }
    return quotient(squared,divisor);
}

// A lower dyadic cutoff for min(1,2^bucket exp(-pi u)), where r=floor(2^224 u).
// First round pi and u up. The 224 squarings start at 1-a/2^448. Each product is
// rounded down. For u < 64 the total absolute error, including the 192-bit floor,
// is below 2^-190 for buckets 0..15. Larger exponents have negligible mass.
__host__ __device__ __noinline__ Coin cutoff(Fixed r, unsigned bucket) {
    Coin t{};
    if (r.x[7] >= 64) return t;
    constexpr Fixed pi_up{{0x082efa99, 0x299f31d0, 0xa4093822, 0x03707344,
                           0x13198a2e, 0x85a308d3, 0x243f6a88, 3}};
    r.add(1);
    auto tmp = product(pi_up, r);
    Wide<14> a{}, b{};
    for (int i = 0; i < 8; ++i) a.x[i] = tmp.x[i+7];
    a.add(1);
    b.sub(a);
    for (int i = 0; i < 224; ++i) {
        auto square = product(b, b);
        for (int j = 0; j < 14; ++j) b.x[j] = square.x[j+14];
    }
    if (uint64_t(b.x[13]) << bucket >> 32) {
        for (auto &word : t.x) word = UINT32_MAX;
    } else {
        for (int i = 0; i < 6; ++i)
            t.x[i] = uint32_t(((uint64_t(b.x[i+8]) << 32) | b.x[i+7]) >> (32 - bucket));
    }
    return t;
}

__host__ __device__ inline Coin coin(uint64_t a, uint64_t b, uint64_t c) {
    return {{uint32_t(c), uint32_t(c >> 32), uint32_t(b), uint32_t(b >> 32),
             uint32_t(a), uint32_t(a >> 32)}};
}

} // namespace sigaba::mp12
