#pragma once
#include <stdint.h>

struct ViewDesc {
    uint64_t ptr;
    uint64_t len;
};

__device__ __forceinline__ uint64_t add_mod(uint64_t a, uint64_t b, uint64_t q) {
    uint64_t s = a + b;
    return (s >= q) ? (s - q) : s;
}

__device__ __forceinline__ uint64_t sub_mod(uint64_t a, uint64_t b, uint64_t q) {
    return (a >= b) ? (a - b) : (a + (q - b));
}

__device__ __forceinline__ uint64_t mul_hi_u64(uint64_t a, uint64_t b) {
    return __umul64hi(a, b);
}

// Exact division-free remainder `(u_hi * 2^64 + u_lo) % q` for any `3 <= q <= 2^63`
// and `(u_hi, u_lo) < q * 2^63`, given precomputed `(pow2s, s, d, v)`.
__device__ __forceinline__ uint64_t rem_u128_norm(
    uint64_t u_hi, uint64_t u_lo,
    uint64_t pow2s, uint64_t s, uint64_t d, uint64_t v
) {
    uint64_t u0 = u_lo * pow2s;
    uint64_t u1 = u_hi * pow2s + mul_hi_u64(u_lo, pow2s);

    uint64_t qv_lo = u1 * v;
    uint64_t qv_hi = mul_hi_u64(u1, v);
    uint64_t sum_lo = qv_lo + u0;
    uint64_t carry = (sum_lo < qv_lo) ? 1ULL : 0ULL;
    uint64_t q_est = qv_hi + carry + u1;

    uint64_t qd_lo = q_est * d;
    uint64_t qd_hi = mul_hi_u64(q_est, d);
    uint64_t borrow0 = (u0 < qd_lo) ? 1ULL : 0ULL;
    uint64_t r0 = u0 - qd_lo;
    uint64_t r1 = u1 - qd_hi - borrow0;

    // Two 128-bit conditional subtractions of `(0, d)` bring `0 <= r < 3*d` into `[0, d)`.
    uint64_t ge1 = (r1 != 0ULL || r0 >= d) ? 1ULL : 0ULL;
    uint64_t sub1 = ge1 ? d : 0ULL;
    uint64_t b1 = (r0 < sub1) ? 1ULL : 0ULL;
    r0 = r0 - sub1;
    r1 = r1 - b1;

    uint64_t ge2 = (r1 != 0ULL || r0 >= d) ? 1ULL : 0ULL;
    uint64_t sub2 = ge2 ? d : 0ULL;
    r0 = r0 - sub2;

    return r0 >> (s & 63ULL);
}

__device__ __forceinline__ uint64_t rem_u64_norm(
    uint64_t a, uint64_t pow2s, uint64_t s, uint64_t d, uint64_t v
) {
    return rem_u128_norm(0ULL, a, pow2s, s, d, v);
}

__device__ __forceinline__ uint64_t mul_mod(
    uint64_t a, uint64_t b, uint64_t pow2s, uint64_t s, uint64_t d, uint64_t v
) {
    return rem_u128_norm(mul_hi_u64(a, b), a * b, pow2s, s, d, v);
}
