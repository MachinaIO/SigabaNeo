// ABI v1 helpers of the word-array kernels (one thread, 64-bit words).
#pragma once
#include <stdint.h>

struct View {
    uint64_t ptr;
    uint64_t bytes;
};

// `x % m` for the reciprocal `r = ceil(2^64 / m)`, exact whenever `x * (r * m - 2^64) < 2^64`.
__device__ __forceinline__ uint64_t rem_small(uint64_t x, uint64_t m, uint64_t r) {
    return x - __umul64hi(x, r) * m;
}
