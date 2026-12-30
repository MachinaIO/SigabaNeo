// ABI v1, one thread. Params: samples, modulus. Coins: 258 bits per sample, low bits first.
// `out[k] = (sum of the first 129 bits - sum of the last 129 bits) mod q` of the bits of sample `k`.
#include "word_common.cuh"

namespace {
__device__ __forceinline__ uint64_t coin_bit(const uint8_t* coins, uint64_t j) {
    return (static_cast<uint64_t>(coins[j >> 3]) >> (j & 7)) & 1;
}
}  // namespace

extern "C" __global__ void tfhe_gaussian_sample(
    const uint64_t* params, const View*, const View* outputs, void*,
    const uint8_t* coins, uint32_t*) {
    const uint64_t n = params[0], q = params[1];
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t k = 0; k < n; ++k) {
        // The offset 129 keeps the partial sums nonnegative.
        uint64_t sum = 129, j = k * 258, i = 0;
        #pragma unroll 1
        do sum = sum + coin_bit(coins, j + i) - coin_bit(coins, j + i + 129);
        while (++i < 129);
        out[k] = (sum < 129 ? sum + q : sum) - 129;
    }
}
