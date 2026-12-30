// ABI v1, one thread. Params: output words. Inputs: an exponent `e` and a sign bit `s`.
// Writes `X^e * (±Q/8) * (1 + X + ... + X^1023)` as 1024 pairs of CRT limbs. The coefficient
// of `X^i` keeps its sign exactly when bit 10 of `i - e` is zero.
#include "word_common.cuh"

constexpr uint64_t Q0 = 65537, Q1 = 79873, X = Q0 * Q1 / 8;

extern "C" __global__ void tfhe_multiply_monomial(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t n = params[0];
    const uint64_t e = *reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const uint64_t s = *reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t i = 0; i < n; ++i) {
        const uint64_t negative = (((((i >> 1) - e) >> 10) + s) & 1) ^ 1;
        const uint64_t lo = negative ? Q0 - X % Q0 : X % Q0;
        const uint64_t hi = negative ? Q1 - X % Q1 : X % Q1;
        out[i] = i & 1 ? hi : lo;
    }
}
