// ABI v1, one thread. Params: output words `n`, the offset `s` of the second limb, then two
// complementary masks. The first mask selects the conversion of the CRT pair
// `(x, y) = (a[2i], a[2i + s])`: it lifts the pair to `v = x + q0 * ((y - x) / q0 mod q1)` and
// rounds `v * 2^32 / (q0 * q1)`, by two 16-bit steps of a long division. The second mask
// selects a copy of `x`; the copy uses `s = 0`.
#include "word_common.cuh"

constexpr uint64_t Q1 = 79873, Q = 65537 * Q1;
constexpr uint64_t R1 = ~0ull / Q1 + 1;
// `ceil(2^96 / Q)`.
constexpr uint64_t R = (uint64_t)((((unsigned __int128)1 << 96) + Q - 1) / Q);

// `x / Q` for `x < 2^63`.
__device__ __forceinline__ uint64_t div_q(uint64_t x) { return __umul64hi(x, R) >> 32; }

extern "C" __global__ void tfhe_extract(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t n = params[0], s = params[1], convert = params[2], copy = params[3];
    const auto a = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t i = 0; i < n; ++i) {
        const uint64_t x = a[2 * i], y = a[2 * i + s] + Q1;
        const uint64_t d = rem_small((y > x ? y - x : 0) * 11416, Q1, R1);
        const uint64_t t = (x + 65537 * d) << 16;
        const uint64_t h = div_q(t);
        const uint64_t l = div_q(((t - h * Q) << 16) + Q / 2);
        out[i] = (((h << 16) + l) & convert) + (x & copy);
    }
}
