// ABI v1, one thread. Input and output: 1024 pairs of CRT limbs of a negacyclic polynomial.
// Coefficient 0 is copied and coefficient `i > 0` is `-a[1024 - i]`, one limb at a time.
#include "word_common.cuh"

extern "C" __global__ void tfhe_transpose(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t n = params[0];
    const auto a = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t i = 0; i < n; ++i) {
        const uint64_t odd = i & 1, m = odd ? 79873 : 65537;
        const uint64_t x = a[i < 2 ? i : n + 2 * odd - i];
        const uint64_t top = x ? m : 0;
        const uint64_t y = top > x ? top - x : 0;
        out[i] = i < 2 ? x : y;
    }
}
