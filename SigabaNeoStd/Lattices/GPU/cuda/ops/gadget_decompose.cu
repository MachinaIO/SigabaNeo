// ABI v1, one thread. Params: output words. Digit `i % 8` in base 4 of the 16 high bits of
// `a[i / 8]`, rounded to nearest.
#include "word_common.cuh"

extern "C" __global__ void tfhe_gadget_decompose(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t n = params[0];
    const auto a = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t i = 0; i < n; ++i)
        out[i] = ((a[i >> 3] + 32768) >> (16 + 2 * (i & 7))) & 3;
}
