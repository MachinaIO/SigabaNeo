// ABI v1, one thread. Params: words. Rounds LWE words to the modulus 2N = 2048:
// `out[i] = (a[i] * 2048 + 2^31) / 2^32`.
#include "word_common.cuh"

extern "C" __global__ void tfhe_modulus_switch(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t n = params[0];
    const auto a = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t i = 0; i < n; ++i) {
        out[i] = (a[i] * 2048 + (1ull << 31)) >> 32;
    }
}
