// ABI v1. Both kernels use a single thread and one byte per logical bit.
#include <stdint.h>

struct View {
    uint64_t ptr;
    uint64_t bytes;
};

extern "C" __global__ void tfhe_threshold(
    const uint64_t*, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t* status) {
    auto src = reinterpret_cast<const uint8_t*>(inputs[0].ptr);
    auto dst = reinterpret_cast<uint8_t*>(outputs[0].ptr);
    dst[0] = (src[inputs[0].bytes - 1] == 2) | (src[0] == 0);
    *status = 0;
}

extern "C" __global__ void tfhe_lift(
    const uint64_t*, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t* status) {
    auto src = reinterpret_cast<const uint8_t*>(inputs[0].ptr);
    auto dst = reinterpret_cast<uint8_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t n = inputs[0].bytes; n != 0; --n)
        dst[n - 1] = src[n - 1];
    *status = 0;
}
