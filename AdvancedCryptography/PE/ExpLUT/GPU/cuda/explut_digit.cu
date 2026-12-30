// ABI v1. Launch one 256-thread block. The two u16 input planes and the
// two u32 output planes are distinct views. Status starts at zero.
#include <stdint.h>

struct View {
    uint64_t ptr;
    uint64_t bytes;
};

extern "C" __global__ void explut_digit_mul(
    const uint64_t*, const View* inputs, const View* outputs,
    void*, const uint8_t*, uint32_t*) {
    const unsigned i = threadIdx.x;
    const auto x = reinterpret_cast<const uint16_t*>(inputs[0].ptr);
    const auto y = reinterpret_cast<const uint16_t*>(inputs[1].ptr);
    const uint32_t value = uint32_t(x[i]) * uint32_t(y[i]);
    reinterpret_cast<uint32_t*>(outputs[0].ptr)[i] = value % 65537u;
    reinterpret_cast<uint32_t*>(outputs[1].ptr)[i] = value % 786433u;
}
