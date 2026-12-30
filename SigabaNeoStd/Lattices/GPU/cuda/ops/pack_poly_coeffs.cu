// ABI v1, one thread. Input: one u64 message bit. Output: one u64 holding the 32-bit encoding
// of plus or minus one eighth of the torus.
#include <stdint.h>

struct View {
    uint64_t ptr;
    uint64_t bytes;
};

extern "C" __global__ void tfhe_pack_poly_coeffs(
    const uint64_t*, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const auto message = *reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    *reinterpret_cast<uint64_t*>(outputs[0].ptr) = message ? (1ull << 29) : 7 * (1ull << 29);
}
