// ABI v1, one thread, one output view containing two consecutive u32 limbs.
// Coins contain 128 independent little-endian 64-bit words (1024 bytes).
#include <cstdint>

struct SigabaRawView {
    uint64_t ptr;
    uint64_t len;
};

extern "C" __global__ void tfhe_uniform_residue(
    const uint64_t*, const SigabaRawView*, const SigabaRawView* outputs,
    uint8_t*, const uint8_t* coins, uint32_t* status
) {
    constexpr uint64_t q0 = 65537, q1 = 79873;
    #pragma unroll 1
    for (int i = 0; i < 128; ++i) {
        uint64_t x = coins[8 * i + 4] & 1;
        #pragma unroll
        for (int j = 3; j >= 0; --j) {
            x = (x << 8) | coins[8 * i + j];
        }
        if (x < q0 * q1) {
            auto out = reinterpret_cast<uint32_t*>(outputs[0].ptr);
            out[0] = x % q0;
            out[1] = x % q1;
            *status = 0;
            return;
        }
    }
    // ABI readback includes both limbs even on abort.
    auto out = reinterpret_cast<uint32_t*>(outputs[0].ptr);
    out[0] = 0;
    out[1] = 0;
    *status = 1;
}
