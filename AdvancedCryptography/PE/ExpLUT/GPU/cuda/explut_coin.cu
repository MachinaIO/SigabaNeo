// One block of one lane. ABI v1 initializes status to success.
#include <stdint.h>

struct View {
    uint64_t ptr;
    uint64_t bytes;
};

extern "C" __global__ void explut_coin_tile(
    const uint64_t*, const View*, const View* outputs,
    void*, const uint8_t* coins, uint32_t*) {
    reinterpret_cast<uint8_t*>(outputs[0].ptr)[0] = coins[0];
}
