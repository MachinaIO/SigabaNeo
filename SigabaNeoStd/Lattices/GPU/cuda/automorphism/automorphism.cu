#include "ring.cuh"

struct View {
    uint64_t ptr;
    uint64_t len;
};

// ABI v1 adapter for explut::kernel<explut::Automorphism>.
// The scalar is a runtime input. The count includes every polynomial and tower.
extern "C" __global__ void mxx_ring_automorphism(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const auto scalar = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto in = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    const size_t count = params[0];
    explut::Automorphism op{out, in, params[1], scalar[0]};
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i < count) op(i);
}
