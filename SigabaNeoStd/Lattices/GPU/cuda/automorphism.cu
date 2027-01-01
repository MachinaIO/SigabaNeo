// ABI v1 adapter for the evaluation-slot permutation.
#include <cstddef>
#include <cstdint>
#include <cuda_runtime.h>

namespace {
using Word = uint64_t;

#define SLOT_HD __host__ __device__
SLOT_HD inline size_t reverseBits(size_t i, size_t n) {
    size_t r = 0;
    for (; n > 1; n >>= 1, i >>= 1) r = 2*r+(i&1);
    return r;
}

SLOT_HD inline size_t sourceSlot(size_t s, size_t n, size_t k) {
    size_t e = (2*reverseBits(s,n)+1)*k % (2*n);
    return reverseBits(e/2,n);
}
#undef SLOT_HD

#define PE_HD __host__ __device__
// Non-aliasing permutation. k must be odd. Slot s evaluates at
// psi^(2 rev(s)+1), so sigma_k reads the slot whose exponent is k times that.
struct Automorphism {
    Word *out;
    const Word *in;
    size_t n, k;
    PE_HD void operator()(size_t i) const {
        size_t s = i % n;
        out[i] = in[i-s+sourceSlot(s,n,k)];
    }
};
#undef PE_HD

struct View {
    uint64_t ptr;
    uint64_t len;
};
}

// The scalar is a runtime input. The count includes every polynomial and tower.
extern "C" __global__ void lattice_ring_automorphism(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const auto scalar = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto in = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    const size_t count = params[0];
    Automorphism op{out, in, params[1], scalar[0]};
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i < count) op(i);
}
