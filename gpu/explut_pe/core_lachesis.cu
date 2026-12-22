#include "ring_shoup.cuh"

using namespace explut::shoup;

// Scalar verification entry points. Launch exactly one lane per invocation.
extern "C" __global__ void shoup_mul(Word *out, Word x, Word w, Word pre, Word q) {
    *out = mul(x, w, pre, q);
}

extern "C" __global__ void dif(Word *out, Word x, Word y, Word w, Word pre, Word q) {
    butterfly<false>(out, x, y, w, pre, q);
}

extern "C" __global__ void dit(Word *out, Word x, Word y, Word w, Word pre, Word q) {
    butterfly<true>(out, x, y, w, pre, q);
}

extern "C" __global__ void aut(Word *out, const Word *in, Word s, Word k, unsigned bits) {
    out[s] = in[sourceSlot(s, k, bits)];
}

extern "C" __global__ void dc_step(Word *out, Word x, Word r, Word d,
                                     Word q, Word inv, Word pre) {
    *out = dc(x, r, d, q, inv, pre);
}
