#include "pe_shoup.cuh"
using namespace explut::shoup;

// One CTA per launch. Each active lane owns a distinct array position.
// For a butterfly, x and y point to the two halves of a span.
// The host supplies one w and floor(w * 2^64/q) per active position.
extern "C" __global__ void stage_mul(Word *x, const Word *w, const Word *pre, Word q) {
    unsigned i = threadIdx.x;
    x[i] = mul(x[i], w[i], pre[i], q);
}

extern "C" __global__ void stage_dif(Word *x, Word *y, const Word *w, const Word *pre, Word q) {
    unsigned i = threadIdx.x;
    Word pair[2];
    butterfly<false>(pair, x[i], y[i], w[i], pre[i], q);
    x[i] = pair[0];
    y[i] = pair[1];
}

extern "C" __global__ void stage_dit(Word *x, Word *y, const Word *w, const Word *pre, Word q) {
    unsigned i = threadIdx.x;
    Word pair[2];
    butterfly<true>(pair, x[i], y[i], w[i], pre[i], q);
    x[i] = pair[0];
    y[i] = pair[1];
}

extern "C" __global__ void stage_dc(Word *x, const Word *r, Word d, Word q, Word inv, Word pre) {
    unsigned i = threadIdx.x;
    x[i] = dc(x[i], r[i], d, q, inv, pre);
}

extern "C" __global__ void stage_aut(Word *out, const Word *in, Word k, unsigned bits) {
    unsigned i = threadIdx.x;
    out[i] = in[sourceSlot(i, k, bits)];
}
