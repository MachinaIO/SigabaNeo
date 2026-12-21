#include "pe_shoup.cuh"

using explut::shoup::Word;

// Single-lane launches for the same helpers used by the ring backend.
extern "C" __global__ void pe_mac(Word *out, Word x, Word w, Word pre,
                                  Word acc, Word q) {
    explut::shoup::pe_mac(out, x, w, pre, acc, q);
}

extern "C" __global__ void pe_phase(Word *out, Word y, Word z, Word q) {
    explut::shoup::pe_phase(out, y, z, q);
}

extern "C" __global__ void pe_factor(Word *out, Word w, Word q,
                                     Word reciprocal, Word rest) {
    *out = explut::shoup::pe_factor(w, q, reciprocal, rest);
}
