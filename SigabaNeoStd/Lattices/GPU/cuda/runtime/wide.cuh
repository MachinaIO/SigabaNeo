#pragma once
#include "words.cuh"

// Unreduced integer operations for moduli wider than a machine word.
// The data type here is part of the operation, independent of CRT storage.
// A plan can split the windows and the contraction without changing the sum.
namespace lattice {

// Per group, left has t digits and right has t + windows - 1. Neighboring
// lanes read adjacent digits of right and broadcast the same digit of left.
// Reversing and padding one input gives every diagonal of a full product.
KERNEL(window_dot) {
    Word windows = params[0], count = windows * params[1];
    Word terms = params[2] * params[3];
    const auto *left = reinterpret_cast<const uint16_t *>(in[0].ptr);
    const auto *right = reinterpret_cast<const uint16_t *>(in[1].ptr);
    FOR_EACH(i, count) {
        Word group = i / windows;
        const auto *x = left + group * terms;
        const auto *y = right + group * (terms - 1) + i;
        Word acc = 0;
        // Exact for up to 2^32 terms, modular for longer contractions.
        #pragma unroll 1
        for (Word j = 0; j < terms; ++j)
            acc += uint32_t(x[j]) * uint32_t(y[j]);
        out[0].store(i, acc);
    }
}

// Keep the carry bit. An ordinary modular addition loses it.
KERNEL(widen_add) {
    Word count = params[0] * params[1] * params[2] * params[3];
    FOR_EACH(i, count)
        out[0].store(i, in[0].load(i, 4) + in[1].load(i, 4));
}

// One comparison per row of two limb-major arrays. Most significant
// words come first. A comparison ends at the first unequal word.
KERNEL(wide_lt) {
    Word count = params[0] * params[1], limbs = params[2] * params[3];
    FOR_EACH(i, count) {
        Word result = 0;
        #pragma unroll 1
        for (Word j = 0; j < limbs; ++j) {
            Word k = j * count + i;
            Word x = in[0].load(k), y = in[1].load(k);
            if (x != y) {
                result = x < y;
                break;
            }
        }
        out[0].store(i, result);
    }
}

// A packed bit tape may have a partial final word. The caller clears the
// unused positions when packing. Each output counts one full input word.
KERNEL(bit_count) {
    Word count = params[0] * params[1] * params[2] * params[3];
    FOR_EACH(i, count)
        out[0].store(i, __popcll(in[0].load(i)));
}
} // namespace lattice
