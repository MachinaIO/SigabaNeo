// ABI v1, one thread. Params: words, shift and mask of the column index, terms per word, row stride
// of the matrix, row and coefficient strides of the bits, then the even and odd moduli with their
// reciprocals. Inputs: a word matrix and one bit per 64-bit word.
//
// Word `k` lies in row `r = k >> shift` at column `c = k & mask`, limb `c & 1` of coefficient
// `j = c >> 1`. It is the negacyclic sum over `t < terms` of
// `a[r * stride + 2 * (j - t mod 1024) + (c & 1)] * s[r * row_bits + j * coeff_bits + t]`.
//
// Without terms the output is the gadget column of the bootstrapping key: `a[0]` is the side, and
// each bit selects the powers of 64 in its 12 rows.
#include "word_common.cuh"

extern "C" __global__ void tfhe_matrix_mul(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t n = params[0], terms = params[3];
    const auto a = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto s = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    if (terms == 0) {
        const uint64_t side = a[0];
        #pragma unroll 1
        for (uint64_t k = 0; k < n; ++k) {
            const uint64_t row = k >> 11;
            const uint64_t bit = __umul64hi(row, 1537228672809129302ull);
            const uint64_t t = row - bit * 12;
            // Rows 0-5 belong to the secret side, and rows 3-5 and 9-11 to the odd limb.
            const uint64_t own = (0x03full >> t) & 1, odd = (0xe38ull >> t) & 1;
            const uint64_t first = (k & 2046) == 0;
            const uint64_t use = s[bit] & (own + side + 1) & (side | first) & (odd + k + 1);
            out[k] = use << ((0x06180c30186030c0ull >> (5 * t)) & 31);
        }
        return;
    }
    const uint64_t shift = params[1], mask = params[2];
    const uint64_t stride = params[4], row_bits = params[5], coeff_bits = params[6];
    const uint64_t m0 = params[7], r0 = params[8], m1 = params[9], r1 = params[10];
    #pragma unroll 1
    for (uint64_t k = 0; k < n; ++k) {
        const uint64_t r = k >> shift, c = k & mask, odd = k & 1, j = c >> 1;
        const uint64_t m = odd ? m1 : m0;
        const uint64_t* const x = a + (r * stride + odd);
        const uint64_t* const b = s + (r * row_bits + j * coeff_bits);
        uint64_t sum = 0, t = 0;
        #pragma unroll 1
        do {
            const uint64_t w = x[2 * ((j - t) & 1023)];
            sum += b[t] * (j < t ? (m << 16) - w : w);
        } while (++t < terms);
        out[k] = rem_small(sum, m, odd ? r1 : r0);
    }
}
