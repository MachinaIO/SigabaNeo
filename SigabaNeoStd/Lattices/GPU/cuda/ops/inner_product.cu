// ABI v1, one thread. Params: rows. Inputs: a row-major word matrix with 630 columns
// (the LWE rank) and one bit vector. `out[i] = (sum_j a[i][j] * s[j]) % 2^32`. Serves `innerProduct` (one row) and `batchInnerProduct`.
#include "word_common.cuh"

extern "C" __global__ void tfhe_inner_product(
    const uint64_t* params, const View* inputs, const View* outputs, void*,
    const uint8_t*, uint32_t*) {
    const uint64_t rows = params[0], cols = 630;
    auto a = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const auto s = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    const auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    #pragma unroll 1
    for (uint64_t i = 0; i < rows; ++i) {
        uint64_t sum = 0;
        #pragma unroll 1
        for (uint64_t j = 0; j < cols; ++j) sum += a[i * cols + j] * s[j];
        out[i] = sum & 0xffffffffull;
    }
}
