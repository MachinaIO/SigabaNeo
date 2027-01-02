#pragma once
// Matrix view used by the MP12 transform and multiplication kernels.
// See SigabaNeoStd/GPU/CUDA-LICENSE.
#include <stddef.h>
#include <stdint.h>

namespace sigaba::mp12 {
// The address points at coefficient zero of the first polynomial. The six
// 64-bit words are packed in the same order as in Compiled/Launch.lean.
struct RawMatrixLimb {
    uint64_t address;
    uint64_t row_stride_bytes;
    uint64_t column_stride_bytes;
    uint64_t coefficient_stride_bytes;
    uint32_t word_bytes;
    uint32_t crt_limb_index;
    uint64_t modulus;
};
static_assert(sizeof(RawMatrixLimb) == 48);

__device__ __forceinline__ uint8_t *raw_matrix_cell(
    const RawMatrixLimb &limb, size_t poly, size_t coefficient, size_t columns) {
    const size_t row = poly / columns;
    const size_t column = poly - row * columns;
    return reinterpret_cast<uint8_t *>(limb.address + row * limb.row_stride_bytes +
                                       column * limb.column_stride_bytes +
                                       coefficient * limb.coefficient_stride_bytes);
}

__device__ __forceinline__ uint64_t raw_matrix_load(
    const RawMatrixLimb &limb, size_t poly, size_t coefficient, size_t columns) {
    const uint8_t *address = raw_matrix_cell(limb, poly, coefficient, columns);
    return limb.word_bytes == 4 ? *reinterpret_cast<const uint32_t *>(address)
                                : *reinterpret_cast<const uint64_t *>(address);
}

__device__ __forceinline__ void raw_matrix_store(
    const RawMatrixLimb &limb, size_t poly, size_t coefficient, size_t columns, uint64_t value) {
    uint8_t *address = raw_matrix_cell(limb, poly, coefficient, columns);
    if (limb.word_bytes == 4)
        *reinterpret_cast<uint32_t *>(address) = static_cast<uint32_t>(value);
    else
        *reinterpret_cast<uint64_t *>(address) = value;
}
} // namespace sigaba::mp12
