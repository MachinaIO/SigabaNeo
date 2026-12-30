#include "matrix.cuh"

    constexpr size_t kRawNttLimbs = 16;

extern "C" {
    // Copies of several equal-shape (source, destination) windows, one
    // entry per window and limb; blockIdx.z picks the entry.
    struct RawCopyBatch
    {
        MxxRawMatrixLimb source[kRawNttLimbs];
        MxxRawMatrixLimb destination[kRawNttLimbs];
        uint64_t columns[kRawNttLimbs];
        uint64_t polys[kRawNttLimbs];
    };
    static_assert(sizeof(RawCopyBatch) < 4096, "bounded raw copy kernel arguments");

    __global__ void raw_matrix_copy_batch_kernel(RawCopyBatch batch, size_t degree,
                                                 size_t poly_offset)
    {
        const size_t coefficient = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
        const uint32_t entry = blockIdx.z;
        const size_t poly = poly_offset + blockIdx.y;
        if (coefficient >= degree || poly >= batch.polys[entry])
            return;
        raw_matrix_store(batch.destination[entry], poly, coefficient, batch.columns[entry],
                         raw_matrix_load(batch.source[entry], poly, coefficient, batch.columns[entry]));
    }
}
