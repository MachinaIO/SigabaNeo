#include "matrix.cuh"

    constexpr size_t kRawNttLimbs = 16;

extern "C" {
    // The views of one operand for every limb of a launch; blockIdx.z picks
    // the limb, so one kernel covers all limbs of up to kRawNttLimbs.
    struct RawLimbSet
    {
        MxxRawMatrixLimb limb[kRawNttLimbs];
    };

__global__ void raw_matrix_column_gather_kernel(RawLimbSet sources, RawLimbSet destinations,
    const uint64_t *index, size_t first, size_t stride, size_t count,
    size_t source_columns, size_t columns, size_t rows, size_t degree)
{
    const size_t iteration = static_cast<size_t>(*index);
    if (iteration >= count) return;
    const auto source = sources.limb[blockIdx.z];
    const auto destination = destinations.limb[blockIdx.z];
    const size_t coefficient = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
    if (coefficient >= degree) return;
    for (size_t polynomial = blockIdx.y; polynomial < rows * columns; polynomial += gridDim.y) {
        const size_t row = polynomial / columns;
        const size_t column = first + iteration * stride + polynomial % columns;
        raw_matrix_store(destination, polynomial, coefficient, columns,
            raw_matrix_load(source, row * source_columns + column, coefficient, source_columns));
    }
}
}
