#include "project.cuh"

template __global__ void raw_modulus_conversion_rows_kernel<uint64_t>(RawCrtSources, RawCrtSources, const ModulusConversionMetadata*, size_t, size_t, size_t, size_t, bool);
