#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_select(
    uint64_t params_ptr,
    uint64_t in_views_ptr,
    uint64_t out_views_ptr,
    uint64_t scratch_ptr,
    uint64_t coins_ptr,
    uint64_t status_ptr
) {
    (void)scratch_ptr; (void)coins_ptr; (void)status_ptr;
    const uint64_t* params = (const uint64_t*)params_ptr;
    const ViewDesc* in_views = (const ViewDesc*)in_views_ptr;
    const ViewDesc* out_views = (const ViewDesc*)out_views_ptr;
    uint64_t n = params[0];
    const uint8_t* flag_ptr = (const uint8_t*)in_views[0].ptr;
    const uint64_t* a = (const uint64_t*)in_views[1].ptr;
    const uint64_t* b = (const uint64_t*)in_views[2].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    const uint64_t* src = (flag_ptr[0] != 0) ? a : b;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        out[i] = src[i];
    }
}
