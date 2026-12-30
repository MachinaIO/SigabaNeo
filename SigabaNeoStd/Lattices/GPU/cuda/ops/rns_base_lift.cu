#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_base_lift(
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
    uint64_t pow2s = params[1];
    uint64_t s = params[2];
    uint64_t d = params[3];
    uint64_t v = params[4];
    const uint64_t* a = (const uint64_t*)in_views[0].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        out[i] = rem_u64_norm(a[i], pow2s, s, d, v);
    }
}
