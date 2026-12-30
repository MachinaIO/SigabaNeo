#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_centered_lift_mod(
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
    uint64_t q_src = params[1];
    uint64_t q_dst = params[2];
    const uint64_t* a = (const uint64_t*)in_views[0].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t x = a[i];
        uint64_t two_x = x + x;
        out[i] = (two_x < q_src) ? x : (q_dst - (q_src - x));
    }
}
