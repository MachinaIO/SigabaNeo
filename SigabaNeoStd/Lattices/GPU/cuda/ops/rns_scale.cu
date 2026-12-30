#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_scale(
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
    uint64_t c = params[2];
    uint64_t pow2s = params[3];
    uint64_t s = params[4];
    uint64_t d = params[5];
    uint64_t v = params[6];
    const uint64_t* a = (const uint64_t*)in_views[0].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        out[i] = mul_mod(a[i], c, pow2s, s, d, v);
    }
}
