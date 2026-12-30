#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_negacyclic_mul(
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
    uint64_t q = params[1];
    uint64_t pow2s = params[2];
    uint64_t s = params[3];
    uint64_t d = params[4];
    uint64_t v = params[5];
    const uint64_t* a = (const uint64_t*)in_views[0].ptr;
    const uint64_t* b = (const uint64_t*)in_views[1].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t acc = 0ULL;
        #pragma unroll 1
        for (uint64_t j = 0ULL; j < n; ++j) {
            uint64_t av = a[j];
            if (j <= i) {
                uint64_t p = mul_mod(av, b[i - j], pow2s, s, d, v);
                acc = add_mod(acc, p, q);
            } else {
                uint64_t p = mul_mod(av, b[n + i - j], pow2s, s, d, v);
                acc = sub_mod(acc, p, q);
            }
        }
        out[i] = acc;
    }
}
