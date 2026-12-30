#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_uniform_sample(
    uint64_t params_ptr,
    uint64_t in_views_ptr,
    uint64_t out_views_ptr,
    uint64_t scratch_ptr,
    uint64_t coins_ptr,
    uint64_t status_ptr
) {
    (void)in_views_ptr; (void)scratch_ptr;
    const uint64_t* params = (const uint64_t*)params_ptr;
    const ViewDesc* out_views = (const ViewDesc*)out_views_ptr;
    uint64_t n = params[0];
    uint64_t trials = params[2];
    uint64_t lim = params[3];
    uint64_t pow2s = params[4];
    uint64_t s = params[5];
    uint64_t d = params[6];
    uint64_t v = params[7];
    const uint64_t* coin_words = (const uint64_t*)coins_ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    uint32_t* status = (uint32_t*)status_ptr;
    uint32_t aborted = 0U;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t base = i * trials;
        uint64_t found = 0ULL;
        uint64_t val = 0ULL;
        #pragma unroll 1
        for (uint64_t r = 0ULL; r < trials; ++r) {
            uint64_t u = coin_words[base + r];
            if (found == 0ULL && u < lim) {
                val = rem_u64_norm(u, pow2s, s, d, v);
                found = 1ULL;
            }
        }
        if (found == 0ULL) {
            aborted = 1U;
        }
        out[i] = val;
    }
    if (aborted != 0U) {
        status[0] = 1U;
    }
}
