#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_cbd_sample(
    uint64_t params_ptr,
    uint64_t in_views_ptr,
    uint64_t out_views_ptr,
    uint64_t scratch_ptr,
    uint64_t coins_ptr,
    uint64_t status_ptr
) {
    (void)in_views_ptr; (void)scratch_ptr; (void)status_ptr;
    const uint64_t* params = (const uint64_t*)params_ptr;
    const ViewDesc* out_views = (const ViewDesc*)out_views_ptr;
    uint64_t n = params[0];
    uint64_t q = params[1];
    uint64_t eta = params[2];
    uint64_t hb = params[3];
    const uint8_t* coins = (const uint8_t*)coins_ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t base = i * (hb + hb);
        uint64_t pos = 0ULL;
        uint64_t neg = 0ULL;
        #pragma unroll 1
        for (uint64_t b = 0ULL; b < eta; ++b) {
            uint64_t byte_idx = b >> 3;
            uint32_t bit_idx = (uint32_t)(b & 7ULL);
            pos += (uint64_t)((coins[base + byte_idx] >> bit_idx) & 1U);
            neg += (uint64_t)((coins[base + hb + byte_idx] >> bit_idx) & 1U);
        }
        out[i] = (pos >= neg) ? (pos - neg) : (q - (neg - pos));
    }
}
