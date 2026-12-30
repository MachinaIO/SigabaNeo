#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_decode_2limb(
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
    uint64_t q0 = params[1];
    uint64_t q1 = params[2];
    uint64_t t = params[3];
    uint64_t scale = params[4];
    uint64_t q0_inv_q1 = params[5];
    uint64_t q0_mod_t = params[6];
    uint64_t q01_mod_t = params[7];
    uint64_t h1 = params[8];
    uint64_t p2s1 = params[9];
    uint64_t s1 = params[10];
    uint64_t d1 = params[11];
    uint64_t v1 = params[12];
    uint64_t p2st = params[13];
    uint64_t st = params[14];
    uint64_t dt = params[15];
    uint64_t vt = params[16];
    const uint64_t* w0_ptr = (const uint64_t*)in_views[0].ptr;
    const uint64_t* w1_ptr = (const uint64_t*)in_views[1].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t a0 = w0_ptr[i];
        uint64_t a1 = w1_ptr[i];
        uint64_t a0_m1 = rem_u64_norm(a0, p2s1, s1, d1, v1);
        uint64_t diff = sub_mod(a1, a0_m1, q1);
        uint64_t k = mul_mod(diff, q0_inv_q1, p2s1, s1, d1, v1);
        uint64_t a0_mt = rem_u64_norm(a0, p2st, st, dt, vt);
        uint64_t k_mt = rem_u64_norm(k, p2st, st, dt, vt);
        uint64_t q0k_mt = mul_mod(q0_mod_t, k_mt, p2st, st, dt, vt);
        uint64_t w_mod_t = add_mod(a0_mt, q0k_mt, t);
        uint64_t two_a0 = a0 + a0;
        uint64_t is_nonneg = ((k < h1) || (k == h1 && two_a0 < q0)) ? 1ULL : 0ULL;
        uint64_t c_mod_t = is_nonneg ? w_mod_t : sub_mod(w_mod_t, q01_mod_t, t);
        out[i] = mul_mod(c_mod_t, scale, p2st, st, dt, vt);
    }
}
