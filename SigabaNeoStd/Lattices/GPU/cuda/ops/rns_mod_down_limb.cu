#include "../bgv_common.cuh"

extern "C" __global__ void bgv_rns_mod_down_limb(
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
    uint64_t qk = params[1];
    uint64_t t = params[3];
    uint64_t t_inv_m = params[4];
    uint64_t m_inv_qk = params[5];
    uint64_t hm = params[6];
    uint64_t p2s_m = params[7];
    uint64_t s_m = params[8];
    uint64_t d_m = params[9];
    uint64_t v_m = params[10];
    uint64_t p2s_k = params[11];
    uint64_t s_k = params[12];
    uint64_t d_k = params[13];
    uint64_t v_k = params[14];
    const uint64_t* xk_ptr = (const uint64_t*)in_views[0].ptr;
    const uint64_t* xm_ptr = (const uint64_t*)in_views[1].ptr;
    uint64_t* out = (uint64_t*)out_views[0].ptr;
    #pragma unroll 1
    for (uint64_t i = 0ULL; i < n; ++i) {
        uint64_t xk = xk_ptr[i];
        uint64_t xm = xm_ptr[i];
        uint64_t p_lo = xm * t_inv_m;
        uint64_t p_hi = mul_hi_u64(xm, t_inv_m);
        uint64_t s_lo = p_lo + hm;
        uint64_t s_hi = p_hi + ((s_lo < p_lo) ? 1ULL : 0ULL);
        uint64_t u = rem_u128_norm(s_hi, s_lo, p2s_m, s_m, d_m, v_m);
        uint64_t ge_hm = (u >= hm) ? 1ULL : 0ULL;
        uint64_t abs_c = ge_hm ? (u - hm) : (hm - u);
        uint64_t c_k = rem_u64_norm(abs_c, p2s_k, s_k, d_k, v_k);
        uint64_t tc = mul_mod(t, c_k, p2s_k, s_k, d_k, v_k);
        uint64_t adj = ge_hm ? sub_mod(xk, tc, qk) : add_mod(xk, tc, qk);
        out[i] = mul_mod(adj, m_inv_qk, p2s_k, s_k, d_k, v_k);
    }
}
