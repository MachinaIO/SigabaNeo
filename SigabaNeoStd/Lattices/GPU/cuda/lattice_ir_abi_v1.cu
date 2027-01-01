// Shared LatticeIR ABI v1 RNS and matrix kernels extracted from the upstream implementation.
//
// Every entry point conforms strictly to the SigabaNeo ABI v1 PTX signature:
//   (const uint64_t* params,
//    const SigabaRawView* inputs,
//    const SigabaRawView* outputs,
//    uint8_t* scratch,
//    const uint8_t* coins,
//    uint32_t* status)
// and stays within the 48 KiB dynamic shared-memory cap.

#include <cstdint>


struct SigabaRawView {
    uint64_t ptr;
    uint64_t len;
};

namespace {

// Cooperative launches only. ABI v1 initializes status to zero. Each CTA
// contributes one arrival, with CTA zero adding the bias that flips bit 31
// exactly on the last arrival. The acquire/release chain publishes all CTA
// writes. An even number of barriers restores status to zero without racing
// waiters. All CTAs must be concurrently resident (cuLaunchCooperativeKernel).
__device__ __forceinline__ void grid_barrier(uint32_t* status) {
    __syncthreads();
    if (threadIdx.x == 0) {
        constexpr uint32_t sense = 1u << 31;
        const uint32_t delta = blockIdx.x == 0 ? sense - (gridDim.x - 1) : 1;
        const uint32_t old = __nv_atomic_fetch_add(status, delta, __NV_ATOMIC_ACQ_REL,
                                                    __NV_THREAD_SCOPE_DEVICE);
        if (old < sense) {
            while (__nv_atomic_load_n(status, __NV_ATOMIC_ACQUIRE, __NV_THREAD_SCOPE_DEVICE) < sense) {}
        } else {
            while (__nv_atomic_load_n(status, __NV_ATOMIC_ACQUIRE, __NV_THREAD_SCOPE_DEVICE) >= sense) {}
        }
    }
    __syncthreads();
}

#define ABI_ARGS const uint64_t* params, const SigabaRawView* inputs, \
                 const SigabaRawView* outputs, uint8_t* scratch_raw, \
                 const uint8_t* coins, uint32_t* status
#define ABI_PASS params, inputs, outputs, scratch_raw, coins, status

// ---------------------------------------------------------------------------
// 64-bit modular arithmetic for 54..56-bit NTT primes (2^51 <= q < 2^57).
// ---------------------------------------------------------------------------

__device__ __forceinline__ uint64_t add_mod64(uint64_t a, uint64_t b, uint64_t q) {
    uint64_t s = a + b;
    return s >= q ? s - q : s;
}

__device__ __forceinline__ uint64_t sub_mod64(uint64_t a, uint64_t b, uint64_t q) {
    return a >= b ? a - b : a + q - b;
}

// Shoup modular multiply: a * w mod q where w_shoup = floor((w * 2^64) / q).
__device__ __forceinline__ uint64_t mul_shoup64(
    uint64_t a, uint64_t w, uint64_t w_shoup, uint64_t q
) {
    uint64_t hi = __umul64hi(a, w_shoup);
    uint64_t res = a * w - hi * q;
    return res >= q ? res - q : res;
}

// General Barrett multiply: a * b mod q for 2^51 <= q < 2^57,
// where barrett = floor(2^114 / q).
__device__ __forceinline__ uint64_t mul_barrett64(
    uint64_t a, uint64_t b, uint64_t q, uint64_t barrett
) {
    unsigned __int128 prod = static_cast<unsigned __int128>(a) * b;
    uint64_t prod_hi = static_cast<uint64_t>(prod >> 50);
    uint64_t est = __umul64hi(prod_hi, barrett);
    uint64_t rem = static_cast<uint64_t>(prod) - est * q;
    if (rem >= q) rem -= q;
    if (rem >= q) rem -= q;
    return rem;
}

// Flat per-limb 64-bit NTT table for N = 8192.
// Layout (all uint64_t, 49,168 uint64_t = 393,344 bytes per limb):
//   [0]            q
//   [1]            barrett = floor(2^114 / q)
//   [2]            q_hat_inv (or aux constant)
//   [3]            q_hat_inv_shoup
//   [4]            neg_t_inv (mod q)
//   [5]            neg_t_inv_shoup
//   [6]            drop_inv (P^{-1} or q_drop^{-1} mod q)
//   [7]            drop_inv_shoup
//   [8]            t_mod_q
//   [9]            t_mod_q_shoup
//   [10..15]       reserved (pad to 16 uint64_t)
//   [16..4111]     fwd_twiddles[4096]
//   [4112..8207]   fwd_twiddles_shoup[4096]
//   [8208..12303]  inv_twiddles[4096]
//   [12304..16399] inv_twiddles_shoup[4096]
//   [16400..24591] fwd_powers[8192]
//   [24592..32783] fwd_powers_shoup[8192]
//   [32784..40975] inv_powers_scaled[8192]
//   [40976..49167] inv_powers_scaled_shoup[8192]
constexpr uint32_t kBgvN = 8192;
constexpr uint32_t kBgvHalf = 4096;
constexpr uint32_t kBgvTableStride = 49168;

struct BgvLimbTable {
    const uint64_t* base;
    __device__ __forceinline__ uint64_t q() const { return base[0]; }
    __device__ __forceinline__ uint64_t q_hat_inv() const { return base[2]; }
    __device__ __forceinline__ uint64_t q_hat_inv_shoup() const { return base[3]; }
    __device__ __forceinline__ uint64_t neg_t_inv() const { return base[4]; }
    __device__ __forceinline__ uint64_t neg_t_inv_shoup() const { return base[5]; }
    __device__ __forceinline__ uint64_t drop_inv() const { return base[6]; }
    __device__ __forceinline__ uint64_t drop_inv_shoup() const { return base[7]; }
    __device__ __forceinline__ uint64_t t_mod_q() const { return base[8]; }
    __device__ __forceinline__ uint64_t t_mod_q_shoup() const { return base[9]; }
    __device__ __forceinline__ const uint64_t* fwd_tw() const { return base + 16; }
    __device__ __forceinline__ const uint64_t* fwd_tw_s() const { return base + 16 + kBgvHalf; }
    __device__ __forceinline__ const uint64_t* inv_tw() const { return base + 16 + 2 * kBgvHalf; }
    __device__ __forceinline__ const uint64_t* inv_tw_s() const { return base + 16 + 3 * kBgvHalf; }
    __device__ __forceinline__ const uint64_t* fwd_pw() const { return base + 16 + 4 * kBgvHalf; }
    __device__ __forceinline__ const uint64_t* fwd_pw_s() const { return base + 16 + 4 * kBgvHalf + kBgvN; }
    __device__ __forceinline__ const uint64_t* inv_pw() const { return base + 16 + 4 * kBgvHalf + 2 * kBgvN; }
    __device__ __forceinline__ const uint64_t* inv_pw_s() const { return base + 16 + 4 * kBgvHalf + 3 * kBgvN; }
};

// Local 7 DIT stages (s = 1..7) on 16 contiguous 128-element chunks in smem[16*128].
// Block has 256 threads; 16 chunks * 64 pairs = 1024 pairs => 4 pairs/thread.
__device__ __forceinline__ void dit_local7_64(
    uint64_t* smem, const BgvLimbTable& tbl
) {
    const uint64_t q = tbl.q();
    const uint64_t* tw = tbl.inv_tw();
    const uint64_t* tws = tbl.inv_tw_s();
#pragma unroll
    for (uint32_t s = 1; s <= 7; ++s) {
        const uint32_t half = 1U << (s - 1);
        const uint32_t len_mask = (1U << s) - 1;
        const uint32_t shift = 13 - s;
        __syncthreads();
#pragma unroll
        for (uint32_t k = 0; k < 4; ++k) {
            const uint32_t pid = threadIdx.x + k * 256;
            const uint32_t chunk = pid >> 6;
            const uint32_t p = pid & 63;
            const uint32_t c0 = ((p >> (s - 1)) << s) | (p & (half - 1));
            const uint32_t c1 = c0 + half;
            const uint32_t j = c0 & len_mask;
            const uint32_t t = j << shift;
            uint64_t* row = smem + (chunk << 7);
            // Stage one always reads an aligned adjacent pair. Make the
            // vector load explicit to avoid NVVM's unstable SLP choice.
            uint64_t u, rhs;
            if (s == 1) {
                const auto pair = *reinterpret_cast<const ulonglong2*>(row + c0);
                u = pair.x;
                rhs = pair.y;
            } else {
                u = row[c0];
                rhs = row[c1];
            }
            const uint64_t v = mul_shoup64(rhs, tw[t], tws[t], q);
            row[c0] = add_mod64(u, v, q);
            row[c1] = sub_mod64(u, v, q);
        }
    }
    __syncthreads();
}

// Outer 6 DIT stages (s = 8..13) on 32 strided 64-element columns in smem[64*33].
// Block has 256 threads; 32 cols * 32 pairs = 1024 pairs => 4 pairs/thread.
__device__ __forceinline__ void dit_outer6_64(
    uint64_t* smem, uint32_t col_base, const BgvLimbTable& tbl
) {
    const uint64_t q = tbl.q();
    const uint64_t* tw = tbl.inv_tw();
    const uint64_t* tws = tbl.inv_tw_s();
#pragma unroll
    for (uint32_t s = 8; s <= 13; ++s) {
        const uint32_t r_shift = s - 8;
        const uint32_t r_half = 1U << r_shift;
        const uint32_t r_len_mask = (1U << (r_shift + 1)) - 1;
        const uint32_t shift = 13 - s;
        __syncthreads();
#pragma unroll
        for (uint32_t k = 0; k < 4; ++k) {
            const uint32_t pid = threadIdx.x + k * 256;
            const uint32_t col = pid & 31;
            const uint32_t p = pid >> 5;
            const uint32_t r0 = ((p >> r_shift) << (r_shift + 1)) | (p & (r_half - 1));
            const uint32_t r1 = r0 + r_half;
            const uint32_t c = col_base + col;
            const uint32_t j = ((r0 & r_len_mask) << 7) + c;
            const uint32_t t = j << shift;
            const uint64_t u = smem[r0 * 33 + col];
            const uint64_t v = mul_shoup64(smem[r1 * 33 + col], tw[t], tws[t], q);
            smem[r0 * 33 + col] = add_mod64(u, v, q);
            smem[r1 * 33 + col] = sub_mod64(u, v, q);
        }
    }
    __syncthreads();
}

// Outer 6 DIF stages (s = 13..8) on 32 strided 64-element columns in smem[64*33].
__device__ __forceinline__ void dif_outer6_64(
    uint64_t* smem, uint32_t col_base, const BgvLimbTable& tbl
) {
    const uint64_t q = tbl.q();
    const uint64_t* tw = tbl.fwd_tw();
    const uint64_t* tws = tbl.fwd_tw_s();
#pragma unroll
    for (uint32_t s = 13; s >= 8; --s) {
        const uint32_t r_shift = s - 8;
        const uint32_t r_half = 1U << r_shift;
        const uint32_t r_len_mask = (1U << (r_shift + 1)) - 1;
        const uint32_t shift = 13 - s;
        __syncthreads();
#pragma unroll
        for (uint32_t k = 0; k < 4; ++k) {
            const uint32_t pid = threadIdx.x + k * 256;
            const uint32_t col = pid & 31;
            const uint32_t p = pid >> 5;
            const uint32_t r0 = ((p >> r_shift) << (r_shift + 1)) | (p & (r_half - 1));
            const uint32_t r1 = r0 + r_half;
            const uint32_t c = col_base + col;
            const uint32_t j = ((r0 & r_len_mask) << 7) + c;
            const uint32_t t = j << shift;
            const uint64_t u = smem[r0 * 33 + col];
            const uint64_t v = smem[r1 * 33 + col];
            smem[r0 * 33 + col] = add_mod64(u, v, q);
            smem[r1 * 33 + col] = mul_shoup64(sub_mod64(u, v, q), tw[t], tws[t], q);
        }
    }
    __syncthreads();
}

// Local 7 DIF stages (s = 7..1) on 16 contiguous 128-element chunks in smem[16*128].
__device__ __forceinline__ void dif_local7_64(
    uint64_t* smem, const BgvLimbTable& tbl
) {
    const uint64_t q = tbl.q();
    const uint64_t* tw = tbl.fwd_tw();
    const uint64_t* tws = tbl.fwd_tw_s();
#pragma unroll
    for (uint32_t s = 7; s >= 1; --s) {
        const uint32_t half = 1U << (s - 1);
        const uint32_t len_mask = (1U << s) - 1;
        const uint32_t shift = 13 - s;
        __syncthreads();
#pragma unroll
        for (uint32_t k = 0; k < 4; ++k) {
            const uint32_t pid = threadIdx.x + k * 256;
            const uint32_t chunk = pid >> 6;
            const uint32_t p = pid & 63;
            const uint32_t c0 = ((p >> (s - 1)) << s) | (p & (half - 1));
            const uint32_t c1 = c0 + half;
            const uint32_t j = c0 & len_mask;
            const uint32_t t = j << shift;
            uint64_t* row = smem + (chunk << 7);
            const uint64_t u = row[c0];
            const uint64_t v = row[c1];
            row[c0] = add_mod64(u, v, q);
            row[c1] = mul_shoup64(sub_mod64(u, v, q), tw[t], tws[t], q);
        }
    }
    __syncthreads();
}

} // namespace

// RNS basis extension (one source limb per digit, N = 8192).
//    params:  [L_src, E_ext]
//    inputs:  [0]=quad (3*L*N u64, reads row 0), [1]=ntt_tables (E*kBgvTableStride u64)
//    outputs: [0]=digits (L*E*N u64)
//    scratch: L * 8192 * 8 bytes
//    launch:  grid=(4*L*E, 1, 1), block=(256, 1, 1), shared=16896, cooperative=true
// ===========================================================================
// For non-cooperative p1..p4 use the same grid, parameters and original
// inputs. Append the previous output as inputs[2] from p2 onward. Use fresh
// output[0] of scratch size for p1/p2 and result size for p3/p4. No scratch.
template <int Phase>
__device__ __forceinline__ void mod_up(ABI_ARGS) {
    extern __shared__ __align__(16) uint64_t smem[];
    const uint32_t L = static_cast<uint32_t>(params[0]);
    const uint32_t E = static_cast<uint32_t>(params[1]);
    const uint64_t* d0 = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const uint64_t* tables = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    uint64_t* digits = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    uint64_t* scratch = Phase == 0 ? reinterpret_cast<uint64_t*>(scratch_raw)
        : Phase <= 2 ? reinterpret_cast<uint64_t*>(outputs[0].ptr)
        : Phase == 3 ? reinterpret_cast<uint64_t*>(inputs[2].ptr) : nullptr;

    const uint64_t* previous = Phase >= 2
        ? reinterpret_cast<const uint64_t*>(inputs[2].ptr) : nullptr;
    const uint32_t b = blockIdx.x;

    // Phase 1A: iNTT local 7 stages on d0[j] * Q_hat_j^{-1} mod q_j.
    if ((Phase == 0 || Phase == 1) && (b < 4 * L)) {
        const uint32_t j = b >> 2;
        const uint32_t tile = b & 3;
        const BgvLimbTable tbl{tables + static_cast<size_t>(j) * kBgvTableStride};
        const uint64_t q = tbl.q();
        const uint64_t qhi = tbl.q_hat_inv();
        const uint64_t qhis = tbl.q_hat_inv_shoup();
        const uint64_t* src = d0 + static_cast<size_t>(j) * kBgvN + static_cast<size_t>(tile) * 2048;
        uint64_t* dst = scratch + static_cast<size_t>(j) * kBgvN + static_cast<size_t>(tile) * 2048;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t off = threadIdx.x + k * 256;
            smem[off] = mul_shoup64(src[off], qhi, qhis, q);
        }
        dit_local7_64(smem, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t off = threadIdx.x + k * 256;
            dst[off] = smem[off];
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);

    // Phase 1B: iNTT outer 6 stages + untwist + center into int64_t scratch[j].
    if ((Phase == 0 || Phase == 2) && (b < 4 * L)) {
        const uint32_t j = b >> 2;
        const uint32_t tile = b & 3;
        const uint32_t col_base = tile * 32;
        const BgvLimbTable tbl{tables + static_cast<size_t>(j) * kBgvTableStride};
        const uint64_t q = tbl.q();
        const uint64_t half_q = q >> 1;
        const uint64_t* inv_pw = tbl.inv_pw();
        const uint64_t* inv_pws = tbl.inv_pw_s();
        uint64_t* buf = scratch + static_cast<size_t>(j) * kBgvN;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            smem[r * 33 + col] = (Phase == 2 ? previous + (buf - scratch) : buf)[(r << 7) + col_base + col];
        }
        dit_outer6_64(smem, col_base, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            const uint32_t pos = (r << 7) + col_base + col;
            const uint64_t coeff = mul_shoup64(smem[r * 33 + col], inv_pw[pos], inv_pws[pos], q);
            const int64_t centered = (coeff > half_q)
                ? -static_cast<int64_t>(q - coeff)
                : static_cast<int64_t>(coeff);
            reinterpret_cast<int64_t*>(buf)[pos] = centered;
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);

    // Phase 2A: Lift centered digit -> limb, twist, and DIF outer 6 stages.
    const uint32_t pair = b >> 2;
    const uint32_t digit = pair / E;
    const uint32_t limb = pair % E;
    const uint32_t tile = b & 3;
    if (Phase == 3 && digit < L && limb == digit) {
        // Phase 4 computes diagonal entries directly. Define the entire view.
        for (uint32_t i = threadIdx.x; i < 2048; i += 256)
            digits[static_cast<size_t>(b) * 2048 + i] = 0;
    }
    if ((Phase == 0 || Phase == 3) && (digit < L && limb != digit)) {
        const uint32_t col_base = tile * 32;
        const BgvLimbTable tbl{tables + static_cast<size_t>(limb) * kBgvTableStride};
        const uint64_t q = tbl.q();
        const uint64_t* fwd_pw = tbl.fwd_pw();
        const uint64_t* fwd_pws = tbl.fwd_pw_s();
        const int64_t* src = reinterpret_cast<const int64_t*>(scratch + static_cast<size_t>(digit) * kBgvN);
        uint64_t* dst = digits + static_cast<size_t>(pair) * kBgvN;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            const uint32_t pos = (r << 7) + col_base + col;
            const int64_t s = src[pos];
            uint64_t mag = s < 0 ? static_cast<uint64_t>(-s) : static_cast<uint64_t>(s);
            if (mag >= q) mag %= q;
            const uint64_t v = (s < 0 && mag != 0) ? (q - mag) : mag;
            smem[r * 33 + col] = mul_shoup64(v, fwd_pw[pos], fwd_pws[pos], q);
        }
        dif_outer6_64(smem, col_base, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            dst[(r << 7) + col_base + col] = smem[r * 33 + col];
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);

    // Phase 2B: DIF local 7 stages (or direct copy for limb == digit).
    if ((Phase == 0 || Phase == 4) && (digit < L)) {
        const BgvLimbTable tbl{tables + static_cast<size_t>(limb) * kBgvTableStride};
        uint64_t* dst = digits + static_cast<size_t>(pair) * kBgvN + static_cast<size_t>(tile) * 2048;
        if (limb == digit) {
            const uint64_t q = tbl.q();
            const uint64_t qhi = tbl.q_hat_inv();
            const uint64_t qhis = tbl.q_hat_inv_shoup();
            const uint64_t* src = d0 + static_cast<size_t>(digit) * kBgvN + static_cast<size_t>(tile) * 2048;
#pragma unroll
            for (uint32_t k = 0; k < 8; ++k) {
                const uint32_t off = threadIdx.x + k * 256;
                dst[off] = mul_shoup64(src[off], qhi, qhis, q);
            }
        } else {
#pragma unroll
            for (uint32_t k = 0; k < 8; ++k) {
                const uint32_t off = threadIdx.x + k * 256;
                smem[off] = Phase == 4 ? previous[(dst - digits) + off] : dst[off];
            }
            dif_local7_64(smem, tbl);
#pragma unroll
            for (uint32_t k = 0; k < 8; ++k) {
                const uint32_t off = threadIdx.x + k * 256;
                dst[off] = smem[off];
            }
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);
    else if (b == 0 && threadIdx.x == 0) *status = 0;
}

extern "C" __global__ void lattice_rns_mod_up_64(ABI_ARGS) {
    mod_up<0>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_up_p1_64(ABI_ARGS) {
    mod_up<1>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_up_p2_64(ABI_ARGS) {
    mod_up<2>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_up_p3_64(ABI_ARGS) {
    mod_up<3>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_up_p4_64(ABI_ARGS) {
    mod_up<4>(ABI_PASS);
}

// Paired row dot product over RNS evaluation slots.
//    params:  [num_digits, E_ext, degree]
//    inputs:  [0]=digits (D*E*N u64), [1]=rk (2*D*E*N u64), [2]=ntt_tables (E*kBgvTableStride u64)
//    outputs: [0]=acc (2*E*N u64)
//    launch:  grid=(E*N/256, 1, 1), block=(256, 1, 1), shared=0, cooperative=false
// ===========================================================================
extern "C" __global__ void lattice_bgv_ks_mul_rns64(
    const uint64_t* params,
    const SigabaRawView* inputs,
    const SigabaRawView* outputs,
    uint8_t* /*scratch*/,
    const uint8_t* /*coins*/,
    uint32_t* status
) {
    const uint32_t D = static_cast<uint32_t>(params[0]);
    const uint32_t E = static_cast<uint32_t>(params[1]);
    const uint32_t N = static_cast<uint32_t>(params[2]);
    const uint64_t* digits = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const uint64_t* rk = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    const uint64_t* tables = reinterpret_cast<const uint64_t*>(inputs[2].ptr);
    uint64_t* acc = reinterpret_cast<uint64_t*>(outputs[0].ptr);

    const uint32_t gid = blockIdx.x * blockDim.x + threadIdx.x;
    if (gid < E * N) {
        const uint32_t limb = gid / N;
        const uint32_t idx = gid % N;
        const uint64_t* tbl = tables + static_cast<size_t>(limb) * kBgvTableStride;
        const uint64_t q = tbl[0];
        const uint64_t barrett = tbl[1];

        uint64_t sum0 = 0;
        uint64_t sum1 = 0;
        for (uint32_t d = 0; d < D; ++d) {
            const uint64_t dig = digits[(static_cast<size_t>(d) * E + limb) * N + idx];
            const uint64_t ka = rk[(static_cast<size_t>(d) * E + limb) * N + idx];
            const uint64_t kb = rk[((static_cast<size_t>(D) + d) * E + limb) * N + idx];
            sum0 = add_mod64(sum0, mul_barrett64(dig, ka, q, barrett), q);
            sum1 = add_mod64(sum1, mul_barrett64(dig, kb, q, barrett), q);
        }
        acc[static_cast<size_t>(limb) * N + idx] = sum0;
        acc[static_cast<size_t>(E + limb) * N + idx] = sum1;
    }
    if (gid == 0) *status = 0;
}

// RNS basis reduction with an optional addend, N = 8192.
//    params:  [L_out, add_flag]
//    inputs:  [0]=src (2*(L_out+1)*N u64),
//             [1]=ntt_tables ((L_out+1)*kBgvTableStride u64),
//             [2]=base_quad (if add_flag==1: 3*L_out*N u64, adds rows 1 & 2; else dummy)
//    outputs: [0]=out (2*L_out*N u64)
//    scratch: 2 * 8192 * 8 bytes
//    launch:  grid=(4*2*L_out, 1, 1), block=(256, 1, 1), shared=16896, cooperative=true
// ===========================================================================
// For non-cooperative p1..p4 use the same grid, parameters and original
// inputs. Append the previous output as inputs[3] from p2 onward. Use fresh
// output[0] of scratch size for p1/p2 and result size for p3/p4. No scratch.
template <int Phase>
__device__ __forceinline__ void mod_down(ABI_ARGS) {
    extern __shared__ __align__(16) uint64_t smem[];
    const uint32_t L_out = static_cast<uint32_t>(params[0]);
    const uint32_t add_flag = static_cast<uint32_t>(params[1]);
    const uint32_t L_in = L_out + 1;
    const uint64_t* src = reinterpret_cast<const uint64_t*>(inputs[0].ptr);
    const uint64_t* tables = reinterpret_cast<const uint64_t*>(inputs[1].ptr);
    const uint64_t* base_quad = reinterpret_cast<const uint64_t*>(inputs[2].ptr);
    uint64_t* out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    uint64_t* scratch = Phase == 0 ? reinterpret_cast<uint64_t*>(scratch_raw)
        : Phase <= 2 ? reinterpret_cast<uint64_t*>(outputs[0].ptr)
        : Phase == 3 ? reinterpret_cast<uint64_t*>(inputs[3].ptr) : nullptr;

    const uint64_t* previous = Phase >= 2
        ? reinterpret_cast<const uint64_t*>(inputs[3].ptr) : nullptr;
    const uint32_t b = blockIdx.x;

    // Phase 1A: iNTT local 7 stages on dropped limb (limb == L_out) for row 0 and row 1.
    if ((Phase == 0 || Phase == 1) && (b < 8)) {
        const uint32_t row = b >> 2;
        const uint32_t tile = b & 3;
        const BgvLimbTable tbl{tables + static_cast<size_t>(L_out) * kBgvTableStride};
        const uint64_t* row_src = src + (static_cast<size_t>(row) * L_in + L_out) * kBgvN
            + static_cast<size_t>(tile) * 2048;
        uint64_t* row_dst = scratch + static_cast<size_t>(row) * kBgvN
            + static_cast<size_t>(tile) * 2048;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t off = threadIdx.x + k * 256;
            smem[off] = row_src[off];
        }
        dit_local7_64(smem, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t off = threadIdx.x + k * 256;
            row_dst[off] = smem[off];
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);

    // Phase 1B: iNTT outer 6 stages + untwist + compute centered U = centered(-t^{-1} * w mod q_drop).
    if ((Phase == 0 || Phase == 2) && (b < 8)) {
        const uint32_t row = b >> 2;
        const uint32_t tile = b & 3;
        const uint32_t col_base = tile * 32;
        const BgvLimbTable tbl{tables + static_cast<size_t>(L_out) * kBgvTableStride};
        const uint64_t qd = tbl.q();
        const uint64_t half_qd = qd >> 1;
        const uint64_t neg_ti = tbl.neg_t_inv();
        const uint64_t neg_tis = tbl.neg_t_inv_shoup();
        const uint64_t* inv_pw = tbl.inv_pw();
        const uint64_t* inv_pws = tbl.inv_pw_s();
        uint64_t* buf = scratch + static_cast<size_t>(row) * kBgvN;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            smem[r * 33 + col] = (Phase == 2 ? previous + (buf - scratch) : buf)[(r << 7) + col_base + col];
        }
        dit_outer6_64(smem, col_base, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            const uint32_t pos = (r << 7) + col_base + col;
            const uint64_t w = mul_shoup64(smem[r * 33 + col], inv_pw[pos], inv_pws[pos], qd);
            const uint64_t u_mod = mul_shoup64(w, neg_ti, neg_tis, qd);
            const int64_t centered = (u_mod > half_qd)
                ? -static_cast<int64_t>(qd - u_mod)
                : static_cast<int64_t>(u_mod);
            reinterpret_cast<int64_t*>(buf)[pos] = centered;
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);

    // Phase 2A: Lift U into target limb l, twist, and DIF outer 6 stages.
    const uint32_t pair = b >> 2;
    const uint32_t row = pair / L_out;
    const uint32_t limb = pair % L_out;
    const uint32_t tile = b & 3;
    if ((Phase == 0 || Phase == 3) && (row < 2)) {
        const uint32_t col_base = tile * 32;
        const BgvLimbTable tbl{tables + static_cast<size_t>(limb) * kBgvTableStride};
        const uint64_t q = tbl.q();
        const uint64_t* fwd_pw = tbl.fwd_pw();
        const uint64_t* fwd_pws = tbl.fwd_pw_s();
        const int64_t* u_buf = reinterpret_cast<const int64_t*>(scratch + static_cast<size_t>(row) * kBgvN);
        uint64_t* dst = out + static_cast<size_t>(pair) * kBgvN;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            const uint32_t pos = (r << 7) + col_base + col;
            const int64_t s = u_buf[pos];
            uint64_t mag = s < 0 ? static_cast<uint64_t>(-s) : static_cast<uint64_t>(s);
            if (mag >= q) mag %= q;
            const uint64_t v = (s < 0 && mag != 0) ? (q - mag) : mag;
            smem[r * 33 + col] = mul_shoup64(v, fwd_pw[pos], fwd_pws[pos], q);
        }
        dif_outer6_64(smem, col_base, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t idx = threadIdx.x + k * 256;
            const uint32_t col = idx & 31;
            const uint32_t r = idx >> 5;
            dst[(r << 7) + col_base + col] = smem[r * 33 + col];
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);

    // Phase 2B: DIF local 7 stages -> (src[row, limb] + t * U_hat) * q_drop^{-1} (+ base_quad).
    if ((Phase == 0 || Phase == 4) && (row < 2)) {
        const BgvLimbTable tbl{tables + static_cast<size_t>(limb) * kBgvTableStride};
        const uint64_t q = tbl.q();
        const uint64_t t_q = tbl.t_mod_q();
        const uint64_t t_qs = tbl.t_mod_q_shoup();
        const uint64_t dinv = tbl.drop_inv();
        const uint64_t dinvs = tbl.drop_inv_shoup();
        uint64_t* dst = out + static_cast<size_t>(pair) * kBgvN + static_cast<size_t>(tile) * 2048;
        const uint64_t* src_row = src + (static_cast<size_t>(row) * L_in + limb) * kBgvN
            + static_cast<size_t>(tile) * 2048;
        const uint64_t* base_row = add_flag
            ? (base_quad + (static_cast<size_t>(row + 1) * L_out + limb) * kBgvN
                + static_cast<size_t>(tile) * 2048)
            : nullptr;
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t off = threadIdx.x + k * 256;
            smem[off] = Phase == 4 ? previous[(dst - out) + off] : dst[off];
        }
        dif_local7_64(smem, tbl);
#pragma unroll
        for (uint32_t k = 0; k < 8; ++k) {
            const uint32_t off = threadIdx.x + k * 256;
            const uint64_t tu = mul_shoup64(smem[off], t_q, t_qs, q);
            const uint64_t num = add_mod64(src_row[off], tu, q);
            uint64_t res = mul_shoup64(num, dinv, dinvs, q);
            if (add_flag) {
                res = add_mod64(res, base_row[off], q);
            }
            dst[off] = res;
        }
    }
    if constexpr (Phase == 0) grid_barrier(status);
    else if (b == 0 && threadIdx.x == 0) *status = 0;
}

extern "C" __global__ void lattice_rns_mod_down_64(ABI_ARGS) {
    mod_down<0>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_down_p1_64(ABI_ARGS) {
    mod_down<1>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_down_p2_64(ABI_ARGS) {
    mod_down<2>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_down_p3_64(ABI_ARGS) {
    mod_down<3>(ABI_PASS);
}

extern "C" __global__ void lattice_rns_mod_down_p4_64(ABI_ARGS) {
    mod_down<4>(ABI_PASS);
}

// params = [L, degree, polynomial_count]. Layout [poly][limb][coefficient].
// Inputs are lhs, optional rhs, and the usual per-limb BGV tables.
// Launch ceil(total/256) blocks of 256 threads, no scratch or shared memory.
enum class MatrixOp { Add, Sub, Neg };

template <MatrixOp Op>
__device__ __forceinline__ void matrix_op(ABI_ARGS) {
    const size_t i = size_t(blockIdx.x) * blockDim.x + threadIdx.x;
    if (i == 0) *status = 0;
    if (i >= params[0] * params[1] * params[2]) return;
    const auto tables = reinterpret_cast<const uint64_t*>(inputs[Op == MatrixOp::Neg ? 1 : 2].ptr);
    const uint64_t q = tables[(i / params[1] % params[0]) * kBgvTableStride];
    const uint64_t a = reinterpret_cast<const uint64_t*>(inputs[0].ptr)[i];
    auto out = reinterpret_cast<uint64_t*>(outputs[0].ptr);
    if constexpr (Op == MatrixOp::Neg) {
        out[i] = sub_mod64(0, a, q);
    } else {
        const uint64_t b = reinterpret_cast<const uint64_t*>(inputs[1].ptr)[i];
        out[i] = Op == MatrixOp::Add ? add_mod64(a, b, q) : sub_mod64(a, b, q);
    }
}

extern "C" __global__ void lattice_matrix_add_rns64(ABI_ARGS) {
    matrix_op<MatrixOp::Add>(ABI_PASS);
}

extern "C" __global__ void lattice_matrix_sub_rns64(ABI_ARGS) {
    matrix_op<MatrixOp::Sub>(ABI_PASS);
}

extern "C" __global__ void lattice_matrix_neg_rns64(ABI_ARGS) {
    matrix_op<MatrixOp::Neg>(ABI_PASS);
}
