#pragma once
#include "mp12.cuh"
#include "fixed.cuh"
#include "mxx.cuh"

namespace sigaba::mp12 {

// The second prime is scratch for exact integer products only. No public or
// secret coefficient is sampled modulo both primes independently.
constexpr unsigned threads = 256;
constexpr unsigned blocks(size_t n) { return unsigned((n + threads-1) / threads); }

__device__ inline int32_t centered(uint32_t a) {
    return int32_t(a) - (a > q/2 ? int32_t(q) : 0);
}

__device__ inline uint32_t residue(int32_t x, uint32_t p) {
    return x < 0 ? uint32_t(x) + p : uint32_t(x);
}

__device__ inline int64_t recover(uint32_t a, uint32_t b) {
    // q^{-1} = -9 (mod aux). For the two uses below, the unreduced
    // absolute value is less than q*aux/2, including all radix planes.
    constexpr int64_t modulus = int64_t(q)*aux;
    int64_t lift = int64_t(a) + int64_t(q)*int64_t((uint64_t(a+aux-b)*9) % aux);
    return lift > modulus/2 ? lift-modulus : lift;
}

template<uint32_t P>
__device__ inline uint32_t power(uint32_t a, uint32_t k) {
    uint64_t t = 1, s = a;
    for (; k; k >>= 1) {
        if (k & 1) t = (t*s) % P;
        s = (s*s) % P;
    }
    return uint32_t(t);
}

__global__ void roots_kernel(Key *key) {
    unsigned i = blockIdx.x*blockDim.x + threadIdx.x;
    unsigned limb = blockIdx.y, inverse = blockIdx.z;
    unsigned exponent = inverse ? 2*N-i : i;
    uint64_t w = limb ? power<aux>(1154101769, exponent) : power<q>(1340477990, exponent);
    uint32_t p = limb ? aux : q;
    auto &root = key->roots[limb][inverse];
    root.powers[i] = w;
    root.shoup[i] = uint64_t((static_cast<unsigned __int128>(w) << 64)/p);
    if (!i) {
        uint64_t inv = limb ? 1810169857 : 2011299841;
        root.inv = inv;
        root.inv_shoup = uint64_t((static_cast<unsigned __int128>(inv) << 64)/p);
    }
}

inline MxxRawMatrixLimb view(const uint32_t *a, size_t rows, size_t columns,
                             bool transpose, unsigned limb) {
    constexpr size_t stride = sizeof(uint32_t)*N;
    return {uint64_t(a), transpose ? stride : columns*stride,
            transpose ? rows*stride : stride, sizeof(uint32_t), sizeof(uint32_t), limb,
            limb ? aux : q};
}

struct Pair {
    const uint32_t *lo, *hi = nullptr;
    const uint32_t *operator[](unsigned i) const { return i ? hi : lo; }
};

// Original mxx default radix 4, one 256-thread block per polynomial and
// limb. The single-tile kernel applies the twist, scale and untwist itself.
template<bool Forward>
inline void ntt(const Key *key, unsigned polys, Pair src, Pair dst, cudaStream_t stream) {
    RawNttBatch b{};
    unsigned count = src.hi ? 2 : 1;
    for (unsigned i = 0; i < count; ++i) {
        b.source[i] = view(src[i], polys, 1, false, i);
        b.destination[i] = view(dst[i], polys, 1, false, i);
        auto &r = key->roots[i][!Forward];
        b.twiddles[i] = r.powers;
        b.shoup[i] = r.shoup;
        b.n_inv[i] = &r.inv;
        b.n_inv_shoup[i] = &r.inv_shoup;
    }
    raw_ntt_blocked_kernel<Forward, 4, uint32_t, RawNttMatrixSource>
        <<<dim3(1, polys, count), N/4, 2*N*sizeof(uint32_t), stream>>>
        (b, 1, N, N, 0, RawNttMatrixSource{0});
}

enum class Op { direct, transpose, conjugate };

inline void multiply(Pair left, Pair right, Pair dst, unsigned rows, unsigned inner,
                     unsigned columns, cudaStream_t stream, Op lhs = Op::direct,
                     bool tr_right = false, Pair add = {}) {
    RawLimbSet l{}, r{}, d{}, a{};
    unsigned count = left.hi ? 2 : 1;
    for (unsigned i = 0; i < count; ++i) {
        l.limb[i] = view(left[i], rows, inner, lhs == Op::transpose, i);
        if (lhs == Op::conjugate) {
            // Conjugation sends odd root j to N-1-j, even in bit-reversed
            // order. raw_matrix_cell uses uint64_t address arithmetic, so
            // the negative stride walks back from the last coefficient.
            l.limb[i].address += (N-1)*sizeof(uint32_t);
            l.limb[i].coefficient_stride_bytes = uint64_t(0) - sizeof(uint32_t);
        }
        r.limb[i] = view(right[i], inner, columns, tr_right, i);
        d.limb[i] = view(dst[i], rows, columns, false, i);
        if (add.lo) a.limb[i] = view(add[i], rows, columns, false, i);
    }
    raw_matrix_mul_kernel<<<dim3(N/kMulCoefficients, rows*columns, count),
        dim3(kMulCoefficients, kMulSlices), 0, stream>>>
        (l, r, d, a, inner, columns, columns, rows, N, 0, add.lo != nullptr, false);
}

template<uint32_t P, int Trials>
__device__ inline uint32_t uniform(const uint64_t *coins, uint32_t *status) {
    static_assert(P > 1 && (P & 1));
    constexpr uint64_t end = UINT64_MAX/P*P;
    for (int i = 0; i < Trials; ++i)
        if (coins[i] < end) return coins[i] % P;
    atomicMax(status, unsigned(exhausted));
    return 0;
}

// Same four samples per thread and 64-thread blocks as raw_matrix_sample_kernel.
// Replace seeded streams with disjoint bounded trials, including the failure bit.
__global__ void uniform_kernel(Key *key, const uint64_t *coins) {
    unsigned first = (blockIdx.x * blockDim.x + threadIdx.x) * 4;
    for (unsigned i = first; i < first + 4; ++i) {
        if (i < M*N) {
            key->a[i] = uniform<q, ta>(coins + ta*i, &key->status);
        } else {
            unsigned j = i - M*N;
            int32_t t = int32_t(uniform<2*eta+1, tt>(coins + ta*M*N + tt*j, &key->status)) -
                        int32_t(eta);
            key->t[0][j] = residue(t, q);
            key->t[1][j] = residue(t, aux);
        }
    }
}

__global__ void subtract_kernel(uint32_t *a) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t g = power<q>(base % q, i / N);
    a[i] = (g < a[i] ? g + q : g) - a[i];
}

__global__ void identity_kernel(uint32_t *gram) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    uint32_t &a = gram[blockIdx.y*(W+1)*N+i];
    a = a == q-1 ? 0 : a+1;
}

__device__ inline i128 warp_sum(i128 v, unsigned step = 16) {
    for (; step; step >>= 1) {
        uint64_t lo = __shfl_down_sync(0xffffffff, (unsigned long long)v, step);
        uint64_t hi = __shfl_down_sync(0xffffffff, (unsigned long long)(v >> 64), step);
        v += i128((u128(hi) << 64) | lo);
    }
    return v;
}

// One shared value per warp. A repeated reduction in the same block
// must wait for warp zero to finish reading the preceding totals.
__device__ inline i128 sum_block(i128 v, bool reuse = false) {
    __shared__ i128 totals[threads/32];
    unsigned lane = threadIdx.x;
    v = warp_sum(v);
    if (reuse) __syncthreads();
    if (lane % 32 == 0) totals[lane/32] = v;
    __syncthreads();
    if (lane >= 32) return 0;
    return warp_sum(lane < threads/32 ? totals[lane] : 0, threads/64);
}

// A row of the coefficient expansion contains one signed permutation of
// each polynomial. Its absolute sum is invariant under the row rotations.
__global__ void norm_kernel(Key *key) {
    unsigned lane = threadIdx.x;
    uint64_t total = 0;
    for (unsigned j = lane; j < W*N; j += blockDim.x) {
        uint32_t &a = key->gram[1][blockIdx.x*W*N+j];
        int32_t x = centered(a);
        total += x < 0 ? -x : x;
        a = residue(x, aux);
    }
    total = uint64_t(sum_block(total));
    if (!lane) {
        atomicMax(reinterpret_cast<unsigned long long *>(&key->row_bound), total);
        if (total > 1ULL + uint64_t(eta)*eta*N*N*M*W)
            atomicMax(&key->status, unsigned(invalid_bound));
    }
}

__global__ void lift_kernel(const Proposal *draw, Work *work) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    int64_t x = draw->p[i];
    if constexpr (components == 1) {
        work->a[0][i] = residue(int32_t(x), q);
        work->a[1][i] = residue(int32_t(x), aux);
    } else {
        unsigned k = (i/N)*(2*N) + i%N;
        uint32_t low = uint32_t(uint64_t(x) & ((1ULL << scale) - 1));
        work->a[0][k] = work->a[1][k] = low;
        work->a[0][k+N] = residue(int32_t(x >> scale), q);
        work->a[1][k+N] = residue(int32_t(x >> scale), aux);
    }
}

__global__ void finish_kernel(const Proposal *draw, const Work *work, Output *out) {
    unsigned i = blockIdx.x*blockDim.x + threadIdx.x;
    if (out->status != ok) {
        out->x[i] = 0;
        return;
    }
    if (i >= M*N) return;
    int64_t y = corrections == 1 ? int64_t(centered(work->a[0][i])) :
        recover(work->a[0][i], work->a[1][i]);
    out->x[i] = draw->p[i] + y;
}

} // namespace sigaba::mp12
