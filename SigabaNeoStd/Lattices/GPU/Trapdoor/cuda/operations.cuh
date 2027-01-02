#pragma once
#include "mp12.cuh"
#include "fixed.cuh"
#include "transforms.cuh"

namespace sigaba::mp12 {

// These two primes represent signed integer products in the private workspace.
constexpr unsigned threads = 256;
constexpr unsigned blocks(size_t n) { return unsigned((n + threads-1) / threads); }

// Split only when the entire range cannot fit in grid.x. The largest
// range is bounded by the number of words in one allocation.
inline dim3 linear_grid(size_t n, unsigned width = threads) {
    const size_t blocks = (n+width-1)/width;
    const size_t x = std::min<size_t>(blocks, INT32_MAX);
    const size_t rows = (blocks+x-1)/x;
    const size_t y = std::min<size_t>(rows, 65535);
    return dim3(x, y, (rows+y-1)/y);
}

__device__ inline size_t linear_lane() {
    return linear_index(blockIdx.x, blockIdx.y, blockIdx.z, gridDim.x, gridDim.y, blockDim.x, threadIdx.x);
}

// Including p >= 2^63 and negative coefficients with magnitude >= p.
__device__ inline uint64_t signed_residue(int64_t x, uint64_t p) {
    uint64_t a = x < 0 ? -uint64_t(x) : uint64_t(x);
    uint64_t r = a % p;
    return x < 0 && r ? p-r : r;
}

__device__ inline int32_t centered(uint32_t a) {
    return int32_t(a - (a > q/2 ? q : 0));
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

__device__ inline uint64_t power(uint64_t a, uint64_t k, const Modulus &mod) {
    uint64_t t = 1;
    for (; k; k >>= 1) {
        if (k & 1) t = mod.mu.reduce(u128(t)*a,mod.p);
        a = mod.mu.reduce(u128(a)*a,mod.p);
    }
    return t;
}

__global__ void roots_kernel(Shape cfg, Key *key, Modulus mod, unsigned index) {
    unsigned i = blockIdx.x*blockDim.x + threadIdx.x;
    if (i >= cfg.N) return;
    auto r = cfg.roots(key, index, blockIdx.y);
    uint64_t w = power(mod.psi, blockIdx.y ? 2*cfg.N-i : i, mod);
    r[i] = w;
    r[cfg.N+i] = mod.shoup(w);
    if (!i) {
        r[2*cfg.N] = mod.inv;
        r[2*cfg.N+1] = mod.shoup(mod.inv);
    }
}

template<class T>
inline RawMatrixLimb view(const T *a, unsigned n, size_t rows, size_t columns,
                          bool transpose, unsigned limb, uint64_t p, size_t step = 1) {
    size_t stride = sizeof(T)*n*step;
    return {uint64_t(a), transpose ? stride : columns*stride,
            transpose ? rows*stride : stride, sizeof(T), sizeof(T), limb, p};
}

struct Pair {
    const uint32_t *lo, *hi = nullptr;
    const uint32_t *operator[](unsigned i) const { return i ? hi : lo; }
};

// One CTA owns each polynomial. Use the blocked transform for 32-bit
// single tiles and a strided global-memory pass for other lengths and words.
__global__ void transform_kernel(RawNttBatch batch, unsigned n, size_t offset, bool inverse) {
    unsigned l = blockIdx.z;
    size_t row = blockIdx.y+offset;
    auto dst = batch.destination[l];
    auto tw = batch.twiddles[l];
    auto sh = batch.shoup[l];
    uint64_t p = dst.modulus;
    for (unsigned i = threadIdx.x; i < n; i += blockDim.x) {
        uint64_t x = raw_matrix_load(batch.source[l], row, i, 1);
        raw_matrix_store(dst, row, i, 1, inverse ? x : mul_mod_shoup_u64(x,tw[i],sh[i],p));
    }
    for (unsigned step = 1; step < n; step *= 2) {
        __syncthreads();
        unsigned half = inverse ? step : n/(2*step);
        for (unsigned k = threadIdx.x; k < n/2; k += blockDim.x) {
            unsigned i = 2*k-(k%half), j = (k%half)*(n/half);
            uint64_t a = raw_matrix_load(dst,row,i,1), b = raw_matrix_load(dst,row,i+half,1);
            if (inverse) b = mul_mod_shoup_u64(b,tw[j],sh[j],p);
            uint64_t d = sub_mod_u64(a,b,p);
            raw_matrix_store(dst,row,i,1,add_mod_u64(a,b,p));
            raw_matrix_store(dst,row,i+half,1,inverse ? d : mul_mod_shoup_u64(d,tw[j],sh[j],p));
        }
    }
    if (inverse) {
        __syncthreads();
        for (unsigned i = threadIdx.x; i < n; i += blockDim.x) {
            uint64_t x = raw_matrix_load(dst,row,i,1);
            x = mul_mod_shoup_u64(x,*batch.n_inv[l],*batch.n_inv_shoup[l],p);
            raw_matrix_store(dst,row,i,1,mul_mod_shoup_u64(x,tw[i],sh[i],p));
        }
    }
}

template<bool Forward>
inline void launch_ntt(const Shape &cfg, const Key *key, RawNttBatch &b, size_t polys,
                       unsigned count, cudaStream_t stream) {
    unsigned n = cfg.N;
    for (unsigned i = 0; i < count; ++i) {
        auto r = cfg.roots(key, b.destination[i].crt_limb_index, !Forward);
        b.twiddles[i] = r;
        b.shoup[i] = r+n;
        b.n_inv[i] = r+2*n;
        b.n_inv_shoup[i] = r+2*n+1;
    }
    for (size_t start = 0; start < polys; start += 65535) {
        dim3 grid(1,std::min<size_t>(65535,polys-start),count);
        if (b.destination[0].word_bytes == 4 && n >= 128 && n <= 4096)
            raw_ntt_blocked_kernel<Forward,4,uint32_t,RawNttMatrixSource>
                <<<grid,n/4,2*n*sizeof(uint32_t),stream>>>(b,1,n,n,start,RawNttMatrixSource{0});
        else
            transform_kernel<<<grid,threads,0,stream>>>(b,n,start,!Forward);
    }
}

template<bool Forward>
inline void ntt(const Shape &cfg, const Key *key, size_t polys, Pair src, Pair dst,
                cudaStream_t stream, unsigned first = 0) {
    RawNttBatch b{};
    unsigned count = src.hi ? 2 : 1;
    for (unsigned i = 0; i < count; ++i) {
        unsigned l = first+i;
        b.source[i] = view(src[i],cfg.N,polys,1,false,l,l ? aux : q);
        b.destination[i] = view(dst[i],cfg.N,polys,1,false,l,l ? aux : q);
    }
    launch_ntt<Forward>(cfg,key,b,polys,count,stream);
}

template<bool Forward>
inline void public_ntt(const Shape &cfg, const Key *key, const Tower &t, uint64_t *a,
                       size_t polys, unsigned step, cudaStream_t stream) {
    RawNttBatch b{};
    b.source[0] = b.destination[0] = view(a,cfg.N,polys,1,false,2+t.index,t.mod.p,step);
    launch_ntt<Forward>(cfg,key,b,polys,1,stream);
}

inline void public_dot(const Shape &cfg, const Tower &t, const uint64_t *row, const uint64_t *matrix,
                       uint64_t *out, unsigned rows, unsigned inner, unsigned step, cudaStream_t stream) {
    RawLimbSet l{}, r{}, d{};
    l.limb[0] = view(matrix,cfg.N,rows,inner,false,t.index,t.mod.p);
    r.limb[0] = view(row,cfg.N,inner,1,false,t.index,t.mod.p,cfg.P);
    d.limb[0] = view(out,cfg.N,rows,1,false,t.index,t.mod.p,step);
    raw_matrix_mul_kernel<<<dim3((cfg.N+kMulCoefficients-1)/kMulCoefficients,rows),
        dim3(kMulCoefficients,kMulSlices),0,stream>>>
        (l,r,d,RawLimbSet{},inner,1,1,rows,cfg.N,0,false,false,RawReciprocals{{t.mod.mu}});
}

enum class Op { direct, transpose, conjugate };

inline void multiply(const Parameters &cfg, Pair left, Pair right, Pair dst, size_t rows, size_t inner,
                     unsigned columns, cudaStream_t stream, Op lhs = Op::direct,
                     bool tr_right = false, Pair add = {}) {
    unsigned N = cfg.N;
    RawLimbSet l{}, r{}, d{}, a{};
    unsigned count = left.hi ? 2 : 1;
    for (unsigned i = 0; i < count; ++i) {
        l.limb[i] = view(left[i], N, rows, inner, lhs == Op::transpose, i, i ? aux : q);
        if (lhs == Op::conjugate) {
            // Conjugation sends odd root j to N-1-j, even in bit-reversed
            // order. raw_matrix_cell uses uint64_t address arithmetic, so
            // the negative stride walks back from the last coefficient.
            l.limb[i].address += (N-1)*sizeof(uint32_t);
            l.limb[i].coefficient_stride_bytes = uint64_t(0) - sizeof(uint32_t);
        }
        r.limb[i] = view(right[i], N, inner, columns, tr_right, i, i ? aux : q);
        d.limb[i] = view(dst[i], N, rows, columns, false, i, i ? aux : q);
        if (add.lo) a.limb[i] = view(add[i], N, rows, columns, false, i, i ? aux : q);
    }
    for (size_t start = 0; start < rows*columns; start += 65535)
        raw_matrix_mul_kernel<<<dim3((N+kMulCoefficients-1)/kMulCoefficients, std::min<size_t>(65535,rows*columns-start), count),
        dim3(kMulCoefficients, kMulSlices), 0, stream>>>
        (l, r, d, a, inner, columns, columns, rows, N, start, add.lo != nullptr, false,
         RawReciprocals{{cfg.scratch[0].mu,cfg.scratch[1].mu}});
}

__device__ inline uint64_t uniform(const uint64_t *coins, unsigned trials, uint64_t p, uint32_t *status, uint64_t fallback = 0) {
    uint64_t end = UINT64_MAX/p*p;
    for (unsigned i = 0; i < trials; ++i)
        if (coins[i] < end) return coins[i]%p;
    atomicMax(status, unsigned(exhausted));
    // Zero after recentering, so an exhausted secret tape cannot by
    // itself turn into a failing Gram bound at large secret radii.
    return fallback;
}

// Each tower gets an independent public row. The same signed T is reduced
// into every tower, then cached in the two scratch fields for integer products.
__global__ void uniform_kernel(Shape cfg, Tower t, Key *key, const uint64_t *coins, uint64_t *temp) {
    size_t i = linear_lane();
    const size_t M = cfg.sampling.columns;
    const unsigned n = cfg.N, eta = cfg.sampling.radius;
    const unsigned ta = cfg.sampling.public_trials, tt = cfg.sampling.secret_trials;
    if (i < M*n) {
        size_t at = (size_t(i/n)*cfg.P+t.index)*n+i%n;
        cfg.a(key)[at] = uniform(coins+ta*at,ta,t.mod.p,cfg.key_status(key));
    }
    if (i >= M*cfg.cells()) return;
    int32_t x;
    if (!t.index) {
        auto src = coins+size_t(ta)*M*cfg.P*n+size_t(tt)*i;
        // For a singleton interval every word is accepted, including UINT64_MAX.
        x = eta ? int32_t(uniform(src,tt,2*eta+1,cfg.key_status(key),eta))-int32_t(eta) : 0;
        cfg.t(key,0)[i] = residue(x,q);
        cfg.t(key,1)[i] = residue(x,aux);
    } else x = centered(cfg.t(key,0)[i]);
    temp[i] = signed_residue(x,t.mod.p);
}

__global__ void subtract_kernel(Shape cfg, Tower t, uint64_t *a) {
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i >= cfg.cells()) return;
    unsigned j = i/cfg.N;
    uint64_t g = j/cfg.digits == t.index ? power(cfg.base%t.mod.p,j%cfg.digits,t.mod) : 0;
    auto &x = a[size_t(j)*cfg.P*cfg.N+i%cfg.N];
    x = sub_mod_u64(g,x,t.mod.p);
}

__global__ void public_lift_kernel(Shape cfg, const Proposal *draw, uint64_t *dst, uint64_t p) {
    size_t i = linear_lane();
    if (i >= cfg.coords()) return;
    dst[i] = signed_residue(cfg.p(draw)[i],p);
}

__global__ void identity_kernel(Shape cfg, uint32_t *gram) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned N = cfg.N;
    if (i >= N) return;
    size_t poly = size_t(blockIdx.z)*cfg.W*cfg.W + blockIdx.y*(cfg.W+1);
    uint32_t &a = gram[poly*N+i];
    a = a == (blockIdx.z ? aux : q)-1 ? 0 : a+1;
}

__device__ inline i128 warp_sum(i128 v, unsigned step = 16) {
    for (; step; step >>= 1) {
        uint64_t lo = __shfl_down_sync(0xffffffff, (unsigned long long)v, step);
        uint64_t hi = __shfl_down_sync(0xffffffff, (unsigned long long)(v >> 64), step);
        // Use the PTX word sum even on noncanonical key bytes.
        v = i128(u128(v) + ((u128(hi) << 64) | lo));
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
__global__ void norm_kernel(Shape cfg, Key *key) {
    unsigned lane = threadIdx.x;
    i128 total = 0;
    for (size_t j = lane; j < cfg.cells(); j += blockDim.x) {
        size_t at = blockIdx.x*cfg.cells()+j;
        uint32_t &a = cfg.gram(key,1)[at];
        int64_t x = cfg.wide_gram() ? recover(cfg.gram(key,0)[at],a) : centered(a);
        total += x < 0 ? -x : x;
        if (!cfg.wide_gram()) a = residue(x,aux);
    }
    total = sum_block(total);
    if (!lane) {
        uint64_t bound = total <= UINT64_MAX ? uint64_t(total) : UINT64_MAX;
        atomicMax(reinterpret_cast<unsigned long long *>(cfg.row_bound(key)), bound);
        if (bound >= (1ULL << (cfg.gap-1)) || bound > uint64_t(q)*aux/2/(1<<24))
            atomicMax(cfg.key_status(key), unsigned(invalid_bound));
    }
}

__global__ void lift_kernel(Shape cfg, const Proposal *draw, Work *work) {
    size_t i = linear_lane();
    unsigned N = cfg.N;
    if (i >= cfg.coords()) return;
    int64_t x = cfg.p(draw)[i];
    if (cfg.components == 1) {
        cfg.left(work, 0)[i] = residue(int32_t(x), q);
        cfg.left(work, 1)[i] = residue(int32_t(x), aux);
    } else {
        size_t k = (i/N)*(2*N) + i%N;
        uint64_t low = uint64_t(x) & ((1ULL << cfg.scale) - 1);
        cfg.left(work, 0)[k] = low%q;
        cfg.left(work, 1)[k] = low%aux;
        cfg.left(work, 0)[k+N] = residue(int32_t(x >> cfg.scale), q);
        cfg.left(work, 1)[k+N] = residue(int32_t(x >> cfg.scale), aux);
    }
}

__global__ void finish_kernel(Shape cfg, const Proposal *draw, const Work *work, Output *out) {
    size_t i = linear_lane();
    unsigned N = cfg.N;
    if (i >= cfg.coords()) return;
    if (*cfg.out_status(out) != ok) {
        cfg.x(out)[i] = 0;
        return;
    }
    if (i >= size_t(cfg.sampling.columns)*N) return;
    int64_t y = cfg.corrections == 1 ? int64_t(centered(cfg.left(work, 0)[i])) :
        recover(cfg.left(work, 0)[i], cfg.left(work, 1)[i]);
    cfg.x(out)[i] = cfg.p(draw)[i] + y;
}

} // namespace sigaba::mp12
