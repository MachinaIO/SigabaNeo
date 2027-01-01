#pragma once
#include "gaussian.cuh"
#include "operations.cuh"

namespace sigaba::mp12 {

// X=[T;I], K=X*X. From a spherical D_S proposal p, accept with probability
// exp(-pi delta), where delta = 2^-80 v* (I-2^-36 K)^(-1) v,
// v = 2^(-scale) X* p. The first term and ||K||_infinity enclose the series.
// Only an ambiguous comparison needs a further matrix-vector product.
constexpr unsigned tiles = W*N / threads;
static_assert(tiles <= threads && planes * 24 == 264);
constexpr uint32_t mask24 = (1u << 24)-1;

__device__ inline void partial(Work *work, unsigned k, i128 x, bool reuse = false) {
    i128 v = sum_block(x, reuse);
    if (!threadIdx.x) {
        work->partial[k][blockIdx.x][0] = uint64_t(v);
        work->partial[k][blockIdx.x][1] = uint64_t(v >> 64);
    }
}

__global__ void norm_v_kernel(Proposal *draw, Work *work) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    unsigned idx = (i/N)*components*N + i%N;
    i128 a = recover(work->b[0][idx], work->b[1][idx]);
    i128 b = components == 1 ? 0 : recover(work->b[0][idx+N], work->b[1][idx+N]);
    draw->v[i] = a + b*(1LL << scale);
    partial(work, 0, a*a);
    if constexpr (components == 2) {
        partial(work, 1, 2*a*b, true);
        partial(work, 2, b*b, true);
    }
}

__device__ inline unsigned address(unsigned i, unsigned j) {
    return ((i/N)*planes+j)*N + i%N;
}

__device__ inline void store_digit(Work *work, unsigned i, unsigned j, uint32_t digit) {
    int32_t d = int32_t(digit & mask24);
    if (j == planes-1 && (d & (1<<23))) d -= 1<<24;
    unsigned at = address(i, j);
    work->a[0][at] = residue(d, q);
    work->a[1][at] = residue(d, aux);
}

__global__ void init_digits_kernel(const Proposal *draw, Work *work) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    i128 v = draw->v[i];
    for (int j = 0; j < int(planes); ++j) {
        int shift = j*24 - (208-int(scale));
        uint32_t a = shift <= -24 ? 0 : shift < 0 ? uint32_t(v) << -shift : uint32_t(v >> shift);
        store_digit(work, i, j, a);
    }
}

// Evaluate floor(K w / 2^36) in signed Q56.208. Each radix plane is recovered
// exactly since (2^24-1) ||K||_infinity < q*aux/2. The first 36 bits are
// discarded once after carrying, including for negative coordinates.
__global__ void advance_kernel(Work *work) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    int64_t carry = 0;
    uint32_t prev = 0;
    for (unsigned j = 0; j < planes+2; ++j) {
        int64_t c = carry;
        if (j < planes) {
            unsigned idx = address(i, j);
            c += recover(work->b[0][idx], work->b[1][idx]);
        }
        uint32_t digit = uint32_t(c) & mask24;
        carry = c >> 24;
        if (j >= 2) store_digit(work, i, j-2, (prev >> 12) | (digit << 12));
        prev = digit;
    }
}

__global__ void dot_kernel(const Proposal *draw, Work *work) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x, j = blockIdx.y;
    int32_t digit = centered(work->a[0][address(i, j)]);
    partial(work, j, draw->v[i]*digit);
}

using Sum = Wide<11>;

// Add signed v times 2^shift, including the sign extension of cross terms.
__device__ inline void add_term(Sum &sum, i128 v, int shift) {
    u128 abs_v = v < 0 ? -v : v;
    uint64_t carry = 0;
    for (int i = 0; i < 11; ++i) {
        int k = 32*i-shift;
        uint32_t word = k >= 128 || k <= -32 ? 0 :
                        k < 0 ? uint32_t(abs_v) << -k : uint32_t(abs_v >> k);
        uint64_t t = uint64_t(sum.x[i]) + carry + (v < 0 ? ~word : word);
        if (v < 0 && i == 0) ++t;
        sum.x[i] = uint32_t(t);
        carry = t >> 32;
    }
}

__device__ inline Fixed contract(Fixed r, uint64_t factor) {
    // ceil(r * factor / 2^36). The upward rounding preserves the tail bound.
    auto b = from128(factor);
    Fixed f{}, z{};
    f.x[0] = b.x[0];
    f.x[1] = b.x[1];
    auto t = product(r, f);
    for (int i = 0; i < 8; ++i) z.x[i] = (t.x[i+1] >> 4) | (t.x[i+2] << 28);
    z.add(t.x[0] != 0 || (t.x[1] & 15) != 0);
    return z;
}

template <bool First>
__device__ inline void decide(Proposal *draw, Work *work, const Key *key,
                              const uint64_t *coins, Sum total, unsigned round) {
    const bool first = round == 0;
    Fixed lo{}, tail{};
    // 224 fractional bits after dividing the dot product by 2^(208+scale+80).
    for (int i = 0; i < 8; ++i) {
        uint64_t pair = (uint64_t(total.x[i+3]) << 32) | total.x[i+2];
        // Keep the same shift and truncation even when the first shift is zero.
        if constexpr (First) {
            uint64_t shifted;
            asm("shr.u64 %0, %2, %3;\n\tcvt.u32.u64 %1, %0;"
                : "=l"(shifted), "=r"(lo.x[i]) : "l"(pair), "n"(scale));
        } else {
            lo.x[i] = uint32_t(pair >> scale);
        }
        if (!first) tail.x[i] = work->bound[i];
    }
    if (first && lo.x[7] >= 64) {
        draw->status = retry;
        return;
    }
    tail = first ? contract(lo, 2*key->row_bound) : contract(tail, key->row_bound);
    // Floor error per coordinate is <2^-208. Contraction by at most 1/2
    // bounds the accumulated dot-product error through step 224 by 2^-216.
    Fixed hi = lo;
    uint64_t carry = 256;
    for (int i = 0; i < 8; ++i) {
        uint64_t x = uint64_t(hi.x[i]) + tail.x[i] + carry;
        hi.x[i] = uint32_t(x);
        carry = x >> 32;
    }
    Fixed slack{{256}};
    if (lo.cmp(slack) < 0) lo = {};
    else lo.sub(slack);
    Coin c = coin(coins[0], coins[1], coins[2]);
    double l = __ull2double_rd((uint64_t(lo.x[7]) << 32) + lo.x[6]) * 0x1p-32;
    double h = __ull2double_ru((uint64_t(hi.x[7]) << 32) + hi.x[6] + 1) * 0x1p-32;
    Test test = compare({0, 0, uint32_t(coins[0] >> 38)}, l, h);
    if (test == tie && !first) {
        if (c.cmp(cutoff(hi, 0)) < 0) test = yes;
        else if (round == max_refinements || c.cmp(cutoff(lo, 0)) >= 0) test = no;
    }
    draw->status = test == yes ? ok : test == no ? retry : refine;
    if (test == tie) {
        if (first) for (int i = 0; i < 3; ++i) work->comparison[i] = coins[i];
        for (int i = 0; i < 11; ++i) work->sum[i] = total.x[i];
        for (int i = 0; i < 8; ++i) work->bound[i] = tail.x[i];
    }
}

template <bool First>
__global__ void decision_kernel(const Key *key, Proposal *draw, Work *work,
                                const uint64_t *coins, unsigned round) {
    if constexpr (First) {
        if (key->status != ok) {
            if (!threadIdx.x) draw->status = key->status;
            return;
        }
    }
    Sum total{};
    if (!First && !threadIdx.x)
        for (int i = 0; i < 11; ++i) total.x[i] = work->sum[i];
    const unsigned count = First ? opaque<2*components-1, false>() : planes;
    for (unsigned j = 0; j < count; ++j) {
        i128 term = 0;
        if (threadIdx.x < opaque<tiles, !First && base == 2>()) {
            auto a = work->partial[j][threadIdx.x];
            term = i128((u128(a[1]) << 64) | a[0]);
        }
        auto sum = sum_block(term, j != 0);
        if (!threadIdx.x) {
            unsigned shift;
            if constexpr (First) {
                // Spell out zero to prevent nvcc from sharing its initialization
                // with the loop counter and changing the register allocation.
                if constexpr (scale == 0)
                    asm("mad.lo.u32 %0, %1, 0, %2;" : "=r"(shift) : "r"(j), "n"(208-scale));
                else
                    asm("mad.lo.u32 %0, %1, %2, %3;"
                        : "=r"(shift) : "r"(j), "n"(scale), "n"(208-scale));
            } else {
                shift = j*24;
            }
            add_term(total, sum, int(shift));
        }
    }
    if (!threadIdx.x && draw->status == (First ? ok : refine))
        decide<First>(draw, work, key, coins, total, First ? 0 : round);
}

} // namespace sigaba::mp12
