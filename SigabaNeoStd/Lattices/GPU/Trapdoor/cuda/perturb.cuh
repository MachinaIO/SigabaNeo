#pragma once
#include "gaussian.cuh"
#include "operations.cuh"

namespace sigaba::mp12 {

// X=[T;I], K=X*X. From a spherical D_S proposal p, accept with probability
// exp(-pi delta), where delta = 2^-(44+gap) v* (I-2^-gap K)^(-1) v,
// v = 2^(-scale) X* p. The first term and ||K||_infinity enclose the series.
// Only an ambiguous comparison needs a further matrix-vector product.
static_assert(planes*24 == 264);
constexpr uint32_t mask24 = (1u << 24)-1;

__device__ inline void partial(const Shape &cfg, Work *work, unsigned k, i128 x, bool reuse = false) {
    i128 v = sum_block(x, reuse);
    if (!threadIdx.x) {
        cfg.partial(work, k, blockIdx.x)[0] = uint64_t(v);
        cfg.partial(work, k, blockIdx.x)[1] = uint64_t(v >> 64);
    }
}

__global__ void norm_v_kernel(Shape cfg, Proposal *draw, Work *work) {
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    unsigned N = cfg.N;
    bool active = i < cfg.cells();
    if (!active) i = 0;
    size_t idx = (i/N)*cfg.components*N + i%N;
    i128 a = recover(cfg.right(work, 0)[idx], cfg.right(work, 1)[idx]);
    i128 b = cfg.components == 1 ? 0 : recover(cfg.right(work, 0)[idx+N], cfg.right(work, 1)[idx+N]);
    if (!active) a = b = 0;
    else cfg.v(draw)[i] = a + b*(1LL << cfg.scale);
    partial(cfg, work, 0, a*a);
    if (cfg.components == 2) {
        partial(cfg, work, 1, 2*a*b, true);
        partial(cfg, work, 2, b*b, true);
    }
}

__device__ inline size_t address(unsigned N, size_t i, unsigned j) {
    return ((i/N)*planes+j)*N + i%N;
}

__device__ inline void store_digit(const Shape &cfg, Work *work, size_t i, unsigned j, uint32_t digit) {
    int32_t d = int32_t(digit & mask24);
    if (j == planes-1 && (d & (1<<23))) d -= 1<<24;
    size_t at = address(cfg.N, i, j);
    cfg.left(work, 0)[at] = residue(d, q);
    cfg.left(work, 1)[at] = residue(d, aux);
}

__global__ void init_digits_kernel(Shape cfg, const Proposal *draw, Work *work) {
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i >= cfg.cells()) return;
    i128 v = cfg.v(draw)[i];
#pragma unroll 1
    for (int j = 0; j < int(planes); ++j) {
        int shift = j*24 - (208-int(cfg.scale));
        uint32_t a = shift <= -24 ? 0 : shift < 0 ? uint32_t(v) << -shift : uint32_t(v >> shift);
        store_digit(cfg, work, i, j, a);
    }
}

// Evaluate floor(K w / 2^gap) in signed Q56.208. Each radix plane is recovered
// exactly since (2^24-1) ||K||_infinity < q*aux/2. The first gap bits are
// discarded once after carrying, including for negative coordinates.
__global__ void advance_kernel(Shape cfg, Work *work) {
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i >= cfg.cells()) return;
    unsigned skip = cfg.gap/24, shift = cfg.gap%24;
    int64_t carry = 0;
    uint32_t prev = 0;
#pragma unroll 1
    for (unsigned j = 0; j < planes+skip+1; ++j) {
        int64_t c = carry;
        if (j < planes) {
            size_t idx = address(cfg.N, i, j);
            c += recover(cfg.right(work, 0)[idx], cfg.right(work, 1)[idx]);
        }
        uint32_t digit = uint32_t(c) & mask24;
        carry = c >> 24;
        if (j > skip) store_digit(cfg, work, i, j-skip-1, (prev >> shift) | (digit << (24-shift)));
        prev = digit;
    }
}

__global__ void dot_kernel(Shape cfg, const Proposal *draw, Work *work) {
    size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
    unsigned j = blockIdx.y;
    bool active = i < cfg.cells();
    if (!active) i = 0;
    int32_t digit = centered(cfg.left(work, 0)[address(cfg.N, i, j)]);
    partial(cfg, work, j, active ? cfg.v(draw)[i]*digit : 0);
}

using Sum = Wide<11>;

// Add signed v times 2^shift, including the sign extension of cross terms.
__device__ inline void add_term(Sum &sum, i128 v, int shift) {
    u128 abs_v = v < 0 ? -u128(v) : u128(v);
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

__device__ inline Fixed contract(Fixed r, uint64_t factor, unsigned gap) {
    // ceil(r * factor / 2^gap). The upward rounding preserves the tail bound.
    auto b = from128(factor);
    Fixed f{}, z{};
    f.x[0] = b.x[0];
    f.x[1] = b.x[1];
    auto t = product(r, f);
    unsigned word = gap/32, shift = gap%32;
    for (int i = 0; i < 8; ++i)
        z.x[i] = uint32_t(((uint64_t(t.x[i+word+1]) << 32) | t.x[i+word]) >> shift);
    bool round = (t.x[word] & ((1u<<shift)-1)) != 0;
    for (unsigned i = 0; i < word; ++i) round |= t.x[i] != 0;
    z.add(round);
    return z;
}

template <bool First>
__device__ inline void decide(const Shape &cfg, Proposal *draw, Work *work, const Key *key,
                              const uint64_t *coins, Sum total, unsigned round) {
    const bool first = round == 0;
    Fixed lo{}, tail{};
    // 224 fractional bits after dividing the dot product by 2^(208+scale+44+gap).
    for (int i = 0; i < 8; ++i) {
        unsigned shift = 64+cfg.scale+cfg.gap-36;
        unsigned j = i+shift/32;
        uint64_t pair = j < 11 ? total.x[j] : 0;
        if (j+1 < 11) pair |= uint64_t(total.x[j+1]) << 32;
        lo.x[i] = uint32_t(pair >> (shift%32));
        if (!first) tail.x[i] = cfg.bound(work)[i];
    }
    if (first && lo.x[7] >= 64) {
        *cfg.draw_status(draw) = retry;
        return;
    }
    tail = first ? contract(lo, 2 * *cfg.row_bound(key), cfg.gap) : contract(tail, *cfg.row_bound(key), cfg.gap);
    // Floor error per coordinate is <2^-208. Contraction by at most 1/2
    // bounds the accumulated dot-product error through the default 224 steps by 2^-216.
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
        else if (round == cfg.sampling.refinements || c.cmp(cutoff(lo, 0)) >= 0) test = no;
    }
    *cfg.draw_status(draw) = test == yes ? ok : test == no ? retry : refine;
    if (test == tie) {
        if (first) for (int i = 0; i < 3; ++i) cfg.comparison(work)[i] = coins[i];
        for (int i = 0; i < 11; ++i) cfg.sum(work)[i] = total.x[i];
        for (int i = 0; i < 8; ++i) cfg.bound(work)[i] = tail.x[i];
    }
}

template <bool First>
__global__ void decision_kernel(Shape cfg, const Key *key, Proposal *draw, Work *work,
                                const uint64_t *coins, unsigned round) {
    if constexpr (First) {
        if (*cfg.key_status(key) != ok) {
            if (!threadIdx.x) *cfg.draw_status(draw) = *cfg.key_status(key);
            return;
        }
    }
    Sum total{};
    if (!First && !threadIdx.x)
        for (int i = 0; i < 11; ++i) total.x[i] = cfg.sum(work)[i];
    const unsigned count = First ? 2*cfg.components-1 : planes;
    for (unsigned j = 0; j < count; ++j) {
        i128 term = 0;
        for (size_t i = threadIdx.x; i < cfg.tiles; i += blockDim.x) {
            auto a = cfg.partial(work, j, i);
            term = i128(u128(term) + ((u128(a[1]) << 64) | a[0]));
        }
        auto sum = sum_block(term, j != 0);
        if (!threadIdx.x) {
            unsigned shift = First ? j*cfg.scale + 208-cfg.scale : j*24;
            add_term(total, sum, int(shift));
        }
    }
    if (!threadIdx.x && *cfg.draw_status(draw) == (First ? ok : refine))
        decide<First>(cfg, draw, work, key, coins, total, First ? 0 : round);
}

} // namespace sigaba::mp12
