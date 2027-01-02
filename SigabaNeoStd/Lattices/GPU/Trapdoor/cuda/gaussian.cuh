#pragma once
#include "operations.cuh"

namespace sigaba::mp12 {

// Randomness per proposal: 16 bits for a geometric bucket, a side bit, at most
// 21 offset bits and a 26-bit comparison prefix. The two sides start
// at floor(center) and floor(center)+1. Each point in bucket b therefore has
// proposal mass 2^(-b)/(4h). Accepting with 2^b exp(-pi u) cancels that factor.
// A bucket wider than 21 bits takes its offset from a second word.
struct Candidate {
    int64_t value;
    uint32_t bucket, prefix;
};

__device__ inline Candidate candidate(uint64_t r, int64_t center, uint64_t h,
                                      uint64_t extra) {
    unsigned b = __ffs(int(r & 65535)) - 1;
    if (b >= 16) return {0, 16, 0};
    int64_t k = b * h + ((h > (1u<<21) ? extra : r >> 17) & (h - 1));
    return {center + ((r & 65536) ? 1 + k : -k), b, uint32_t(r >> 38)};
}

enum Test { no, yes, tie };

// Directed rounding encloses exp(-pi u / 2^14) by Taylor polynomials of
// degrees four and five. All factors are nonnegative for 0 <= u <= 65.
// Fourteen squarings undo the range reduction. No library exponential or
// approximate division is used. The one-ulp guard also covers the fixed cutoff.
__device__ inline Test compare(Candidate c, double lo, double hi) {
    if (c.bucket == 16 || lo >= 64) return no;
    if (hi >= 64) return c.prefix ? no : tie;
    double l = 0, h = 1;
#pragma unroll
    for (int k = 5; k >= 1; --k) {
        // Surround each compile-time pi/(16384*k) by more than two ulps.
        double c = 0x1.921fb54442d18p-13 / k;
        double ll = __fma_rd(-__dmul_ru(hi, c * 0x1.0000000000004p0), h, 1.);
        h = __fma_ru(-__dmul_rd(lo, c * 0x1.ffffffffffff8p-1), l, 1.);
        l = ll;
    }
#pragma unroll
    for (int i = 0; i < 14; ++i) {
        l = __dmul_rd(l, l);
        h = __dmul_ru(h, h);
    }
    double scale = double(1ULL << (26 + c.bucket));
    if (double(c.prefix) >= h * scale) return no;
    if (double(c.prefix + 1) < l * scale) return yes;
    return tie;
}

__device__ inline double down(u128 a) {
    return __dadd_rd(__ull2double_rd(uint64_t(a >> 64)) * 0x1p64, __ull2double_rd(uint64_t(a)));
}

__device__ inline double up(u128 a) {
    return __dadd_ru(__ull2double_ru(uint64_t(a >> 64)) * 0x1p64, __ull2double_ru(uint64_t(a)));
}

// Exponent denominator = a*b*width^2. Keeping the factors separate
// accommodates radices whose squared prefix norms exceed one 128-bit word.
struct Denominator {
    u128 a, b;
    uint64_t width;
};

__device__ __noinline__ bool resolve(Candidate c, Triple distance, Denominator den,
                                     uint64_t a, uint64_t b, uint64_t d) {
    auto threshold = cutoff(exponent(distance, den.a, den.b, den.width), c.bucket);
    Coin v = coin((uint64_t(c.prefix) << 38) | (a >> 26), b, d);
    return v.cmp(threshold) < 0;
}

// Like upstream raw_matrix_sample_kernel, each 64-thread block produces four
// coefficients per lane. A ballot compacts independent accepted candidates
// in tape order, so a slow lane cannot stall the other 31 samplers.
__global__ void white_kernel(Shape cfg, const uint64_t *tape, Proposal *draw) {
    const unsigned lane = threadIdx.x & 31;
    const size_t warp = linear_lane()/32;
    const size_t first = warp*white_per_warp;
    const unsigned white_rounds = cfg.sampling.white_rounds;
    if (first >= cfg.coords()) return;
    unsigned need = unsigned(min(size_t(white_per_warp),cfg.coords()-first));
    const uint64_t *r = tape + cfg.white_offset(warp);
    unsigned count = 0;
    size_t used = 0;
    const unsigned earlier = (1u << lane) - 1;
    for (unsigned round = 0; round < white_rounds; ++round) {
        const uint64_t *word = r + 32ULL * cfg.proposal_words * round + lane;
        auto c = candidate(word[0], 0, cfg.S/2, cfg.proposal_words == 2 ? word[32] : 0);
        uint64_t distance = c.value < 0 ? -c.value : c.value;
        double l = __ull2double_rd(distance) / double(cfg.S);
        double h = __ull2double_ru(distance) / double(cfg.S);
        Test test = compare(c, __dmul_rd(l,l), __dmul_ru(h,h));
        unsigned tied = __ballot_sync(0xffffffff, test == tie);
        if (used + __popc(tied) > cfg.sampling.white_ties) break;
        bool accept = test == yes;
        if (test == tie) {
            const uint64_t *extra = r + cfg.proposal_words * 32ULL * white_rounds + 3 * (used + __popc(tied & earlier));
            accept = resolve(c, {distance,0}, {1,1,cfg.S},
                             extra[0], extra[1], extra[2]);
        }
        used += __popc(tied);
        unsigned mask = __ballot_sync(0xffffffff, accept);
        unsigned at = count + __popc(mask & earlier);
        if (accept && at < need) cfg.p(draw)[first + at] = c.value;
        count += __popc(mask);
        if (count >= need) return;
    }
    for (unsigned i = count + lane; i < need; i += 32) cfg.p(draw)[first + i] = 0;
    if (!lane) atomicMax(cfg.draw_status(draw), unsigned(exhausted));
}

// One independent tape per syndrome coefficient. A tie consumes three extra
// words. Denominator is the squared width times divisor^2 and is integral.
struct GadgetStream {
    const uint64_t *tape;
    size_t pos = 0;

    __device__ bool sample(const Shape &cfg, i128 center, uint64_t weight, u128 divisor, Denominator denominator,
                           uint64_t h, int64_t &out) {
        // A floating quotient is only a hint. The exact integer remainder
        // selects the floor, including a center just below an integer.
        // Use the same directed conversion as the interval test. Rounding the
        // magnitude down only affects the hint, which is corrected below.
        double magnitude = down(center < 0 ? u128(-center) : u128(center));
        double approx = (center < 0 ? -magnitude : magnitude) * double(weight) / down(divisor);
        // A possible output is bounded by 64*G and the largest bucket
        // is shorter than 16*G. Leave ample room for signed increments.
        if (approx < -0x1p55 || approx > 0x1p55) return false;
        int64_t floor = __double2ll_rd(approx);
        Triple zero{}, d{divisor,0};
        Triple numerator = Triple::times(center < 0 ? -u128(center) : u128(center),weight);
        Triple multiple = Triple::times(divisor,floor < 0 ? -floor : floor);
        Triple rem = (center < 0 ? zero-numerator : numerator) - (floor < 0 ? zero-multiple : multiple);
        if (rem.negative()) { --floor; rem = rem+d; }
        if (!rem.negative() && (rem.high || rem.low >= divisor)) { ++floor; rem = rem-d; }
        if (rem.high || rem.low >= divisor) return false;
        double rlo = __ddiv_rd(1., __dmul_ru(up(denominator.a), up(denominator.b)));
        double rhi = __ddiv_ru(1., __dmul_rd(down(denominator.a), down(denominator.b)));
        unsigned lane = threadIdx.x % lanes;
        unsigned group = (threadIdx.x % 32) - lane;
        unsigned mask = ((1u << lanes)-1) << group;
        unsigned step = h > (1u<<21) ? 2 : 1;
        // Evaluate consecutive proposals together. Stop at the earliest
        // acceptance or ambiguous prefix. A tie changes the tape cursor,
        // so results after it are discarded even if they would accept.
        while (pos + step <= cfg.gadget_words) {
            size_t j = pos + step*lane;
            bool fits = j + step <= cfg.gadget_words;
            uint64_t first = fits ? tape[cfg.gadget_offset(j)] : 0;
            uint64_t extra = step == 2 && fits ? tape[cfg.gadget_offset(j+1)] : 0;
            Candidate c = candidate(first, floor, h, extra);
            int64_t delta = c.value - floor;
            Triple distance = delta <= 0 ? Triple::times(divisor,-delta)+rem
                                         : Triple::times(divisor,delta)-rem;
            double l = __dadd_rd(__ull2double_rd(distance.high)*0x1p128,down(distance.low))/double(cfg.G);
            double u = __dadd_ru(__ull2double_ru(distance.high)*0x1p128,up(distance.low))/double(cfg.G);
            Test t = compare(c, __dmul_rd(__dmul_rd(l,l), rlo),
                             __dmul_ru(__dmul_ru(u,u), rhi));
            unsigned votes = __ballot_sync(mask, t != no) & mask;
            if (!votes) {
                pos += step*lanes;
                continue;
            }
            unsigned winner = __ffs(votes)-1-group;
            pos += step*(winner+1);
            int64_t value = __shfl_sync(mask, static_cast<long long>(c.value), winner, lanes);
            bool accepted = t == yes;
            bool needs = __shfl_sync(mask, int(t), winner, lanes) == tie;
            if (needs) {
                if (pos + 3 > cfg.gadget_words) return false;
                if (winner == lane)
                    accepted = resolve(c, distance, denominator, tape[cfg.gadget_offset(pos)],
                                       tape[cfg.gadget_offset(pos+1)], tape[cfg.gadget_offset(pos+2)]);
                pos += 3;
            }
            if (__shfl_sync(mask, int(accepted), winner, lanes)) {
                out = value;
                return true;
            }
        }
        return false;
    }
};

// upstream sampleG (a28e9a94, preimage.cuh), with exact rational centers.
// The minimal positional prefix has B^(K-1)<q. Extra digits are independent
// Gaussians whose public contribution is subtracted before sampling the prefix.
__device__ inline bool sample_g(const Shape &cfg, const Tower &t, uint64_t v, GadgetStream &stream, int64_t *z) {
    unsigned N = cfg.N;
    uint64_t q = t.mod.p;
    // One sequence of draws per tower. The runtime configuration fixes the stage numbers.
    // All eight lanes share the cursor, including the three words consumed on a tie.
    const unsigned extras = cfg.digits-t.K;
    const unsigned width = cfg.digits;
    const unsigned radix = cfg.base;
    uint64_t scale_mod = t.mod.mu.reduce(u128(t.lift_power)*cfg.base,q);
    uint64_t weight = t.lift_power;
    const uint64_t high_half = cfg.G/2;
    const uint64_t middle_half = t.lift_bucket;
    const uint64_t low_half = cfg.digit_half;
    u128 norm = t.lift_norm;
    i128 h = 0;
#pragma unroll 1
    for (unsigned stage = 0; stage < width; ++stage) {
        bool extra = stage < extras, lifting = stage == extras;
        u128 prev = norm-u128(weight)*weight;
        i128 center = extra ? 0 : lifting ? -i128(v) : h;
        u128 divisor = extra ? 1 : lifting ? q : norm;
        Denominator den{extra ? 1 : norm, stage <= extras ? 1 : prev, cfg.G};
        uint64_t half = extra ? high_half : lifting ? middle_half : low_half;
        // Evaluate the positional range check together with the success flag.
        // A failed draw leaves the initialized digit in place.
        int64_t digit = 0;
        bool sampled = stream.sample(cfg, center, stage <= extras ? 1 : weight, divisor, den, half, digit);
        bool in_range = digit >= -int64_t(64*cfg.G) && digit <= int64_t(64*cfg.G);
        if (!(sampled & ((stage <= extras) | in_range))) return false;
        if (stage > extras) {
            if (threadIdx.x % lanes == 0) z[size_t(width-stage)*N] = digit;
            h -= i128(digit) * weight;
            norm = prev;
            weight /= radix;
        } else if (lifting) {
            h = i128(v) + i128(digit) * q;
        } else {
            if (threadIdx.x % lanes == 0) z[size_t(width-extras+stage)*N] = digit;
            uint64_t y = digit < 0 ? uint64_t(-digit) : uint64_t(digit);
            uint64_t correction = t.mod.mu.reduce(u128(y)*scale_mod,q);
            v = digit < 0 ? add_mod_u64(v,correction,q) : sub_mod_u64(v,correction,q);
            scale_mod = t.mod.mu.reduce(u128(scale_mod)*radix,q);
        }
    }
    if (h < -i128(64*cfg.G) || h > i128(64*cfg.G)) return false;
    if (threadIdx.x % lanes == 0) z[0] = int64_t(h);
    return true;
}

__global__ void gadget_kernel(Shape cfg, Tower t, const Proposal *draw, const uint64_t *target,
                              const uint64_t *coins, Work *work, Output *out) {
    unsigned i = (blockIdx.x * blockDim.x + threadIdx.x) / lanes;
    unsigned N = cfg.N;
    if (i >= N) return;
    size_t slot = size_t(t.index)*N+i;
    uint64_t u = target[slot], p = t.mod.p, ap = cfg.ap(draw)[slot];
    const size_t M = cfg.sampling.columns;
    size_t first = t.index*cfg.digits;
    int64_t *z = cfg.x(out) + (M+first)*N+i;
    GadgetStream stream{coins+cfg.gadget_offset(t.index*cfg.gadget_words)+i};
    bool valid = u < p && *cfg.draw_status(draw) == ok &&
        sample_g(cfg,t,sub_mod_u64(u,ap,p),stream,z);
    if (threadIdx.x % lanes != 0) return;
    const unsigned width = cfg.digits;
    if (!valid) {
        atomicMax(cfg.out_status(out), u >= p ? unsigned(invalid_target) :
                  *cfg.draw_status(draw) != ok ? *cfg.draw_status(draw) : unsigned(exhausted));
#pragma unroll 1
        for (unsigned j = 0; j < width; ++j) z[size_t(j)*N] = 0;
    }
#pragma unroll 1
    for (unsigned j = 0; j < width; ++j) {
        int64_t digit = z[size_t(j)*N];
        int64_t proposal = cfg.p(draw)[(M+first+j)*N+i];
        cfg.right(work, 0)[(first+j)*N+i] = uint32_t((digit % int64_t(q) + q) % q);
        if (cfg.corrections == 2)
            cfg.right(work, 1)[(first+j)*N+i] = uint32_t((digit % int64_t(aux) + aux) % aux);
        z[size_t(j)*N] = digit + proposal;
    }
}

} // namespace sigaba::mp12
