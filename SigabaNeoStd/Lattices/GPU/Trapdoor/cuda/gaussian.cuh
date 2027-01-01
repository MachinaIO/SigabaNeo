#pragma once
#include "mp12.cuh"
#include "fixed.cuh"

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
    uint64_t a, b, width;
};

__device__ __noinline__ bool resolve(Candidate c, u128 distance, Denominator den,
                                     uint64_t a, uint64_t b, uint64_t d) {
    auto r = from128(distance);
    auto divisor = product(from128(u128(den.a)*den.b), from128(u128(den.width)*den.width));
    auto threshold = cutoff(quotient(product(r, r), divisor), c.bucket);
    Coin v = coin((uint64_t(c.prefix) << 38) | (a >> 26), b, d);
    return v.cmp(threshold) < 0;
}

// Like mxx raw_matrix_sample_kernel, each 64-thread block produces four
// coefficients per lane. A ballot compacts independent accepted candidates
// in tape order, so a slow lane cannot stall the other 31 samplers.
__global__ void white_kernel(const uint64_t *tape, Proposal *draw) {
    const unsigned lane = threadIdx.x & 31;
    const unsigned warp = (blockIdx.x * blockDim.x + threadIdx.x) / 32;
    const unsigned first = warp * white_per_warp;
    if (first >= D*N) return;
    const uint64_t *r = tape + warp * (proposal_words * 32 * white_rounds + 3 * tie_slots);
    unsigned count = 0, used = 0;
    const unsigned earlier = (1u << lane) - 1;
    for (unsigned round = 0; round < white_rounds; ++round) {
        const uint64_t *word = r + 32 * proposal_words * round + lane;
        auto c = candidate(word[0], 0, S/2, proposal_words == 2 ? word[32] : 0);
        uint64_t distance = c.value < 0 ? -c.value : c.value;
        double l = __ull2double_rd(distance) / double(S);
        double h = __ull2double_ru(distance) / double(S);
        Test test = compare(c, __dmul_rd(l,l), __dmul_ru(h,h));
        unsigned tied = __ballot_sync(0xffffffff, test == tie);
        if (used + __popc(tied) > tie_slots) break;
        bool accept = test == yes;
        if (test == tie) {
            const uint64_t *extra = r + proposal_words * 32 * white_rounds + 3 * (used + __popc(tied & earlier));
            accept = resolve(c, distance, {1,1,S},
                             extra[0], extra[1], extra[2]);
        }
        used += __popc(tied);
        unsigned mask = __ballot_sync(0xffffffff, accept);
        unsigned at = count + __popc(mask & earlier);
        if (accept && at < white_per_warp) draw->p[first + at] = c.value;
        count += __popc(mask);
        if (count >= white_per_warp) return;
    }
    for (unsigned i = count + lane; i < white_per_warp; i += 32) draw->p[first + i] = 0;
    if (!lane) atomicMax(&draw->status, unsigned(exhausted));
}

// One independent tape per syndrome coefficient. A tie consumes three extra
// words. Denominator is the squared width times divisor^2 and is integral.
struct GadgetStream {
    const uint64_t *tape;
    unsigned pos = 0;

    __device__ bool sample(i128 center, uint64_t divisor, Denominator denominator,
                           uint64_t h, int64_t &out) {
        // A floating quotient is only a hint. The exact integer remainder
        // selects the floor, including a center just below an integer.
        // Use the same directed conversion as the interval test. Rounding the
        // magnitude down only affects the hint, which is corrected below.
        double magnitude = down(center < 0 ? u128(-center) : u128(center));
        double approx = (center < 0 ? -magnitude : magnitude) / double(divisor);
        int64_t floor = __double2ll_rd(approx);
        i128 rem = center - i128(floor)*divisor;
        if (rem < 0) { --floor; rem += divisor; }
        if (rem >= divisor) { ++floor; rem -= divisor; }
        if (rem < 0 || rem >= divisor) return false;
        double rlo = __ddiv_rd(1., __dmul_ru(up(denominator.a), up(denominator.b)));
        double rhi = __ddiv_ru(1., __dmul_rd(down(denominator.a), down(denominator.b)));
        unsigned lane = threadIdx.x % lanes;
        unsigned group = (threadIdx.x % 32) - lane;
        unsigned mask = ((1u << lanes)-1) << group;
        unsigned step = h > (1u<<21) ? 2 : 1;
        // Evaluate consecutive proposals together. Stop at the earliest
        // acceptance or ambiguous prefix. A tie changes the tape cursor,
        // so results after it are discarded even if they would accept.
        while (pos + step <= gadget_words) {
            unsigned j = pos + step*lane;
            bool fits = j + step <= gadget_words;
            uint64_t first = fits ? tape[N*j] : 0;
            uint64_t extra = step == 2 && fits ? tape[N*(j+1)] : 0;
            Candidate c = candidate(first, floor, h, extra);
            i128 diff = i128(c.value - floor)*divisor - rem;
            u128 distance = diff < 0 ? -diff : diff;
            double l = down(distance) / double(G), u = up(distance) / double(G);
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
                if (pos + 3 > gadget_words) return false;
                if (winner == lane)
                    accepted = resolve(c, distance, denominator, tape[N*pos], tape[N*(pos+1)],
                                       tape[N*(pos+2)]);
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

template <uint64_t X>
__device__ __forceinline__ uint64_t profile_word() {
    uint64_t y;
    asm("mov.u64 %0, %1;" : "=l"(y) : "n"(X));
    return y;
}

// mxx sampleG (a28e9a94, preimage.cuh), with exact rational centers.
// The minimal positional prefix has B^(K-1)<q. Extra digits are independent
// Gaussians whose public contribution is subtracted before sampling the prefix.
__device__ inline bool sample_g(uint32_t v, GadgetStream &stream, int64_t *z) {
    // One sequence of W draws. The public profile fixes the stage numbers.
    // All eight lanes share the cursor, including the three words consumed on a tie.
    const unsigned extras = opaque<W-K, false>();
    const unsigned width = opaque<W, false>();
    const unsigned radix = opaque<base, false>();
    uint32_t scale_mod = opaque<uint32_t(lift_power * base % q), false>();
    uint32_t weight = opaque<uint32_t(lift_power), false>();
    const uint64_t high_half = profile_word<G/2>();
    const uint64_t middle_half = profile_word<lift_bucket>();
    const uint64_t low_half = profile_word<digit_half>();
    uint64_t norm = profile_word<lift_norm>();
    i128 h = 0;
#pragma unroll 1
    for (unsigned stage = 0; stage < width; ++stage) {
        bool extra = stage < extras, lifting = stage == extras;
        uint64_t prev = norm - uint64_t(weight)*weight;
        i128 center = extra ? 0 : lifting ? -i128(v) : h * weight;
        uint64_t divisor = extra ? 1 : lifting ? q : norm;
        Denominator den{extra ? 1 : norm, stage <= extras ? 1 : prev, G};
        uint64_t half = extra ? high_half : lifting ? middle_half : low_half;
        // Evaluate the positional range check together with the success flag.
        // A failed draw leaves the initialized digit in place.
        int64_t digit = 0;
        bool sampled = stream.sample(center, divisor, den, half, digit);
        bool in_range = digit >= -int64_t(64*G) && digit <= int64_t(64*G);
        if (!(sampled & ((stage <= extras) | in_range))) return false;
        if (stage > extras) {
            if (threadIdx.x % lanes == 0) z[(width-stage)*N] = digit;
            h -= i128(digit) * weight;
            norm = prev;
            weight /= radix;
        } else if (lifting) {
            h = i128(v) + i128(digit) * q;
        } else {
            if (threadIdx.x % lanes == 0) z[(width-extras+stage)*N] = digit;
            int64_t correction = (digit % int64_t(q)) * scale_mod;
            v = uint32_t((int64_t(v) + q - correction % int64_t(q)) % int64_t(q));
            scale_mod = uint64_t(scale_mod) * radix % q;
        }
    }
    if (h < -i128(64*G) || h > i128(64*G)) return false;
    if (threadIdx.x % lanes == 0) z[0] = int64_t(h);
    return true;
}

__global__ void gadget_kernel(const Proposal *draw, const uint32_t *target,
                              const uint64_t *coins, Work *work, Output *out) {
    unsigned i = (blockIdx.x * blockDim.x + threadIdx.x) / lanes;
    if (i >= N) return;
    uint32_t u = target[i];
    int64_t *z = out->x + M*N + i;
    GadgetStream stream{coins+i};
    bool valid = u < q && draw->status == ok &&
        sample_g((u < draw->ap[i] ? u + q : u) - draw->ap[i], stream, z);
    if (threadIdx.x % lanes != 0) return;
    const unsigned width = opaque<W, false>();
    if (!valid) {
        atomicMax(&out->status, u >= q ? unsigned(invalid_target) :
                  draw->status != ok ? draw->status : unsigned(exhausted));
#pragma unroll 1
        for (unsigned j = 0; j < width; ++j) z[j*N] = 0;
    }
#pragma unroll 1
    for (unsigned j = 0; j < width; ++j) {
        int64_t digit = z[j*N];
        int64_t proposal = draw->p[(M+j)*N+i];
        work->b[0][j*N+i] = uint32_t((digit % int64_t(q) + q) % q);
        if (opaque<corrections, false>() == 2)
            work->b[1][j*N+i] = uint32_t((digit % int64_t(aux) + aux) % aux);
        z[j*N] = digit + proposal;
    }
}

} // namespace sigaba::mp12
