#pragma once

#include <cuda_runtime.h>
#include <stdint.h>
#include <stddef.h>
#include <type_traits>

// Fixed circuit profile. Compile with -DSIGABA_MP12_BASE=B and optionally
// -DSIGABA_MP12_DIGITS=w. The default w is the minimum with B^w >= q.
// Widths use exp(-pi ||x||^2 / s^2), not standard deviations.
namespace sigaba::mp12 {
#ifndef SIGABA_MP12_BASE
#define SIGABA_MP12_BASE 2
#endif
constexpr unsigned N = 1024, M = 136, eta = 2;
constexpr uint32_t q = 2013265921, aux = 1811939329;
static_assert(std::is_integral_v<decltype(SIGABA_MP12_BASE)> &&
              (SIGABA_MP12_BASE) >= 2 && (SIGABA_MP12_BASE) <= UINT32_MAX,
              "the gadget radix must be an integer in [2, 2^32-1]");
constexpr uint32_t base = SIGABA_MP12_BASE;

constexpr unsigned digits_for(uint32_t b) {
    unsigned w = 1;
    for (uint64_t p = b; p < q; p *= b) ++w;
    return w;
}

constexpr unsigned ceil_log(uint32_t b) {
    unsigned k = 0;
    while ((1ULL << k) < b) ++k;
    return k;
}

constexpr unsigned K = digits_for(base);
#ifdef SIGABA_MP12_DIGITS
// Check the original value before conversion can wrap it into a valid width.
static_assert(std::is_integral_v<decltype(SIGABA_MP12_DIGITS)> &&
              (SIGABA_MP12_DIGITS) > 0 && (SIGABA_MP12_DIGITS) <= UINT32_MAX,
              "the digit count must be a positive 32-bit integer");
constexpr unsigned W = SIGABA_MP12_DIGITS;
#else
constexpr unsigned W = K;
#endif
constexpr unsigned D = M+W;
static_assert(W >= K, "the positional expansion must cover all residues");
static_assert(W <= (1ULL << 35)/(uint64_t(eta)*eta*N*N*M),
              "the configured perturbation gap requires at most 60 digits");
constexpr unsigned g_log = ceil_log(base < q ? base : q) + 3;
constexpr uint64_t G = 1ULL << g_log, S = G << 18;
constexpr unsigned scale = g_log-4;
constexpr unsigned components = S*8 < aux ? 1 : 2;
constexpr unsigned corrections = 2ULL*W*N*64*G < q/2 ? 1 : 2;
constexpr unsigned proposal_words = S/2 <= (1ULL << 21) ? 1 : 2;
static_assert(2ULL*W*N*64*G < uint64_t(q)*aux/2);
static_assert(1ULL + uint64_t(eta)*eta*N*N*M*W < (1ULL << 35));

constexpr uint64_t radix_power(unsigned i) {
    uint64_t a = 1;
    while (i--) a *= base;
    return a;
}

constexpr uint64_t norm_at(unsigned i) {
    uint64_t a = 1;
    while (i--) a = a*base*base + 1;
    return a;
}

// Pick the smallest power of two h with 2h >= G sqrt(norm) / q.
// The comparison uses squares of integers and never forms G^2 norm.
constexpr uint64_t lift_half() {
    uint64_t h = G;
    for (unsigned j = 0; j <= 31; ++j) {
        if ((static_cast<unsigned __int128>(norm_at(K-1)) << (2*j)) > uint64_t(q)*q) break;
        h >>= 1;
    }
    return h;
}
constexpr uint64_t digit_half = base && !(base & (base-1)) ? 4 : 8;
constexpr uint64_t lift_bucket = lift_half();
constexpr uint64_t lift_norm = norm_at(K-1);
constexpr uint64_t lift_power = radix_power(K-1);
constexpr unsigned ta = 5, tt = 3;
constexpr unsigned white_per_warp = 128, white_rounds = 24, tie_slots = 24;
constexpr unsigned lanes = 8;
constexpr unsigned gadget_rounds = 576+8*W;
constexpr unsigned gadget_words =
    gadget_rounds * (G/2 > (1u<<21) || lift_bucket > (1u<<21) ? 2 : 1) + 3*tie_slots;
constexpr size_t key_words = (size_t(M) * ta + size_t(M) * W * tt) * N;
constexpr size_t white_words = D * N / white_per_warp * (proposal_words * 32 * white_rounds + 3 * tie_slots);
constexpr size_t perturb_words = white_words + 3;
constexpr size_t online_words = N * gadget_words;
constexpr unsigned max_proposals = 128, max_refinements = 224;

// A profile constant that the optimizer cannot fold. Every base other than
// two then compiles to one instruction sequence in which only the immediate
// of this move depends on the profile. Base two keeps the folded constant.
template <uint32_t X>
__device__ __forceinline__ uint32_t opaque() {
    if constexpr (base == 2) {
        return X;
    } else {
        uint32_t y;
        asm("mov.u32 %0, %1;" : "=r"(y) : "n"(X));
        return y;
    }
}

enum Status : uint32_t {
    ok, exhausted, invalid_target, invalid_bound, retry, refine
};

// All arrays are on the caller's device. No PRG or hidden host entropy source.
// Polynomials are contiguous. The trapdoor layout is [digit][left row][coefficient].
struct Twiddles {
    uint64_t powers[N], shoup[N], inv, inv_shoup;
};

struct Key {
    Twiddles roots[2][2];
    uint32_t a[D * N];                        // public row, transformed modulo q
    uint32_t t[2][W * M * N];                 // evaluations of the same small integers
    uint32_t gram[2][W * W * N];              // I + T* T
    uint64_t row_bound;
    uint32_t status;
};

constexpr unsigned planes = 11;  // signed radix 2^24, 208 fractional bits

struct Proposal {
    int64_t p[D * N];
    uint32_t ap[N];
    __int128 v[W * N];                         // X* p
    uint32_t status;
};

// One workspace per stream, independent of the total number of targets.
// A rare refinement uses all planes. The common path fits the same two buffers.
constexpr unsigned stride = planes*W > components*D ? planes*W : components*D;
struct Work {
    uint32_t a[2][stride * N];
    uint32_t b[2][stride * N];
    uint64_t partial[planes][W * N / 256][2];
    uint64_t comparison[3];                   // retained only for a tied decision
    uint32_t sum[11];
    uint32_t bound[8];
};

struct Output {
    int64_t x[D * N];
    uint32_t status;
};

// All enqueue functions are asynchronous, including on rejection. The caller must
// use a fresh tape per attempt and a fresh accepted Proposal per target. A Key is
// reusable. The other buffers belong to one in-flight call or stream.
cudaError_t prepare(Key *key, const uint64_t *coins, cudaStream_t stream);
cudaError_t propose(const Key *key, Proposal *draw, Work *work,
                    const uint64_t *coins, cudaStream_t stream);
// The proposal tape can be overwritten immediately after propose on this stream.
// A tied decision retains its 192-bit coin in Work until resolution.
// Pass 1 after a tied proposal, then increment once per consecutive tie.
cudaError_t refine_once(const Key *key, Proposal *draw, Work *work, unsigned round,
                        cudaStream_t stream);
cudaError_t finish(const Key *key, const Proposal *draw, Work *work,
                   const uint32_t *target, const uint64_t *coins, Output *out,
                   cudaStream_t stream);

} // namespace sigaba::mp12
