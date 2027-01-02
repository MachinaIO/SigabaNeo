#pragma once

#include <cuda_runtime.h>
#include <stdint.h>
#include <stddef.h>
#include <stdexcept>
#include <type_traits>
#include <vector>
#include <algorithm>

namespace sigaba::mp12 {
constexpr unsigned planes = 11;
constexpr uint32_t q = 2013265921, aux = 1811939329;
constexpr unsigned lanes = 8, white_per_warp = 128;
constexpr unsigned max_digits = 64, max_towers = 64;

__host__ __device__ constexpr size_t linear_index(unsigned bx, unsigned by, unsigned bz,
                                                   unsigned gx, unsigned gy, unsigned width, unsigned lane) {
    return ((size_t(bz)*gy+by)*gx+bx)*width+lane;
}

// All counts are per invocation. The secret is uniform on [-radius,radius].
// The proposal and gadget readers use the discrete Gaussian test. Neither
// reader uses a centered binomial approximation.
struct Sampling {
    unsigned columns = 136, radius = 2;
    unsigned public_trials = 5, secret_trials = 3;
    unsigned proposals = 128, refinements = 224;
    unsigned white_rounds = 24, white_ties = 24;
    unsigned gadget_trials = 576, gadget_ties = 24;
};
using UInt128 = unsigned __int128;

inline uint64_t pow_mod(uint64_t x, uint64_t k, uint64_t p) {
    uint64_t y = 1;
    for (; k; k >>= 1, x = UInt128(x)*x%p)
        if (k & 1) y = UInt128(y)*x%p;
    return y;
}

// Deterministic Miller-Rabin witnesses for unsigned 64-bit integers.
inline bool prime(uint64_t p) {
    if (p < 3 || !(p & 1)) return false;
    unsigned s = __builtin_ctzll(p-1);
    for (uint64_t a : {2, 325, 9375, 28178, 450775, 9780504, 1795265022}) {
        if (a%p == 0) continue;
        uint64_t x = pow_mod(a%p, (p-1)>>s, p);
        if (x == 1 || x == p-1) continue;
        for (unsigned i = 1; i < s && x != p-1; ++i) x = UInt128(x)*x%p;
        if (x != p-1) return false;
    }
    return true;
}

// Use both limbs for a 64-bit prime: the uncorrected remainder can have 65 bits.
// For odd p, floor((2^128-1)/p) = floor(2^128/p). Multiplication by
// this reciprocal underestimates the quotient by at most one.
struct Reciprocal {
    uint64_t lo, hi;

    __host__ __device__ UInt128 estimate(UInt128 x) const {
        uint64_t a = x, b = x >> 64;
        UInt128 mid = UInt128(a)*hi + uint64_t((UInt128(a)*lo) >> 64);
        UInt128 cross = UInt128(b)*lo + uint64_t(mid);
        return UInt128(b)*hi + (mid >> 64) + (cross >> 64);
    }

    __host__ __device__ uint64_t reduce(UInt128 x, uint64_t p) const {
        UInt128 r = x - estimate(x)*p;
        return r >= p ? r-p : r;
    }
};

struct Modulus {
    uint64_t p, psi, inv;
    Reciprocal mu;
    Modulus(unsigned n, uint64_t value) : p(value) {
        if (!n || !prime(p) || (p-1)%(2ULL*n))
            throw std::invalid_argument("expected an NTT prime for the requested degree");
        UInt128 reciprocal = ~UInt128(0)/p;
        mu = {uint64_t(reciprocal), uint64_t(reciprocal >> 64)};
        inv = p - (p-1)/n;
        for (uint64_t a = 2;; ++a) {
            psi = pow_mod(a, (p-1)/(2ULL*n), p);
            if (pow_mod(psi, n, p) == p-1) break;
        }
    }

    __host__ __device__ uint64_t shoup(uint64_t x) const {
        uint64_t t = mu.estimate(UInt128(x) << 64);
        return t + ((UInt128(x) << 64)-UInt128(t)*p >= p);
    }
};

inline unsigned ceil_log(uint64_t b) { return 64-__builtin_clzll(b-1); }

enum Status : uint32_t {
    ok, exhausted, invalid_target, invalid_bound, retry, refine
};

struct alignas(16) Key {};
struct alignas(16) Proposal {};
struct alignas(8) Work {};
struct alignas(8) Output {};

struct Tower {
    Modulus mod;
    unsigned index, K;
    uint64_t lift_power, lift_bucket;
    UInt128 lift_norm;
};

// A pointer-free record passed by value. W counts all gadget columns.
// The public CRT basis is independent of the two integer scratch moduli.
struct Shape {
    unsigned base, N, P, digits, W, D, scale, gap;
    uint64_t G, S;
    unsigned components, corrections, proposal_words, digit_half;
    size_t gadget_words, stride, tiles;
    size_t key_words, white_words, perturb_words, online_words;
    Sampling sampling;

    __host__ __device__ bool wide_gram() const {
        return UInt128(sampling.radius)*sampling.radius*N*sampling.columns+1 > q/2;
    }
    __host__ __device__ size_t roots_size() const { return (2ULL*N+2)*8; }
    __host__ __device__ size_t row_start() const { return 2*(P+2)*roots_size(); }
    __host__ __device__ size_t cells() const { return size_t(W)*N; }
    __host__ __device__ size_t coords() const { return size_t(D)*N; }
    // Tape positions can exceed 32 bits even when all coordinate indices fit.
    __host__ __device__ size_t white_offset(size_t warp) const {
        return warp*(size_t(proposal_words)*32*sampling.white_rounds+3ULL*sampling.white_ties);
    }
    __host__ __device__ size_t gadget_offset(size_t word) const { return word*N; }

    // Layout offsets are bytes. The same accessors apply to device pointers
    // and downloaded copies, preserving constness of the underlying buffer.
private:
    template<class T, class Expected, class Buffer>
    __host__ __device__ static auto at(Buffer *p, size_t offset) {
        static_assert(std::is_same_v<std::remove_const_t<Buffer>, Expected>);
        using U = std::conditional_t<std::is_const_v<Buffer>, const T, T>;
        return reinterpret_cast<U *>(reinterpret_cast<uintptr_t>(p) + offset);
    }
    __host__ __device__ size_t key_tail() const { return row_start()+8*(coords()*P+cells()*D); }
    __host__ __device__ size_t draw_tail() const { return ((8*(coords()+size_t(P)*N)+15)&~size_t(15))+16*cells(); }
    __host__ __device__ size_t work_tail() const { return 16*(size_t(stride)*N+size_t(planes)*tiles); }
public:
    size_t key_bytes() const { return key_tail()+16; }
    size_t proposal_bytes() const { return draw_tail()+16; }
    size_t work_bytes() const { return work_tail()+104; }
    size_t output_bytes() const { return 8*coords()+8; }
    size_t target_bytes() const { return 8*size_t(P)*N; }

    template<class T> __host__ __device__ auto roots(T *ptr, unsigned i, bool inverse) const {
        return at<uint64_t, Key>(ptr, (2*i+inverse)*roots_size());
    }
    template<class T> __host__ __device__ auto a(T *ptr) const {
        return at<uint64_t, Key>(ptr, row_start());
    }
    template<class T> __host__ __device__ auto t(T *ptr, unsigned limb) const {
        return at<uint32_t, Key>(ptr, row_start()+8*coords()*P+4*limb*cells()*sampling.columns);
    }
    template<class T> __host__ __device__ auto gram(T *ptr, unsigned limb) const {
        return at<uint32_t, Key>(ptr, row_start()+8*coords()*P+4*cells()*(2ULL*sampling.columns+limb*W));
    }
    template<class T> __host__ __device__ auto row_bound(T *ptr) const {
        return at<uint64_t, Key>(ptr, key_tail());
    }
    template<class T> __host__ __device__ auto key_status(T *ptr) const {
        return at<uint32_t, Key>(ptr, key_tail()+8);
    }
    template<class T> __host__ __device__ auto p(T *ptr) const {
        return at<int64_t, Proposal>(ptr, 0);
    }
    template<class T> __host__ __device__ auto ap(T *ptr) const {
        return at<uint64_t, Proposal>(ptr, 8*coords());
    }
    template<class T> __host__ __device__ auto v(T *ptr) const {
        return at<__int128, Proposal>(ptr, draw_tail()-16*cells());
    }
    template<class T> __host__ __device__ auto draw_status(T *ptr) const {
        return at<uint32_t, Proposal>(ptr, draw_tail());
    }
    template<class T> __host__ __device__ auto left(T *ptr, unsigned limb) const {
        return at<uint32_t, Work>(ptr, 4ULL*limb*stride*N);
    }
    template<class T> __host__ __device__ auto right(T *ptr, unsigned limb) const {
        return at<uint32_t, Work>(ptr, 4ULL*(2+limb)*stride*N);
    }
    template<class T> __host__ __device__ auto partial(T *ptr, unsigned k, size_t tile) const {
        return at<uint64_t, Work>(ptr, 16*(size_t(stride)*N+k*tiles+tile));
    }
    template<class T> __host__ __device__ auto comparison(T *ptr) const {
        return at<uint64_t, Work>(ptr, work_tail());
    }
    template<class T> __host__ __device__ auto sum(T *ptr) const {
        return at<uint32_t, Work>(ptr, work_tail()+24);
    }
    template<class T> __host__ __device__ auto bound(T *ptr) const {
        return at<uint32_t, Work>(ptr, work_tail()+68);
    }
    template<class T> __host__ __device__ auto x(T *ptr) const {
        return at<int64_t, Output>(ptr, 0);
    }
    template<class T> __host__ __device__ auto out_status(T *ptr) const {
        return at<uint32_t, Output>(ptr, 8*coords());
    }
};
static_assert(std::is_trivially_copyable_v<Shape> && sizeof(Shape) == 160);
static_assert(std::is_trivially_copyable_v<Tower> && sizeof(Tower) == 80);

struct Parameters : Shape {
    std::vector<Tower> towers;
    Modulus scratch[2];

    static unsigned degree(uint64_t n) {
        if (!n || (n & (n-1)) || n > UINT32_MAX)
            throw std::invalid_argument("expected a power-of-two degree");
        return unsigned(n);
    }

    template<class B, class Digit, typename = std::enable_if_t<
        std::is_integral_v<B> && std::is_integral_v<Digit>>>
    Parameters(B b, Digit w, uint64_t n, const std::vector<uint64_t> &basis, Sampling options = {})
        : Shape{}, scratch{{degree(n), q}, {degree(n), aux}} {
        if (b < 2 || uint64_t(b) > UINT32_MAX || w < 1 || uint64_t(w) > max_digits ||
            basis.empty() || basis.size() > max_towers)
            throw std::invalid_argument("invalid radix, digit or tower count");
        base = b;
        digits = w;
        N = n;
        P = basis.size();
        W = P*digits;
        sampling = options;
        const size_t M = sampling.columns;
        const unsigned eta = sampling.radius;
        if (!M || M+W > UINT32_MAX || eta > UINT16_MAX ||
            !sampling.public_trials || !sampling.secret_trials ||
            !sampling.proposals || !sampling.refinements ||
            !sampling.white_rounds || !sampling.gadget_trials)
            throw std::invalid_argument("invalid column count, secret radius or trial budget");
        D = M+W;
        uint64_t largest = *std::max_element(basis.begin(), basis.end());
        if (largest < 3) throw std::invalid_argument("invalid CRT basis");
        unsigned log_g = ceil_log(std::min<uint64_t>(base, largest))+3;
        G = 1ULL << log_g;
        // The theoretical row bound can be loose. Saturate the proposal
        // width at the signed output precision, then check the actual
        // contraction in norm_kernel before allowing use of a key.
        gap = 36;
        const unsigned cap = std::min(64u, 2*(59-log_g));
        const UInt128 energy = UInt128(eta)*eta*M*N;
        while (gap < cap && 1+energy*W*N >= (UInt128(1) << (gap-1))) gap += 2;
        scale = log_g+gap/2-22;
        S = G << (gap/2);
        components = S*8 < aux ? 1 : 2;
        corrections = UInt128(eta)*cells()*64*G < q/2 ? 1 : 2;
        proposal_words = S/2 <= (1ULL<<21) ? 1 : 2;
        digit_half = (base & (base-1)) ? 8 : 4;
        uint64_t half = G/2;
        for (uint64_t p : basis) {
            for (const auto &other : towers)
                if (p == other.mod.p) throw std::invalid_argument("duplicate CRT prime");
            Tower t{Modulus(N,p), unsigned(towers.size()), 1, 1, G, 1};
            while (UInt128(t.lift_power)*base < p) {
                t.lift_power *= base;
                t.lift_norm = t.lift_norm*base*base+1;
                ++t.K;
            }
            if (digits < t.K) throw std::invalid_argument("digits do not cover a CRT prime");
            UInt128 limit = UInt128(p)*p;
            while (t.lift_norm <= limit) { t.lift_bucket >>= 1; limit >>= 2; }
            half = std::max(half, t.lift_bucket);
            towers.push_back(t);
        }
        gadget_words = (size_t(sampling.gadget_trials)+lanes*digits)*(half > (1u<<21) ? 2 : 1)
                       + 3ULL*sampling.gadget_ties;
        stride = std::max(size_t(planes)*W, size_t(components)*D);
        tiles = (cells()+255)/256;
        // Check each actual allocation in wide arithmetic, before any
        // product is narrowed to a device byte or word address.
        auto checked = [](UInt128 words) -> size_t {
            if (words > SIZE_MAX/8) throw std::overflow_error("MP12 allocation size overflow");
            return size_t(words);
        };
        checked(row_start()/8+UInt128(coords())*P+UInt128(cells())*D+2);
        checked(UInt128(2)*stride*N+2*planes*tiles+13+(coords()+size_t(P)*N+1)+2*cells()+2);
        key_words = checked(UInt128(N)*M*(UInt128(sampling.public_trials)*P+
                                         UInt128(sampling.secret_trials)*W));
        auto warps = (coords()+white_per_warp-1)/white_per_warp;
        perturb_words = checked(UInt128(warps)*white_offset(1)+3);
        white_words = perturb_words-3;
        online_words = checked(UInt128(P)*N*gadget_words);
    }
};

// All enqueue functions are asynchronous, including on rejection. The caller must
// use a fresh tape per attempt and a fresh accepted Proposal per target. A Key is
// reusable. The other buffers belong to one in-flight call or stream.
cudaError_t prepare(const Parameters &cfg, Key *key, const uint64_t *coins, cudaStream_t stream);
cudaError_t propose(const Parameters &cfg, const Key *key, Proposal *draw, Work *work,
                    const uint64_t *coins, cudaStream_t stream);
// The proposal tape can be overwritten immediately after propose on this stream.
// A tied decision retains its 192-bit coin in Work until resolution.
// Pass 1 after a tied proposal, then increment once per consecutive tie.
cudaError_t refine_once(const Parameters &cfg, const Key *key, Proposal *draw, Work *work, unsigned round,
                        cudaStream_t stream);
cudaError_t finish(const Parameters &cfg, const Key *key, const Proposal *draw, Work *work,
                   const uint64_t *target, const uint64_t *coins, Output *out,
                   cudaStream_t stream);

} // namespace sigaba::mp12
