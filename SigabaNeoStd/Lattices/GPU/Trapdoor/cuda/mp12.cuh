#pragma once

#include <cuda_runtime.h>
#include <stdint.h>
#include <stddef.h>
#include <stdexcept>
#include <type_traits>
#include <vector>
#include <algorithm>

namespace sigaba::mp12 {
constexpr unsigned M = 136, eta = 2, planes = 11;
constexpr uint32_t q = 2013265921, aux = 1811939329;
constexpr unsigned ta = 5, tt = 3, lanes = 8;
constexpr unsigned white_per_warp = 128, white_rounds = 24, tie_slots = 24;
constexpr unsigned max_proposals = 128, max_refinements = 224, max_digits = 64, max_towers = 64;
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

struct Modulus {
    uint64_t p, psi, inv;
    Modulus(unsigned n, uint64_t value) : p(value) {
        if (p >= (1ULL<<60) || !prime(p) || (p-1)%(2ULL*n))
            throw std::invalid_argument("expected an NTT prime of at most 60 bits");
        inv = p - (p-1)/n;
        for (uint64_t a = 2;; ++a) {
            psi = pow_mod(a, (p-1)/(2ULL*n), p);
            if (pow_mod(psi, n, p) == p-1) break;
        }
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
    unsigned gadget_words, stride, tiles;
    size_t key_words, white_words, perturb_words, online_words;

    __host__ __device__ size_t roots_size() const { return (2ULL*N+2)*8; }
    __host__ __device__ size_t row_start() const { return 2*(P+2)*roots_size(); }
    __host__ __device__ size_t cells() const { return size_t(W)*N; }
    __host__ __device__ size_t coords() const { return size_t(D)*N; }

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
        return at<uint32_t, Key>(ptr, row_start()+8*coords()*P+4*limb*cells()*M);
    }
    template<class T> __host__ __device__ auto gram(T *ptr, unsigned limb) const {
        return at<uint32_t, Key>(ptr, row_start()+8*coords()*P+4*cells()*(2*M+limb*W));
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
    template<class T> __host__ __device__ auto partial(T *ptr, unsigned k, unsigned tile) const {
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
static_assert(std::is_trivially_copyable_v<Shape> && sizeof(Shape) == 112);
static_assert(std::is_trivially_copyable_v<Tower> && sizeof(Tower) == 64);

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
    Parameters(B b, Digit w, uint64_t n, const std::vector<uint64_t> &basis)
        : Shape{}, scratch{{degree(n), q}, {degree(n), aux}} {
        if (b < 2 || uint64_t(b) > UINT32_MAX || w < 1 || uint64_t(w) > max_digits ||
            basis.empty() || basis.size() > max_towers)
            throw std::invalid_argument("invalid radix, digit or tower count");
        base = b;
        digits = w;
        N = n;
        P = basis.size();
        W = P*digits;
        D = M+W;
        uint64_t largest = *std::max_element(basis.begin(), basis.end());
        if (largest < 3) throw std::invalid_argument("invalid CRT basis");
        unsigned log_g = ceil_log(std::min<uint64_t>(base, largest))+3;
        G = 1ULL << log_g;
        // Increase S/G by powers of two until the Gram bound contracts by 1/2.
        gap = 36;
        while (1+UInt128(eta)*eta*N*N*M*W >= (UInt128(1) << (gap-1))) gap += 2;
        scale = log_g+gap/2-22;
        if (scale > 37 || coords() > UINT32_MAX || size_t(M)*W*N > UINT32_MAX ||
            cells()*W > UINT32_MAX || size_t(planes)*cells() > UINT32_MAX)
            throw std::overflow_error("sampler exceeds signed output or kernel index capacity");
        S = G << (gap/2);
        components = S*8 < aux ? 1 : 2;
        corrections = UInt128(2)*cells()*64*G < q/2 ? 1 : 2;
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
        gadget_words = (576+8*digits)*(half > (1u<<21) ? 2 : 1)+3*tie_slots;
        stride = std::max(planes*W, components*D);
        tiles = (cells()+255)/256;
        key_words = size_t(N)*M*(ta*P+W*tt);
        white_words = (coords()+white_per_warp-1)/white_per_warp*(proposal_words*32*white_rounds+3*tie_slots);
        perturb_words = white_words+3;
        online_words = size_t(N)*P*gadget_words;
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
