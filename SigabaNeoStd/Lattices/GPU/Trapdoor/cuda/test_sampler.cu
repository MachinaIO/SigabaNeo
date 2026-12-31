// Device test of the host sampling endpoint in sampler.cuh. The PRNG supplies
// repeatable test tapes only. The endpoint itself takes explicit tapes.
#include "mp12.cu"
#include "sampler.cuh"
#include <algorithm>
#include <cstdio>
#include <random>
#include <stdexcept>
#include <type_traits>
#include <string>
#include <vector>

using namespace sigaba::mp12;

static_assert(!std::is_copy_constructible_v<Sampler>);
static_assert(!std::is_copy_assignable_v<Sampler>);

static void require(bool test, const char *what) {
    if (!test) throw std::runtime_error(what);
}
static void check(cudaError_t err) {
    if (err != cudaSuccess) throw std::runtime_error(cudaGetErrorString(err));
}

// One pinned staging buffer and one device buffer, refilled for every tape.
// The modes replace a fresh tape by the inputs of the forced failure paths.
struct Source {
    enum Mode { fresh, deny, stale, zero, ones, reject, force_refine };
    cudaStream_t s;
    uint64_t *host, *dev;
    std::mt19937_64 random{795271};
    Mode mode = fresh;
    size_t only = 0;                 // tape size the mode applies to, 0 for all
    unsigned calls = 0;

    explicit Source(cudaStream_t stream) : s(stream) {
        size_t bytes = std::max({key_words, perturb_words, online_words})*8;
        check(cudaMallocHost(&host, bytes));
        check(cudaMallocAsync(&dev, bytes, s));
    }
    ~Source() {
        cudaFreeAsync(dev, s);
        cudaFreeHost(host);
    }
    void set(Mode m, size_t words = 0) {
        mode = m;
        only = words;
        calls = 0;
    }
    uint64_t *next(size_t words) {
        ++calls;
        Mode m = only && only != words ? fresh : mode;
        if (m == deny) return nullptr;
        if (m == stale) return dev;
        if (m == zero || m == ones) {
            check(cudaMemsetAsync(dev, m == zero ? 0 : 255, words*8, s));
            return dev;
        }
        if (m == force_refine) {
            // Bucket zero, left side, zero offset. The perturbation is zero.
            std::fill_n(host, white_words, 0);
            for (size_t warp = 0; warp < D*N/white_per_warp; ++warp) {
                auto *r = host + warp * (proposal_words*32*white_rounds + 3*tie_slots);
                for (unsigned j = 0; j < white_per_warp; ++j)
                    r[(j/32)*32*proposal_words + j%32] = 1;
            }
            std::fill_n(host+white_words, 3, UINT64_MAX);
            --host[white_words+2];             // The last coin below the saturated cutoff.
        } else std::generate_n(host, words, [&] { return random(); });
        // All ones in the comparison coin exceed every acceptance bound.
        if (m == reject) std::fill_n(host+white_words, 3, UINT64_MAX);
        check(cudaMemcpyAsync(dev, host, words*8, cudaMemcpyHostToDevice, s));
        return dev;
    }
    static uint64_t *tape(void *self, size_t words, cudaStream_t) {
        return static_cast<Source *>(self)->next(words);
    }
};

// Blocking transfers below belong to the test. The endpoint never uses them.
template<class T> static std::vector<T> download(const T *dev, size_t n, cudaStream_t s) {
    std::vector<T> host(n);
    check(cudaMemcpyAsync(host.data(), dev, n*sizeof(T), cudaMemcpyDeviceToHost, s));
    check(cudaStreamSynchronize(s));
    return host;
}

static unsigned reverse(unsigned x) {
    unsigned y = 0;
    for (unsigned v = N; v > 1; v >>= 1, x >>= 1) y = 2*y + (x&1);
    return y;
}

// The host transform of test_gpu.cu, modulo q only.
template<class F> static std::vector<uint32_t> transform(unsigned count, F f) {
    std::vector<uint32_t> powers(N, 1), out(size_t(N)*count), a(N);
    for (unsigned k = 1; k < N; ++k) powers[k] = uint64_t(powers[k-1])*1340477990%q;
    for (unsigned row = 0; row < count; ++row) {
        for (unsigned j = 0; j < N; ++j) {
            uint32_t x = uint32_t((f(row*N+j) % int64_t(q) + q) % q);
            a[reverse(j)] = uint64_t(x)*powers[j]%q;
        }
        for (unsigned step = 1; step < N; step *= 2)
            for (unsigned b = 0; b < N; b += 2*step)
                for (unsigned i = 0; i < step; ++i) {
                    uint32_t x = a[b+i];
                    uint32_t y = uint64_t(a[b+step+i])*powers[i*(N/step)]%q;
                    a[b+i] = (x+y)%q;
                    a[b+i+step] = (x+q-y)%q;
                }
        for (unsigned j = 0; j < N; ++j) out[row*N+reverse(j)] = a[j];
    }
    return out;
}

struct Fixture {
    cudaStream_t s;
    Source source;
    Sampler sampler;
    Key *key;
    Output *out;
    uint32_t *target;
    std::vector<uint32_t> a, u;      // public row and target on the host
    static constexpr unsigned accepted_first = UINT32_MAX;

    explicit Fixture(cudaStream_t stream) : s(stream), source(stream) {
        check(sampler.create(s, Source::tape, &source));
        check(cudaMallocAsync(&key, sizeof(Key), s));
        check(cudaMallocAsync(&out, sizeof(Output), s));
        check(cudaMallocAsync(&target, N*sizeof(uint32_t), s));
    }
    ~Fixture() {
        cudaFreeAsync(target, s);
        cudaFreeAsync(out, s);
        cudaFreeAsync(key, s);
    }
    void set_target(uint32_t first) {
        u.resize(N);
        for (auto &x : u) x = source.random()%q;
        u[0] = first;
        check(cudaMemcpyAsync(target, u.data(), N*sizeof(uint32_t), cudaMemcpyHostToDevice, s));
        check(cudaStreamSynchronize(s));
    }
    // A used tape must read back as the pattern that every kernel rejects.
    void burned(size_t words) {
        for (uint64_t x : download(source.dev, words, s)) require(x == UINT64_MAX, "tape not consumed");
    }
    void accepted(const Result &r) {
        require(bool(r), "sample_pre");
        burned(std::max(perturb_words, online_words));
        auto x = download(out->x, D*N, s);
        require(download(&out->status, 1, s)[0] == ok, "output status");
        auto hx = transform(D, [&](unsigned i) { return x[i]; });
        auto hu = transform(1, [&](unsigned i) { return int64_t(u[i]); });
        for (unsigned k = 0; k < N; ++k) {
            unsigned __int128 sum = 0;
            for (unsigned i = 0; i < D; ++i) sum += uint64_t(a[i*N+k])*hx[i*N+k];
            require(uint32_t(sum%q) == hu[k], "A x = u");
        }
    }
    // `accepted_first` is for failures after the proposal loop. An honest
    // rejection may precede the accepted proposal there.
    void rejected(const Result &r, uint32_t status, unsigned proposals, const char *what) {
        require(r.error == cudaSuccess && !r && r.status == status, what);
        require(proposals == accepted_first ? r.proposals >= 1 && source.calls == r.proposals+1
                                            : r.proposals == proposals, what);
        require(download(&out->status, 1, s)[0] != ok, "failed output status");
        for (int64_t z : download(out->x, D*N, s)) require(!z, "failed output");
    }
    Result sample() { return sampler.sample_pre(key, target, out); }
};

static void run(unsigned repeats) {
    cudaStream_t s;
    check(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
    {
        Fixture f(s);
        auto &src = f.source;
        printf("base=%u digits=%u tape=%zu/%zu/%zu\n", base, W,
               key_words*8, perturb_words*8, online_words*8);

        // Invalid arguments and a missing key tape.
        require(f.sampler.create(s, Source::tape, &src) == cudaErrorInvalidValue, "double create");
        require(f.sampler.trap_gen(nullptr).error == cudaErrorInvalidValue, "null key");
        require(f.sampler.sample_pre(f.key, nullptr, f.out).error == cudaErrorInvalidValue,
                "null target");
        require(Sampler().trap_gen(f.key).error == cudaErrorInvalidValue, "uncreated sampler");
        src.set(Source::deny);
        Result r = f.sampler.trap_gen(f.key);
        require(!r && r.status == no_tape, "missing key tape");
        require(download(&f.key->status, 1, s)[0] != ok, "missing key tape leaves a key");

        // An exhausted key tape is reported, and the key refuses to sample.
        f.set_target(0);
        src.set(Source::ones, key_words);
        r = f.sampler.trap_gen(f.key);
        require(r.error == cudaSuccess && r.status == exhausted, "key tape exhaustion");
        f.rejected(f.sample(), exhausted, 1, "sampling with a failed key");

        // TrapGen. A second use of its tape must fail.
        src.set(Source::fresh);
        r = f.sampler.trap_gen(f.key);
        require(bool(r) && src.calls == 1, "trap_gen");
        f.burned(key_words);
        f.a = download(f.key->a, D*N, s);
        Key *other;
        check(cudaMallocAsync(&other, sizeof(Key), s));
        src.set(Source::stale);
        r = f.sampler.trap_gen(other);
        require(r.error == cudaSuccess && r.status == exhausted, "key tape reuse");
        check(cudaFreeAsync(other, s));

        // SamplePre with the proposal loop inside the endpoint.
        src.set(Source::fresh);
        unsigned proposals = 0, refinements = 0;
        for (unsigned i = 0; i < repeats; ++i) {
            f.set_target(i ? uint32_t(src.random()%q) : q-1);
            src.calls = 0;
            r = f.sample();
            f.accepted(r);
            require(src.calls == r.proposals+1, "one tape per proposal and one online tape");
            proposals += r.proposals;
            refinements += r.refinements;
        }
        printf("passes=%u proposals=%u refinements=%u\n", repeats, proposals, refinements);

        // A zero draw puts the acceptance probability just above the
        // largest representable coin. Its all-one prefix forces a tie.
        src.set(Source::force_refine, perturb_words);
        r = f.sample();
        f.accepted(r);
        require(r.proposals == 1 && r.refinements == 1 && src.calls == 2, "forced refinement");
        printf("forced refinements=%u\n", r.refinements);

        // Reusing consumed tapes: first for the proposal, then for the digits.
        src.set(Source::stale);
        f.rejected(f.sample(), exhausted, 1, "proposal tape reuse");
        src.set(Source::stale, online_words);
        f.rejected(f.sample(), exhausted, f.accepted_first, "online tape reuse");

        // Exhaustion is reported without another proposal.
        src.set(Source::zero, perturb_words);
        f.rejected(f.sample(), exhausted, 1, "proposal tape exhaustion");
        require(src.calls == 1, "exhaustion was retried");
        src.set(Source::zero, online_words);
        f.rejected(f.sample(), exhausted, f.accepted_first, "online tape exhaustion");

        // Missing tapes, before the first proposal and after acceptance.
        src.set(Source::deny, perturb_words);
        f.rejected(f.sample(), no_tape, 0, "missing proposal tape");
        src.set(Source::deny, online_words);
        f.rejected(f.sample(), no_tape, f.accepted_first, "missing online tape");

        // Every proposal rejected: stop at the cap with one tape per attempt.
        src.set(Source::reject, perturb_words);
        f.rejected(f.sample(), retry, max_proposals, "proposal cap");
        require(src.calls == max_proposals, "tapes at the proposal cap");

        // An invalid target is found by the device after an accepted proposal.
        src.set(Source::fresh);
        f.set_target(q);
        f.rejected(f.sample(), invalid_target, f.accepted_first, "invalid target");

        // Even a switch from SamplePre to TrapGen must reject a stale
        // prefix of the shared buffer, regardless of its unused suffix.
        src.set(Source::stale);
        r = f.sampler.trap_gen(f.key);
        require(r.error == cudaSuccess && r.status == exhausted, "online tape reused as key");
        src.set(Source::fresh);
        require(bool(f.sampler.trap_gen(f.key)), "regenerated key");
        f.a = download(f.key->a, D*N, s);

        // The endpoint remains usable after every failure above.
        f.set_target(1);
        f.accepted(f.sample());
        f.sampler.destroy();
        f.sampler.destroy();
        check(f.sampler.create(s, Source::tape, &src));
        f.accepted(f.sample());
        printf("checks passed\n");
    }
    check(cudaStreamSynchronize(s));
    check(cudaStreamDestroy(s));
}

int main(int argc, char **argv) {
    try {
        unsigned n = argc == 2 ? unsigned(std::stoul(argv[1])) : 3;
        require(n > 0, "positive repeat count required");
        run(n);
        return 0;
    } catch (const std::exception &e) {
        fprintf(stderr, "FAIL %s\n", e.what());
        return 1;
    }
}
