// Device test of the host sampling endpoint in sampler.cuh. The PRNG supplies
// repeatable test tapes only. The endpoint itself takes explicit tapes.
#include "mp12.cu"
#include "arguments.cuh"
#include "test_vectors.cuh"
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
    enum Mode { fresh, deny, stale, zero, ones, secret_ones, reject, force_refine };
    cudaStream_t s;
    uint64_t *host, *dev;
    std::mt19937_64 random{795271};
    Mode mode = fresh;
    size_t only = 0;                 // tape size the mode applies to, 0 for all
    unsigned calls = 0;

    const Parameters &cfg;
    explicit Source(cudaStream_t stream, const Parameters &params) : s(stream), cfg(params) {
        size_t bytes = std::max({cfg.key_words, cfg.perturb_words, cfg.online_words})*8;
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
        if (m == secret_ones) {
            size_t prefix = size_t(cfg.sampling.public_trials)*cfg.sampling.columns*cfg.P*cfg.N;
            check(cudaMemsetAsync(dev, 0, prefix*8, s));
            check(cudaMemsetAsync(dev+prefix, 255, (words-prefix)*8, s));
            return dev;
        }
        if (m == force_refine) {
            // Bucket zero, left side, zero offset. The perturbation is zero.
            std::fill_n(host, cfg.white_words, 0);
            for (size_t warp = 0; warp < (cfg.coords()+white_per_warp-1)/white_per_warp; ++warp) {
                auto *r = host + cfg.white_offset(warp);
                for (unsigned j = 0; j < white_per_warp; ++j)
                    r[(j/32)*32*cfg.proposal_words + j%32] = 1;
            }
            std::fill_n(host+cfg.white_words, 3, UINT64_MAX);
            --host[cfg.white_words+2];             // The last coin below the saturated cutoff.
        } else std::generate_n(host, words, [&] { return random(); });
        // All ones in the comparison coin exceed every acceptance bound.
        if (m == reject) std::fill_n(host+cfg.white_words, 3, UINT64_MAX);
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

static unsigned reverse(unsigned x, unsigned N) {
    unsigned y = 0;
    for (unsigned v = N; v > 1; v >>= 1, x >>= 1) y = 2*y + (x&1);
    return y;
}

// Independent twisted DIT transform over each public prime.
template<class F> static std::vector<uint64_t> transform(unsigned N, const Modulus &mod, unsigned count, F f) {
    uint64_t q = mod.p;
    std::vector<uint64_t> powers(N, 1), out(size_t(N)*count), a(N);
    for (unsigned k = 1; k < N; ++k) powers[k] = u128(powers[k-1])*mod.psi%q;
    for (unsigned row = 0; row < count; ++row) {
        for (unsigned j = 0; j < N; ++j) {
            i128 v = i128(f(row*N+j))%i128(q);
            uint64_t x = v < 0 ? q+v : v;
            a[reverse(j,N)] = u128(x)*powers[j]%q;
        }
        for (unsigned step = 1; step < N; step *= 2)
            for (unsigned b = 0; b < N; b += 2*step)
                for (unsigned i = 0; i < step; ++i) {
                    uint64_t x = a[b+i];
                    uint64_t y = u128(a[b+step+i])*powers[i*(N/step)]%q;
                    a[b+i] = (u128(x)+y)%q;
                    a[b+i+step] = (u128(x)+q-y)%q;
                }
        for (unsigned j = 0; j < N; ++j) out[row*N+reverse(j,N)] = a[j];
    }
    return out;
}

struct Fixture {
    cudaStream_t s;
    Source source;
    Sampler sampler;
    DeviceVectors vectors;
    Key *key;
    Output *out;
    uint64_t *target;
    std::vector<uint64_t> a, u;      // public row and target on the host
    static constexpr unsigned accepted_first = UINT32_MAX;

    const Parameters &cfg;
    explicit Fixture(cudaStream_t stream, const Parameters &params) : s(stream), source(stream, params), sampler(params), vectors(params), cfg(params) {
        check(sampler.create(s, Source::tape, &source));
        check(cudaMallocAsync(&key, cfg.key_bytes(), s));
        check(cudaMallocAsync(&out, cfg.output_bytes(), s));
        check(cudaMallocAsync(&target, cfg.target_bytes(), s));
    }
    ~Fixture() {
        cudaFreeAsync(target, s);
        cudaFreeAsync(out, s);
        cudaFreeAsync(key, s);
    }
    void set_target(uint64_t first) {
        u.resize(size_t(cfg.P)*cfg.N);
        for (const auto &tower : cfg.towers)
            for (unsigned j = 0; j < cfg.N; ++j)
                u[tower.index*cfg.N+j] = source.random()%tower.mod.p;
        u[0] = first;
        check(cudaMemcpyAsync(target, u.data(), cfg.target_bytes(), cudaMemcpyHostToDevice, s));
        check(cudaStreamSynchronize(s));
    }
    // A used tape must read back as the pattern that every kernel rejects.
    void burned(size_t words) {
        for (uint64_t x : download(source.dev, words, s)) require(x == UINT64_MAX, "tape not consumed");
    }
    void accepted(const Result &r) {
        require(bool(r), "sample_pre");
        burned(std::max(cfg.perturb_words, cfg.online_words));
        auto x = download(cfg.x(out), cfg.coords(), s);
        require(download(cfg.out_status(out), 1, s)[0] == ok, "output status");
        vectors.reply(u.data(),x.data());
        unsigned N = cfg.N;
        for (const auto &t : cfg.towers) {
            auto hx = transform(N,t.mod,cfg.D,[&](unsigned i) { return x[i]; });
            auto hu = transform(N,t.mod,1,[&](unsigned i) { return u[t.index*N+i]; });
            for (unsigned k = 0; k < N; ++k) {
                uint64_t sum = 0;
                for (unsigned i = 0; i < cfg.D; ++i)
                    sum = (sum+u128(a[(size_t(i)*cfg.P+t.index)*N+k])*hx[i*N+k])%t.mod.p;
                require(sum == hu[k], "A x = u in public CRT tower");
            }
        }
    }
    // `accepted_first` is for failures after the proposal loop. An honest
    // rejection may precede the accepted proposal there.
    void rejected(const Result &r, uint32_t status, unsigned proposals, const char *what) {
        require(r.error == cudaSuccess && !r && r.status == status, what);
        require(proposals == accepted_first ? r.proposals >= 1 && source.calls == r.proposals+1
                                            : r.proposals == proposals, what);
        require(download(cfg.out_status(out), 1, s)[0] != ok, "failed output status");
        for (int64_t z : download(cfg.x(out), cfg.coords(), s)) require(!z, "failed output");
    }
    Result sample() { return sampler.sample_pre(key, target, out); }
};

static void run(const Parameters &cfg, unsigned repeats) {
    cudaStream_t s;
    check(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
    {
        Fixture f(s, cfg);
        uint64_t q = cfg.towers.front().mod.p;
        auto &src = f.source;
        printf("base=%u digits=%u tape=%zu/%zu/%zu\n", cfg.base, cfg.W,
               cfg.key_words*8, cfg.perturb_words*8, cfg.online_words*8);

        // Invalid arguments and a missing key tape.
        require(f.sampler.create(s, Source::tape, &src) == cudaErrorInvalidValue, "double create");
        require(f.sampler.trap_gen(nullptr).error == cudaErrorInvalidValue, "null key");
        require(f.sampler.sample_pre(f.key, nullptr, f.out).error == cudaErrorInvalidValue,
                "null target");
        require(Sampler(cfg).trap_gen(f.key).error == cudaErrorInvalidValue, "uncreated sampler");
        src.set(Source::deny);
        Result r = f.sampler.trap_gen(f.key);
        require(!r && r.status == no_tape, "missing key tape");
        require(download(cfg.key_status(f.key), 1, s)[0] != ok, "missing key tape leaves a key");

        // An exhausted key tape is reported, and the key refuses to sample.
        f.set_target(0);
        src.set(Source::ones, cfg.key_words);
        r = f.sampler.trap_gen(f.key);
        require(r.error == cudaSuccess && r.status == exhausted, "key tape exhaustion");
        f.rejected(f.sample(), exhausted, 1, "sampling with a failed key");

        // Separate the secret tail from the public draws. For radius zero
        // the only output is zero and no secret tape can be exhausted.
        src.set(Source::secret_ones, cfg.key_words);
        r = f.sampler.trap_gen(f.key);
        require(r.error == cudaSuccess && r.status == (cfg.sampling.radius ? exhausted : ok),
                "all-one secret tape");

        // TrapGen. A second use of its tape must fail.
        src.set(Source::fresh);
        r = f.sampler.trap_gen(f.key);
        require(bool(r) && src.calls == 1, "trap_gen");
        f.burned(cfg.key_words);
        f.a = download(cfg.a(f.key), cfg.P*cfg.coords(), s);
        f.vectors.key(f.a.data());
        Key *other;
        check(cudaMallocAsync(&other, cfg.key_bytes(), s));
        src.set(Source::stale);
        r = f.sampler.trap_gen(other);
        require(r.error == cudaSuccess && r.status == exhausted, "key tape reuse");
        check(cudaFreeAsync(other, s));

        // SamplePre with the proposal loop inside the endpoint.
        src.set(Source::fresh);
        unsigned long long proposals = 0, refinements = 0;
        for (unsigned i = 0; i < repeats; ++i) {
            f.set_target(i ? src.random()%q : q-1);
            src.calls = 0;
            r = f.sample();
            f.accepted(r);
            require(src.calls == r.proposals+1, "one tape per proposal and one online tape");
            proposals += r.proposals;
            refinements += r.refinements;
        }
        printf("passes=%u proposals=%llu refinements=%llu\n", repeats, proposals, refinements);

        // A zero draw puts the acceptance probability just above the
        // largest representable coin. Its all-one prefix forces a tie.
        src.set(Source::force_refine, cfg.perturb_words);
        r = f.sample();
        f.accepted(r);
        require(r.proposals == 1 && r.refinements == 1 && src.calls == 2, "forced refinement");
        printf("forced refinements=%lu\n", r.refinements);

        // Reusing consumed tapes: first for the proposal, then for the digits.
        src.set(Source::stale);
        f.rejected(f.sample(), exhausted, 1, "proposal tape reuse");
        src.set(Source::stale, cfg.online_words);
        f.rejected(f.sample(), exhausted, f.accepted_first, "online tape reuse");

        // Exhaustion is reported without another proposal.
        src.set(Source::zero, cfg.perturb_words);
        f.rejected(f.sample(), exhausted, 1, "proposal tape exhaustion");
        require(src.calls == 1, "exhaustion was retried");
        src.set(Source::zero, cfg.online_words);
        f.rejected(f.sample(), exhausted, f.accepted_first, "online tape exhaustion");

        // Missing tapes, before the first proposal and after acceptance.
        src.set(Source::deny, cfg.perturb_words);
        f.rejected(f.sample(), no_tape, 0, "missing proposal tape");
        src.set(Source::deny, cfg.online_words);
        f.rejected(f.sample(), no_tape, f.accepted_first, "missing online tape");

        // Every proposal rejected: stop at the cap with one tape per attempt.
        src.set(Source::reject, cfg.perturb_words);
        f.rejected(f.sample(), retry, cfg.sampling.proposals, "proposal cap");
        require(src.calls == cfg.sampling.proposals, "tapes at the proposal cap");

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
        f.a = download(cfg.a(f.key), cfg.P*cfg.coords(), s);
        f.vectors.key(f.a.data());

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
        auto cfg = parameters(argc,argv);
        unsigned n = argument(argv[1]);
        run(cfg, n);
        return 0;
    } catch (const std::exception &e) {
        fprintf(stderr, "FAIL %s\n", e.what());
        return 1;
    }
}
