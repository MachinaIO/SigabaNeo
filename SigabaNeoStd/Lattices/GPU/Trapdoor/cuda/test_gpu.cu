// Device smoke test and independent coefficient/evaluation checks. PRNGs here
// supply repeatable test tapes only. The sampler API takes explicit random words.
#include "mp12.cu"
#include "arguments.cuh"
#include "test_vectors.cuh"
#include <algorithm>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <random>
#include <stdexcept>
#include <string>
#include <vector>

using namespace sigaba::mp12;

// This coefficient-level oracle covers the original one-tower circuit.
// test_sampler exercises the general double-CRT interface.
constexpr unsigned N = 1024;

static void require(bool test, const char *what) {
    if (!test) throw std::runtime_error(what);
}
static void check(cudaError_t err) {
    if (err != cudaSuccess) throw std::runtime_error(cudaGetErrorString(err));
}

struct Stream {
    cudaStream_t s;
    cudaEvent_t start, stop;
    Stream() {
        check(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
        check(cudaEventCreate(&start));
        check(cudaEventCreate(&stop));
    }
    void begin() { check(cudaEventRecord(start, s)); }
    void end() { check(cudaEventRecord(stop, s)); }
    float elapsed() const {
        check(cudaEventSynchronize(stop));
        float t;
        check(cudaEventElapsedTime(&t, start, stop));
        return t;
    }
    ~Stream() {
        cudaEventDestroy(stop);
        cudaEventDestroy(start);
        cudaStreamDestroy(s);
    }
};

template<class T> struct Buffer {
    T *host, *dev;
    size_t bytes;
    cudaStream_t s;
    Buffer(Stream &stream, size_t n) : bytes(n), s(stream.s) {
        check(cudaMallocHost(&host, bytes));
        check(cudaMallocAsync(&dev, bytes, s));
    }
    void upload() { check(cudaMemcpyAsync(dev, host, bytes, cudaMemcpyHostToDevice, s)); }
    void download() { check(cudaMemcpyAsync(host, dev, bytes, cudaMemcpyDeviceToHost, s)); }
    ~Buffer() {
        cudaFreeAsync(dev, s);
        cudaFreeHost(host);
    }
};

using Vec = std::vector<uint32_t>;
constexpr long double pi = 3.141592653589793238462643383279502884L;

struct PrefixCase {
    double lo, hi;
    unsigned bucket, prefix;
};

__global__ void prefix_kernel(const PrefixCase *rows, uint32_t *decisions, unsigned n) {
    unsigned i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) {
        auto r = rows[i];
        decisions[i] = sigaba::mp12::compare({0, r.bucket, r.prefix}, r.lo, r.hi);
    }
}

// Probe both sides of each cutoff and the extremal prefixes. The long-double
// approximation only selects inputs. Lean checks the actual binary64 words.
static void prefix_vectors() {
    constexpr unsigned last = (1u << 26) - 1;
    std::vector<PrefixCase> rows;
    auto add = [&](double lo, double hi, unsigned k) {
        long double t = ldexpl(expl(-pi * lo), 26+k);
        unsigned p = t > last ? last : unsigned(t);
        for (unsigned v : {0u, 1u, last, p ? p-1 : 0u, p, p < last ? p+1 : last})
            rows.push_back({lo, hi, k, v});
    };
    std::mt19937_64 gen(173);
    for (unsigned k = 0; k <= 16; ++k) {
        for (double x : {0., 0x1p-195, 0x1p-32, 0x1p-26, 0.1, 0.5, 1., 1.5,
                         2., 3.125, 5., 10., std::nextafter(64.,0.), 64., 65., 255.}) {
            add(x, x, k);
            add(x, x == 0 ? 0x1p-195 : std::nextafter(x, INFINITY), k);
        }
        for (unsigned j = 0; j < 12; ++j) {
            double x = (k+26) * std::generate_canonical<double,53>(gen) * 0.25;
            add(x, x + 0x1p-40, k);
        }
    }
    Stream stream;
    Buffer<PrefixCase> batch(stream, rows.size()*sizeof(PrefixCase));
    Buffer<uint32_t> decisions(stream, rows.size()*sizeof(uint32_t));
    std::copy(rows.begin(), rows.end(), batch.host);
    batch.upload();
    prefix_kernel<<<(rows.size()+127)/128, 128, 0, stream.s>>>(batch.dev, decisions.dev, rows.size());
    check(cudaGetLastError());
    decisions.download();
    stream.end();
    check(cudaEventSynchronize(stream.stop));
    auto word = [](double x) {
        unsigned long long bits;
        std::memcpy(&bits, &x, sizeof(bits));
        return bits;
    };
    for (size_t i = 0; i < rows.size(); ++i) {
        auto &r = rows[i];
        printf("%llu %llu %u %u %u\n", word(r.lo), word(r.hi), r.bucket, r.prefix, decisions.host[i]);
    }
}

static unsigned reverse(unsigned x) {
    unsigned y = 0;
    for (unsigned v = N; v > 1; v >>= 1, x >>= 1) y = 2*y + (x&1);
    return y;
}

static uint32_t mod(i128 x, int64_t p) { return uint32_t((x%p+p)%p); }

// A host DIT transform with explicit bit reversal and twist. Check every
// frequency, including the upper half, with different code from the DIF kernel.
template<class F>
static Vec transform(unsigned count, uint32_t p, F f) {
    uint64_t root = Modulus(N,p).psi;
    Vec powers(N, 1), out(N*count), a(N);
    for (unsigned k = 1; k < N; ++k) powers[k] = powers[k-1]*root%p;
    for (unsigned row = 0; row < count; ++row) {
        for (unsigned j = 0; j < N; ++j)
            a[reverse(j)] = uint64_t(mod(f(row*N+j), p))*powers[j]%p;
        for (unsigned step = 1; step < N; step *= 2)
            for (unsigned b = 0; b < N; b += 2*step)
                for (unsigned i = 0; i < step; ++i) {
                    uint32_t x = a[b+i];
                    uint32_t y = uint64_t(a[b+step+i])*powers[i*(N/step)]%p;
                    a[b+i] = (x+y)%p;
                    a[b+i+step] = (x+p-y)%p;
                }
        for (unsigned j = 0; j < N; ++j) out[row*N+reverse(j)] = a[j];
    }
    return out;
}

static uint32_t first(const uint64_t *t, unsigned n, uint32_t p) {
    if (p == 1) return 0;
    for (unsigned i = 0; i < n; ++i)
        if (t[i] < UINT64_MAX/p*p) return t[i]%p;
    throw std::runtime_error("unexpected exhausted reference draw");
}

// Check every word produced by roots_kernel, including the Shoup words
// whose least significant half the blocked transform does not read.
static void check_roots(const Parameters &cfg, const Key &key, unsigned limb, uint32_t p) {
    const uint64_t generator = Modulus(N,p).psi;
    const auto quotient = [p](uint64_t a) {
        return uint64_t((static_cast<unsigned __int128>(a) << 64) / p);
    };
    uint64_t w = 1;
    for (unsigned i = 0; i < 2*N; ++i) {
        if (i != N) {
            auto r = cfg.roots(&key,limb,i>N);
            unsigned k = i < N ? i : 2*N-i;
            require(r[k] == w && r[N+k] == quotient(w), "root or Shoup quotient");
        }
        w = w*generator%p;
    }
    auto inverse = cfg.roots(&key,limb,true);
    require(inverse[0] == 1 && inverse[N] == quotient(1), "inverse root zero");
    for (auto r : {cfg.roots(&key,limb,false),cfg.roots(&key,limb,true)})
        require(r[2*N] < p && (r[2*N]*N)%p == 1 && r[2*N+1] == quotient(r[2*N]),
                "transform scale or Shoup quotient");
}

static void check_key(const Parameters &cfg, const Key &key, const uint64_t *t) {
    require(*cfg.key_status(&key) == ok && *cfg.row_bound(&key) < (1ULL<<35), "key status / bound");
    Vec a = transform(cfg.sampling.columns, q, [&](unsigned i) { return first(t+i*cfg.sampling.public_trials, cfg.sampling.public_trials, q); });
    require(std::equal(a.begin(), a.end(), cfg.a(&key)), "public tape or twist");
    for (unsigned l = 0; l < 2; ++l) {
        uint32_t p = l ? aux : q;
        check_roots(cfg, key, l, p);
        auto b = transform(cfg.W*cfg.sampling.columns, p, [&](unsigned i) {
            return int(first(t+cfg.sampling.public_trials*cfg.sampling.columns*N+i*cfg.sampling.secret_trials, cfg.sampling.secret_trials, 2*cfg.sampling.radius+1))-int(cfg.sampling.radius);
        });
        require(std::equal(b.begin(), b.end(), cfg.t(&key, l)), "secret tape or twist");
        for (unsigned k = 0; k < N; ++k) {
            uint32_t g = 1;
            for (unsigned j = 0; j < cfg.W; ++j) {
                unsigned col = (k+7*j)%cfg.W;
                i128 u = g, c = j == col;
                for (unsigned i = 0; i < cfg.sampling.columns; ++i) {
                    u -= i128(a[i*N+k])*b[(j*cfg.sampling.columns+i)*N+k];
                    c += i128(b[(j*cfg.sampling.columns+i)*N+N-1-k])*b[(col*cfg.sampling.columns+i)*N+k];
                }
                if (!l) require(mod(u, q) == cfg.a(&key)[(cfg.sampling.columns+j)*N+k], "G - A T");
                require(mod(c, p) == cfg.gram(&key, l)[(j*cfg.W+col)*N+k], "adjoint Gram");
                g = uint64_t(g)*cfg.base%q;
            }
        }
    }
}

// An independent long-double inverse test of the prefix. A prefix tie
// triggers the same three extra words but evaluates exp directly on the host.
template<class Next>
static bool trial(uint64_t word, uint64_t extension, uint64_t h, long double center,
                  long double width, Next next, int64_t &value) {
    if (!(word & 65535)) return false;
    unsigned b = __builtin_ctzll(word);
    int64_t offset = b*h + ((h > 1u<<21 ? extension : word >> 17) % h);
    value = int64_t(floorl(center)) + (word & 65536 ? 1+offset : -offset);
    long double x = (value-center)/width;
    long double t = ldexpl(expl(-pi*x*x), int(b)+26);
    long double v = word >> 38;
    if (v+1 < t) return true;
    if (v >= t) return false;
    long double a = next() >> 26;
    next();
    next();
    return v + ldexpl(a, -38) < t;
}

static void check_white(const Parameters &cfg, const Proposal &draw, const uint64_t *t) {
    for (unsigned i = 0; i < cfg.D*N; i += white_per_warp) {
        auto extra = t+32*cfg.sampling.white_rounds*cfg.proposal_words;
        auto end = extra+3*cfg.sampling.white_ties;
        unsigned used = 0;
        for (unsigned j = 0; j < 32*cfg.sampling.white_rounds && used < white_per_warp; ++j) {
            auto a = t + (j/32)*32*cfg.proposal_words + j%32;
            int64_t x;
            if (trial(a[0], cfg.proposal_words == 2 ? a[32] : 0, cfg.S/2, 0, cfg.S,
                      [&] { require(extra < end, "prefix ties"); return *extra++; }, x)) {
                require(cfg.p(&draw)[i+used] == x, "spherical proposal");
                ++used;
            }
        }
        require(used == white_per_warp, "white tape");
        t += 32*cfg.sampling.white_rounds*cfg.proposal_words+3*cfg.sampling.white_ties;
    }
}

static void check_digits(const Parameters &cfg, const Proposal &draw, const Output &out, const uint64_t *t,
                         const uint64_t *target) {
    for (unsigned k = 0; k < N; ++k) {
        auto words = t+k;
        unsigned pos = 0;
        auto take = [&] {
            require(pos < cfg.gadget_words, "reference tape exhaustion");
            return words[N*pos++];
        };
        auto sample = [&](uint64_t h, long double mu, long double width) {
            for (;;) {
                uint64_t a = take();
                int64_t z;
                if (trial(a, h > 1u<<21 ? take() : 0, h, mu, width, take, z)) return z;
            }
        };
        auto output = [&](unsigned j) {
            return cfg.x(&out)[(cfg.sampling.columns+j)*N+k] - cfg.p(&draw)[(cfg.sampling.columns+j)*N+k];
        };
        i128 v = i128(target[k])-cfg.ap(&draw)[k];
        uint64_t g = 1;
        for (unsigned j = 0; j < cfg.W; ++j) {
            if (j >= cfg.towers[0].K) {
                int64_t y = sample(cfg.G/2, 0, cfg.G);
                require(output(j) == y, "extra digit");
                v -= i128(y)*g;
            }
            g = g*cfg.base%q;
        }
        v = mod(v,q);
        i128 h = v + i128(q)*sample(cfg.towers[0].lift_bucket, -static_cast<long double>(v)/q,
                                   cfg.G*sqrtl(cfg.towers[0].lift_norm)/q);
        auto power = [&](unsigned j) { uint64_t v = 1; while (j--) v *= cfg.base; return v; };
        auto norm = [&](unsigned j) { uint64_t v = 1; while (j--) v = v*cfg.base*cfg.base+1; return v; };
        for (unsigned j = cfg.towers[0].K-1; j; --j) {
            uint64_t s = norm(j);
            int64_t y = sample(cfg.digit_half, static_cast<long double>(h*power(j))/s,
                               cfg.G*sqrtl(static_cast<long double>(norm(j-1))/s));
            require(output(j) == y, "conditioned digit");
            h -= i128(y)*power(j);
        }
        require(h == output(0), "residual lift");
    }
}

static void check_result(const Parameters &cfg, const Key &key, const Proposal &draw, const Output &out,
                         const uint64_t *target) {
    require(*cfg.draw_status(&draw) == ok && *cfg.out_status(&out) == ok, "sample status");
    auto u = transform(1, q, [&](unsigned i) { return target[i]; });
    auto ap = transform(1, q, [&](unsigned i) { return cfg.ap(&draw)[i]; });
    for (unsigned l = 0; l < 2; ++l) {
        uint32_t p = l ? aux : q;
        auto x = transform(cfg.D, p, [&](unsigned i) { return cfg.x(&out)[i]; });
        auto y = transform(cfg.D, p, [&](unsigned i) { return cfg.p(&draw)[i]; });
        auto v = transform(cfg.W, p, [&](unsigned i) { return cfg.v(&draw)[i]; });
        auto t = cfg.t(&key, l);
        for (unsigned k = 0; k < N; ++k) {
            for (unsigned j = 0; j < cfg.W; ++j) {
                i128 z = y[(cfg.sampling.columns+j)*N+k];
                for (unsigned i = 0; i < cfg.sampling.columns; ++i)
                    z += i128(t[(j*cfg.sampling.columns+i)*N+N-1-k])*y[i*N+k];
                require(mod(z,p) == v[j*N+k], "X* p");
            }
            for (unsigned i = 0; i < cfg.sampling.columns; ++i) {
                i128 z = y[i*N+k];
                for (unsigned j = 0; j < cfg.W; ++j)
                    z += i128(t[(j*cfg.sampling.columns+i)*N+k])*(i128(x[(cfg.sampling.columns+j)*N+k])-y[(cfg.sampling.columns+j)*N+k]);
                require(mod(z,p) == x[i*N+k], "integer top correction");
            }
            if (!l) {
                i128 ax = 0, ay = 0;
                for (unsigned i = 0; i < cfg.D; ++i) {
                    ax += i128(cfg.a(&key)[i*N+k])*x[i*N+k];
                    ay += i128(cfg.a(&key)[i*N+k])*y[i*N+k];
                }
                require(mod(ay,q) == ap[k], "A p");
                require(mod(ax,q) == u[k], "A x = u");
            }
        }
    }
}

static void run(const Parameters &cfg, unsigned repeats) {
    Stream stream;
    auto s = stream.s;
    Buffer<Key> key(stream, cfg.key_bytes());
    Buffer<Proposal> draw(stream, cfg.proposal_bytes());
    Buffer<Output> out(stream, cfg.output_bytes());
    Buffer<Work> work(stream, cfg.work_bytes());
    Buffer<uint64_t> target(stream,cfg.target_bytes());
    Buffer<uint32_t> status(stream, sizeof(uint32_t));
    Buffer<uint64_t> tape(stream, 8*std::max({cfg.key_words, cfg.perturb_words, cfg.online_words}));
    std::mt19937_64 random(795271);
    auto read = [&](uint32_t *src) {
        check(cudaMemcpyAsync(status.host, src, sizeof(uint32_t), cudaMemcpyDeviceToHost, s));
        stream.end();
        stream.elapsed();
        return *status.host;
    };
    auto upload = [&](size_t n) {
        stream.begin();
        check(cudaMemcpyAsync(tape.dev, tape.host, n*8, cudaMemcpyHostToDevice, s));
        stream.end();
        return stream.elapsed();
    };
    auto fill = [&](size_t n) { std::generate_n(tape.host, n, [&] { return random(); }); };
    printf("base=%u digits=%u prefix=%u G=%llu S=%llu key=%zu work=%zu tape=%zu/%zu/%zu\n",
           cfg.base, cfg.W, cfg.towers[0].K, (unsigned long long)cfg.G, (unsigned long long)cfg.S, cfg.key_bytes(), cfg.work_bytes(),
           cfg.key_words*8, cfg.perturb_words*8, cfg.online_words*8);
    fill(cfg.key_words);
    // Hit the second trial in both blocks.
    tape.host[0] = tape.host[cfg.sampling.public_trials*cfg.sampling.columns*N] = UINT64_MAX;
    float key_copy = upload(cfg.key_words);
    stream.begin();
    check(prepare(cfg, key.dev,tape.dev,s));
    stream.end();
    float key_time = stream.elapsed();
    key.download();
    require(read(cfg.key_status(key.dev)) == ok, "prepare");
    check_key(cfg, *key.host,tape.host);
    DeviceVectors vectors(cfg);
    vectors.key(cfg.a(key.host));
    printf("key_ms=%.4f key_copy_ms=%.4f norm_bound=%llu\n",
           key_time,key_copy,(unsigned long long)*cfg.row_bound(key.host));
    unsigned attempts = 0, refinements = 0;
    float offline = 0, online = 0, upload_off = 0, upload_on = 0;
    for (unsigned i = 0; i < repeats; ++i) {
        for (unsigned j = 0; j < N; ++j) target.host[j] = random()%q;
        target.host[0] = 0;
        target.host[1] = q-1;
        target.upload();
        for (unsigned j = 0;; ++j) {
            require(j < cfg.sampling.proposals, "proposal cap");
            fill(cfg.perturb_words);
            ++attempts;
            upload_off += upload(cfg.perturb_words);
            stream.begin();
            check(propose(cfg, key.dev,draw.dev,work.dev,tape.dev,s));
            stream.end();
            offline += stream.elapsed();
            uint32_t st = read(cfg.draw_status(draw.dev));
            for (unsigned round = 1; st == refine; ++round) {
                ++refinements;
                check(refine_once(cfg, key.dev,draw.dev,work.dev,round,s));
                st = read(cfg.draw_status(draw.dev));
            }
            if (st == retry) continue;
            require(st == ok, "proposal tape");
            break;
        }
        draw.download();
        read(cfg.draw_status(draw.dev));
        if (i == 0) {
            check_white(cfg, *draw.host,tape.host);
            // Move only the comparison coin between the first two enclosures.
            // This forces the rare refinement path on the same spherical draw.
            long double delta = 0;
            for (unsigned i = 0; i < cfg.W*N; ++i) {
                i128 z = cfg.v(draw.host)[i];
                long double a = ldexpl(static_cast<long double>(z),-40-int(cfg.scale));
                delta += a*a;
            }
            long double ratio = ldexpl(*cfg.row_bound(key.host),-36);
            long double prob = expl(-pi*delta*(1+ratio));
            uint64_t saved = tape.host[cfg.white_words];
            tape.host[cfg.white_words] = uint64_t(ldexpl(prob,64));
            upload(cfg.perturb_words);
            check(propose(cfg, key.dev,draw.dev,work.dev,tape.dev,s));
            require(read(cfg.draw_status(draw.dev)) == refine, "force refinement");
            // Refinement must use the saved coin, even after the caller refills the tape.
            check(cudaMemsetAsync(tape.dev, 255, cfg.perturb_words*8, s));
            check(refine_once(cfg, key.dev,draw.dev,work.dev,1,s));
            require(read(cfg.draw_status(draw.dev)) == ok, "resolve refinement");
            tape.host[cfg.white_words] = saved;
        }
        fill(cfg.online_words);
        upload_on += upload(cfg.online_words);
        stream.begin();
        check(finish(cfg, key.dev,draw.dev,work.dev,target.dev,tape.dev,out.dev,s));
        stream.end();
        online += stream.elapsed();
        out.download();
        read(cfg.out_status(out.dev));
        require(*cfg.out_status(out.host) == ok, "unexpected online failure");
        check_digits(cfg, *draw.host,*out.host,tape.host,target.host);
        check_result(cfg, *key.host,*draw.host,*out.host,target.host);
        vectors.reply(target.host,cfg.x(out.host));
    }
    printf("passes=%u proposals=%u refinements=%u offline_ms=%.4f online_ms=%.4f "
           "proposal_copy_ms=%.4f online_copy_ms=%.4f\n",
           repeats,attempts,refinements,offline/repeats,online/repeats,
           upload_off/repeats,upload_on/repeats);
    // Exhaustion must be observable. No partial preimage may escape.
    auto bad_online = [&](uint32_t expected) {
        check(finish(cfg, key.dev,draw.dev,work.dev,target.dev,tape.dev,out.dev,s));
        out.download();
        require(read(cfg.out_status(out.dev)) == expected, "bad input status");
        for (unsigned i = 0; i < cfg.D*N; ++i) require(!cfg.x(out.host)[i], "failed output");
    };
    target.host[0] = q;
    target.upload();
    bad_online(invalid_target);
    target.host[0] = 0;
    target.upload();
    check(cudaMemsetAsync(tape.dev,0,cfg.online_words*8,s));
    bad_online(exhausted);
    check(cudaMemsetAsync(tape.dev,0,cfg.perturb_words*8,s));
    check(propose(cfg, key.dev,draw.dev,work.dev,tape.dev,s));
    require(read(cfg.draw_status(draw.dev)) == exhausted, "white tape exhaustion");
    check(cudaMemsetAsync(tape.dev,255,cfg.sampling.public_trials*8,s));
    check(prepare(cfg, key.dev,tape.dev,s));
    require(read(cfg.key_status(key.dev)) == exhausted, "key tape exhaustion");
    // With T = 0 and p_bottom[0] = -S/4 the first three terms are
    // 2^-40, 2^-76 and 2^-112. Put the coin strictly between the two
    // refined thresholds. This exercises another round on the same data.
    std::fill_n(tape.host, cfg.key_words, uint64_t(cfg.sampling.radius));
    upload(cfg.key_words);
    check(prepare(cfg, key.dev, tape.dev, s));
    require(read(cfg.key_status(key.dev)) == ok, "identity Gram key");
    std::fill_n(tape.host, cfg.perturb_words, 0);
    const unsigned per = cfg.white_offset(1);
    for (unsigned warp = 0; warp < cfg.D*N/white_per_warp; ++warp)
        for (unsigned j = 0; j < white_per_warp; ++j)
            tape.host[warp*per+(j/32)*32*cfg.proposal_words+j%32] = 1;
    auto single = tape.host + (cfg.sampling.columns*N/white_per_warp)*per;
    if (cfg.proposal_words == 1) single[0] |= (cfg.S/4) << 17;
    else single[32] = cfg.S/4;
    Fixed exponent{};
    for (unsigned e : {40u, 76u, 114u})
        exponent.x[(224-e)/32] |= 1u << ((224-e)%32);
    auto c = cutoff(exponent, 0);
    for (unsigned j = 0; j < 3; ++j)
        tape.host[cfg.white_words+j] = (uint64_t(c.x[5-2*j]) << 32) | c.x[4-2*j];
    upload(cfg.perturb_words);
    check(propose(cfg, key.dev, draw.dev, work.dev, tape.dev, s));
    require(read(cfg.draw_status(draw.dev)) == refine, "identity Gram initial tie");
    check(cudaMemsetAsync(tape.dev, 255, cfg.perturb_words*8, s));
    check(refine_once(cfg, key.dev, draw.dev, work.dev, 1, s));
    require(read(cfg.draw_status(draw.dev)) == refine, "first refinement still tied");
    check(refine_once(cfg, key.dev, draw.dev, work.dev, 2, s));
    require(read(cfg.draw_status(draw.dev)) == retry, "second refinement resolves tie");
    printf("checks passed\n");
}

int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::strcmp(argv[1], "--prefix") == 0) {
            prefix_vectors();
            return 0;
        }
        if (argc != 4) throw std::invalid_argument("expected COUNT BASE DIGITS");
        Parameters cfg(argument(argv[2]), argument(argv[3]),N,{q});
        unsigned n = argument(argv[1]);
        run(cfg, n);
        return 0;
    } catch (const std::exception &e) {
        fprintf(stderr,"FAIL %s\n",e.what());
        return 1;
    }
}
