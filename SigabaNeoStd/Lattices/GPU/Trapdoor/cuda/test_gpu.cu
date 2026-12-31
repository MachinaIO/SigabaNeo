// Device smoke test and independent coefficient/evaluation checks. PRNGs here
// supply repeatable test tapes only. The sampler API takes explicit random words.
#include "mp12.cu"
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
    Buffer(Stream &stream, size_t n = 1) : bytes(n*sizeof(T)), s(stream.s) {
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
    Buffer<PrefixCase> batch(stream, rows.size());
    Buffer<uint32_t> decisions(stream, rows.size());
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
    uint64_t root = p == q ? 1340477990 : 1154101769;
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
    for (unsigned i = 0; i < n; ++i)
        if (t[i] < UINT64_MAX/p*p) return t[i]%p;
    throw std::runtime_error("unexpected exhausted reference draw");
}

// Check every word produced by roots_kernel, including the Shoup words
// whose least significant half the blocked transform does not read.
static void check_roots(const Key &key, unsigned limb, uint32_t p) {
    const uint64_t generator = limb ? 1154101769 : 1340477990;
    const auto quotient = [p](uint64_t a) {
        return uint64_t((static_cast<unsigned __int128>(a) << 64) / p);
    };
    uint64_t w = 1;
    for (unsigned i = 0; i < 2*N; ++i) {
        if (i != N) {
            const auto &r = key.roots[limb][i > N];
            unsigned k = i < N ? i : 2*N-i;
            require(r.powers[k] == w && r.shoup[k] == quotient(w), "root or Shoup quotient");
        }
        w = w*generator%p;
    }
    const auto &inverse = key.roots[limb][1];
    require(inverse.powers[0] == 1 && inverse.shoup[0] == quotient(1), "inverse root zero");
    for (const auto &r : key.roots[limb])
        require(r.inv < p && (r.inv*N)%p == 1 && r.inv_shoup == quotient(r.inv),
                "transform scale or Shoup quotient");
}

static void check_key(const Key &key, const uint64_t *t) {
    require(key.status == ok && key.row_bound < (1ULL<<35), "key status / bound");
    Vec a = transform(M, q, [&](unsigned i) { return first(t+i*ta, ta, q); });
    require(std::equal(a.begin(), a.end(), key.a), "public tape or twist");
    for (unsigned l = 0; l < 2; ++l) {
        uint32_t p = l ? aux : q;
        check_roots(key, l, p);
        auto b = transform(W*M, p, [&](unsigned i) {
            return int(first(t+ta*M*N+i*tt, tt, 2*eta+1))-int(eta);
        });
        require(std::equal(b.begin(), b.end(), key.t[l]), "secret tape or twist");
        for (unsigned k = 0; k < N; ++k) {
            uint32_t g = 1;
            for (unsigned j = 0; j < W; ++j) {
                unsigned col = (k+7*j)%W;
                i128 u = g, c = j == col;
                for (unsigned i = 0; i < M; ++i) {
                    u -= i128(a[i*N+k])*b[(j*M+i)*N+k];
                    c += i128(b[(j*M+i)*N+N-1-k])*b[(col*M+i)*N+k];
                }
                if (!l) require(mod(u, q) == key.a[(M+j)*N+k], "G - A T");
                require(mod(c, p) == key.gram[l][(j*W+col)*N+k], "adjoint Gram");
                g = uint64_t(g)*base%q;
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

static void check_white(const Proposal &draw, const uint64_t *t) {
    for (unsigned i = 0; i < D*N; i += white_per_warp) {
        auto extra = t+32*white_rounds*proposal_words;
        auto end = extra+3*tie_slots;
        unsigned used = 0;
        for (unsigned j = 0; j < 32*white_rounds && used < white_per_warp; ++j) {
            auto a = t + (j/32)*32*proposal_words + j%32;
            int64_t x;
            if (trial(a[0], proposal_words == 2 ? a[32] : 0, S/2, 0, S,
                      [&] { require(extra < end, "prefix ties"); return *extra++; }, x)) {
                require(draw.p[i+used] == x, "spherical proposal");
                ++used;
            }
        }
        require(used == white_per_warp, "white tape");
        t += 32*white_rounds*proposal_words+3*tie_slots;
    }
}

static void check_digits(const Proposal &draw, const Output &out, const uint64_t *t,
                         const uint32_t *target) {
    for (unsigned k = 0; k < N; ++k) {
        auto words = t+k;
        unsigned pos = 0;
        auto take = [&] {
            require(pos < gadget_words, "reference tape exhaustion");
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
            return out.x[(M+j)*N+k] - draw.p[(M+j)*N+k];
        };
        i128 v = i128(target[k])-draw.ap[k];
        uint64_t g = 1;
        for (unsigned j = 0; j < W; ++j) {
            if (j >= K) {
                int64_t y = sample(G/2, 0, G);
                require(output(j) == y, "extra digit");
                v -= i128(y)*g;
            }
            g = g*base%q;
        }
        v = mod(v,q);
        i128 h = v + i128(q)*sample(lift_bucket, -static_cast<long double>(v)/q,
                                   G*sqrtl(lift_norm)/q);
        for (unsigned j = K-1; j; --j) {
            uint64_t s = norm_at(j);
            int64_t y = sample(digit_half, static_cast<long double>(h*radix_power(j))/s,
                               G*sqrtl(static_cast<long double>(norm_at(j-1))/s));
            require(output(j) == y, "conditioned digit");
            h -= i128(y)*radix_power(j);
        }
        require(h == output(0), "residual lift");
    }
}

static void check_result(const Key &key, const Proposal &draw, const Output &out,
                         const uint32_t *target) {
    require(draw.status == ok && out.status == ok, "sample status");
    auto u = transform(1, q, [&](unsigned i) { return target[i]; });
    auto ap = transform(1, q, [&](unsigned i) { return draw.ap[i]; });
    for (unsigned l = 0; l < 2; ++l) {
        uint32_t p = l ? aux : q;
        auto x = transform(D, p, [&](unsigned i) { return out.x[i]; });
        auto y = transform(D, p, [&](unsigned i) { return draw.p[i]; });
        auto v = transform(W, p, [&](unsigned i) { return draw.v[i]; });
        auto &t = key.t[l];
        for (unsigned k = 0; k < N; ++k) {
            for (unsigned j = 0; j < W; ++j) {
                i128 z = y[(M+j)*N+k];
                for (unsigned i = 0; i < M; ++i)
                    z += i128(t[(j*M+i)*N+N-1-k])*y[i*N+k];
                require(mod(z,p) == v[j*N+k], "X* p");
            }
            for (unsigned i = 0; i < M; ++i) {
                i128 z = y[i*N+k];
                for (unsigned j = 0; j < W; ++j)
                    z += i128(t[(j*M+i)*N+k])*(i128(x[(M+j)*N+k])-y[(M+j)*N+k]);
                require(mod(z,p) == x[i*N+k], "integer top correction");
            }
            if (!l) {
                i128 ax = 0, ay = 0;
                for (unsigned i = 0; i < D; ++i) {
                    ax += i128(key.a[i*N+k])*x[i*N+k];
                    ay += i128(key.a[i*N+k])*y[i*N+k];
                }
                require(mod(ay,q) == ap[k], "A p");
                require(mod(ax,q) == u[k], "A x = u");
            }
        }
    }
}

static void run(unsigned repeats) {
    Stream stream;
    auto s = stream.s;
    Buffer<Key> key(stream);
    Buffer<Proposal> draw(stream);
    Buffer<Output> out(stream);
    Buffer<Work> work(stream);
    Buffer<uint32_t> target(stream,N), status(stream);
    Buffer<uint64_t> tape(stream, std::max({key_words, perturb_words, online_words}));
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
           base, W, K, (unsigned long long)G, (unsigned long long)S, sizeof(Key), sizeof(Work),
           key_words*8, perturb_words*8, online_words*8);
    fill(key_words);
    // Hit the second trial in both blocks.
    tape.host[0] = tape.host[ta*M*N] = UINT64_MAX;
    float key_copy = upload(key_words);
    stream.begin();
    check(prepare(key.dev,tape.dev,s));
    stream.end();
    float key_time = stream.elapsed();
    key.download();
    require(read(&key.dev->status) == ok, "prepare");
    check_key(*key.host,tape.host);
    printf("key_ms=%.4f key_copy_ms=%.4f norm_bound=%llu\n",
           key_time,key_copy,(unsigned long long)key.host->row_bound);
    unsigned attempts = 0, refinements = 0;
    float offline = 0, online = 0, upload_off = 0, upload_on = 0;
    for (unsigned i = 0; i < repeats; ++i) {
        for (unsigned j = 0; j < N; ++j) target.host[j] = random()%q;
        target.host[0] = 0;
        target.host[1] = q-1;
        target.upload();
        for (unsigned j = 0;; ++j) {
            require(j < max_proposals, "proposal cap");
            fill(perturb_words);
            ++attempts;
            upload_off += upload(perturb_words);
            stream.begin();
            check(propose(key.dev,draw.dev,work.dev,tape.dev,s));
            stream.end();
            offline += stream.elapsed();
            uint32_t st = read(&draw.dev->status);
            for (unsigned round = 1; st == refine; ++round) {
                ++refinements;
                check(refine_once(key.dev,draw.dev,work.dev,round,s));
                st = read(&draw.dev->status);
            }
            if (st == retry) continue;
            require(st == ok, "proposal tape");
            break;
        }
        draw.download();
        read(&draw.dev->status);
        if (i == 0) {
            check_white(*draw.host,tape.host);
            // Move only the comparison coin between the first two enclosures.
            // This forces the rare refinement path on the same spherical draw.
            long double delta = 0;
            for (i128 z : draw.host->v) {
                long double a = ldexpl(static_cast<long double>(z),-40-int(scale));
                delta += a*a;
            }
            long double ratio = ldexpl(key.host->row_bound,-36);
            long double prob = expl(-pi*delta*(1+ratio));
            uint64_t saved = tape.host[white_words];
            tape.host[white_words] = uint64_t(ldexpl(prob,64));
            upload(perturb_words);
            check(propose(key.dev,draw.dev,work.dev,tape.dev,s));
            require(read(&draw.dev->status) == refine, "force refinement");
            // Refinement must use the saved coin, even after the caller refills the tape.
            check(cudaMemsetAsync(tape.dev, 255, perturb_words*8, s));
            check(refine_once(key.dev,draw.dev,work.dev,1,s));
            require(read(&draw.dev->status) == ok, "resolve refinement");
            tape.host[white_words] = saved;
        }
        fill(online_words);
        upload_on += upload(online_words);
        stream.begin();
        check(finish(key.dev,draw.dev,work.dev,target.dev,tape.dev,out.dev,s));
        stream.end();
        online += stream.elapsed();
        out.download();
        read(&out.dev->status);
        require(out.host->status == ok, "unexpected online failure");
        check_digits(*draw.host,*out.host,tape.host,target.host);
        check_result(*key.host,*draw.host,*out.host,target.host);
    }
    printf("passes=%u proposals=%u refinements=%u offline_ms=%.4f online_ms=%.4f "
           "proposal_copy_ms=%.4f online_copy_ms=%.4f\n",
           repeats,attempts,refinements,offline/repeats,online/repeats,
           upload_off/repeats,upload_on/repeats);
    // Exhaustion must be observable. No partial preimage may escape.
    auto bad_online = [&](uint32_t expected) {
        check(finish(key.dev,draw.dev,work.dev,target.dev,tape.dev,out.dev,s));
        out.download();
        require(read(&out.dev->status) == expected, "bad input status");
        for (int64_t z : out.host->x) require(!z, "failed output");
    };
    target.host[0] = q;
    target.upload();
    bad_online(invalid_target);
    target.host[0] = 0;
    target.upload();
    check(cudaMemsetAsync(tape.dev,0,online_words*8,s));
    bad_online(exhausted);
    check(cudaMemsetAsync(tape.dev,0,perturb_words*8,s));
    check(propose(key.dev,draw.dev,work.dev,tape.dev,s));
    require(read(&draw.dev->status) == exhausted, "white tape exhaustion");
    check(cudaMemsetAsync(tape.dev,255,ta*8,s));
    check(prepare(key.dev,tape.dev,s));
    require(read(&key.dev->status) == exhausted, "key tape exhaustion");
    // With T = 0 and p_bottom[0] = -S/4 the first three terms are
    // 2^-40, 2^-76 and 2^-112. Put the coin strictly between the two
    // refined thresholds. This exercises another round on the same data.
    std::fill_n(tape.host, key_words, uint64_t(eta));
    upload(key_words);
    check(prepare(key.dev, tape.dev, s));
    require(read(&key.dev->status) == ok, "identity Gram key");
    std::fill_n(tape.host, perturb_words, 0);
    constexpr unsigned per = proposal_words*32*white_rounds + 3*tie_slots;
    for (unsigned warp = 0; warp < D*N/white_per_warp; ++warp)
        for (unsigned j = 0; j < white_per_warp; ++j)
            tape.host[warp*per+(j/32)*32*proposal_words+j%32] = 1;
    auto single = tape.host + (M*N/white_per_warp)*per;
    if constexpr (proposal_words == 1) single[0] |= (S/4) << 17;
    else single[32] = S/4;
    Fixed exponent{};
    for (unsigned e : {40u, 76u, 114u})
        exponent.x[(224-e)/32] |= 1u << ((224-e)%32);
    auto c = cutoff(exponent, 0);
    for (unsigned j = 0; j < 3; ++j)
        tape.host[white_words+j] = (uint64_t(c.x[5-2*j]) << 32) | c.x[4-2*j];
    upload(perturb_words);
    check(propose(key.dev, draw.dev, work.dev, tape.dev, s));
    require(read(&draw.dev->status) == refine, "identity Gram initial tie");
    check(cudaMemsetAsync(tape.dev, 255, perturb_words*8, s));
    check(refine_once(key.dev, draw.dev, work.dev, 1, s));
    require(read(&draw.dev->status) == refine, "first refinement still tied");
    check(refine_once(key.dev, draw.dev, work.dev, 2, s));
    require(read(&draw.dev->status) == retry, "second refinement resolves tie");
    printf("checks passed\n");
}

int main(int argc, char **argv) {
    try {
        if (argc == 2 && std::strcmp(argv[1], "--prefix") == 0) {
            prefix_vectors();
            return 0;
        }
        unsigned n = argc == 2 ? unsigned(std::stoul(argv[1])) : 3;
        require(n > 0, "positive repeat count required");
        run(n);
        return 0;
    } catch (const std::exception &e) {
        fprintf(stderr,"FAIL %s\n",e.what());
        return 1;
    }
}
