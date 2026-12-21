#include "preimage.cuh"
#include <algorithm>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <type_traits>
#include <vector>

using namespace explut::pre;
struct Vector { Pair a,b,m,d,r; bool overflowMul,overflowDiv; };
#include "preimage_tables.h"

#define CHECK(cond) do { if (!(cond)) { \
    std::fprintf(stderr, "check failed at line %d: %s\n", __LINE__, #cond); \
    std::exit(1); } } while (false)

static bool eq(Pair a, Pair b) { return a.hi == b.hi && a.lo == b.lo; }

// SplitMix64 supplies reproducible test vectors only.
static U randomWord() {
    static U seed = 42;
    U x = (seed += 0x9e3779b97f4a7c15ULL);
    x = (x ^ (x>>30))*0xbf58476d1ce4e5b9ULL;
    x = (x ^ (x>>27))*0x94d049bb133111ebULL;
    return x ^ (x>>31);
}

static void arithmetic() {
    for (const auto &e : vectors) {
        Q a{e.a,true,false}, b{e.b,false,false};
        Q m = a*b, d = a/b;
        CHECK(m.bad == e.overflowMul && d.bad == e.overflowDiv);
        CHECK(eq(m.mag,e.m) && eq(d.mag,e.d));
        CHECK(m.neg == bool(e.m.hi || e.m.lo) && d.neg == bool(e.d.hi || e.d.lo));
        CHECK(eq(isqrtScaled(e.a), e.r));
        CHECK(eq((a+b-b).mag, e.a));
        U x = e.a.lo, r = isqrt(x);
        CHECK(r*r <= x && (r == 0xffffffff || x < (r+1)*(r+1)));
    }
    CHECK((Q::raw(~U(0),~U(0))+Q::raw(0,1)).bad);
    CHECK((Q::raw(1)/Q{}).bad && root(Q::integer(-1)).bad);
    CHECK(isqrt(~U(0)) == 0xffffffff);
    CHECK(eq((Q::raw(1)-Q::raw(0,1)).mag, {0,~U(0)}));
    CHECK(eq((Q::integer(-5)+Q::raw(1,1)).mag,{3,~U(0)}));
    std::puts("Q64.64 arithmetic and isqrt: 1024 independent big-integer vectors passed");
}

static U ulps(Q x) {
    CHECK(!x.bad && !x.mag.hi);
    return x.mag.lo;
}

static void spectral() {
    C roots[32], v[16];
    Q x[16];
    makeRoots<16>(roots);
    for (int i = 0; i < 16; ++i) x[i] = Q::integer(i-7);
    for (int j = 0; j < 16; ++j) v[j] = embed<16>(x,roots,j);
    for (int i = 0; i < 16; ++i) CHECK(ulps(invert<16>(v,roots,i)-x[i]) < 4096);
    C a[9]{}, l[9]{}, f[9]{};
    for (int i = 0; i < 3; ++i) {
        a[i*3+i] = {Q::integer(13-i),{}};
        for (int j = 0; j < i; ++j) {
            a[i*3+j] = {Q::integer(i+j), Q::integer(i-j)};
            a[j*3+i] = a[i*3+j].conj();
        }
    }
    std::copy_n(a,9,l);
    std::copy_n(a,9,f);
    CHECK(ldl(l,3) && factor(f,3));
    U maxError = 0;
    for (int i = 0; i < 3; ++i)
        for (int j = 0; j < 3; ++j) {
            C u{}, b{};
            for (int k = 0; k <= std::min(i,j); ++k) {
                C one{Q::raw(1),{}};
                C left = i == k ? one : l[i*3+k];
                C right = j == k ? one : l[j*3+k];
                u = u + (left*l[k*3+k].re)*right.conj();
                b = b + f[i*3+k]*f[j*3+k].conj();
            }
            for (C e : {u-a[i*3+j], b-a[i*3+j]})
                maxError = std::max(maxError,std::max(ulps(e.re),ulps(e.im)));
        }
    CHECK(maxError < 128);
    C singular[4] = {};
    singular[0].re = singular[2].re = singular[3].re = Q::raw(1);
    CHECK(!ldl(singular,2));
    std::printf("embedding and LDL passed, maximum component residual %llu Q64.64 ulps\n",
                (unsigned long long)maxError);
}

static void distribution() {
    CDT invalid;
    CHECK(!invalid.init({},Q::raw(0,1),weights));
    CHECK(!invalid.init(Q::raw(U(1)<<60),Q::raw(4),weights));
    std::vector<U> random(1000000);
    std::generate(random.begin(),random.end(),randomWord);
    Tape t{random.data(),random.size(),0};
    for (int width : {4,128}) {
        CDT c;
        Q center = -Q::raw(0,U(1)<<63);
        CHECK(c.init(center,Q::integer(width),weights));
        for (U i = 1; i < c.count; ++i) CHECK(!c.cumulative[i].less(c.cumulative[i-1]));
        CHECK(c.lookup(0) == 0 && c.lookup(~U(0)) < c.count);
        I sum = 0, squares = 0;
        constexpr I n = 100000;
        for (int i = 0; i < n; ++i) {
            I z;
            CHECK(c.draw(t,weights,z));
            I v = 2*z+1;
            sum += v;
            squares += v*v;
        }
        I ideal = 4*n*width*width;
        CHECK(std::abs(sum)*25 < n*width && std::abs(squares-ideal)*30 < ideal);
        std::printf("shifted CDT sigma=%d: sum(2z+1)=%lld, sum squares=%lld, target=%lld\n",
                    width,(long long)sum,(long long)squares,(long long)ideal);
    }
}

using Case = Sampler<4,3,2,2,2,8>;

#ifdef __CUDACC__
__global__ void setupKernel(const Case::Input *a, Case::Offline *o, int *status) {
    if (!blockIdx.x && !threadIdx.x) *status = Case::setup(*a,*o);
}
__global__ void preimageKernel(const Case::Input *a, const Case::Offline *o, const U *w,
                               const U *coins, U size, U count, Case::Draw *draw, int *status) {
    U i = U(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i >= count) return;
    Tape t{coins+i*size,size,0};
    status[i] = Case::samplePre(*a,*o,t,w,draw[i]);
}

template<class T> static T *allocate(size_t n = 1) {
    T *p;
    CHECK(cudaMallocManaged(&p,sizeof(T)*n) == cudaSuccess);
    return p;
}
static void device(const Case::Input &a, const std::vector<U> &coins, const Case::Draw &host) {
    int count = 0;
    auto err = cudaGetDeviceCount(&count);
    if (err != cudaSuccess || !count) {
        std::fprintf(stderr, "No CUDA device available: %s\n", cudaGetErrorString(err));
        std::exit(1);
    }
    auto *in = allocate<Case::Input>();
    auto *o = allocate<Case::Offline>();
    auto *d = allocate<Case::Draw>();
    auto *w = allocate<U>(70);
    auto *u = allocate<U>(coins.size());
    auto *ok = allocate<int>();
    *in = a;
    std::copy_n(weights,70,w);
    std::copy(coins.begin(),coins.end(),u);
    setupKernel<<<1,1>>>(in,o,ok);
    CHECK(cudaDeviceSynchronize() == cudaSuccess && *ok);
    preimageKernel<<<1,1>>>(in,o,w,u,coins.size(),1,d,ok);
    CHECK(cudaDeviceSynchronize() == cudaSuccess && *ok);
    CHECK(std::equal(std::begin(host.x),std::end(host.x),d->x));
    CHECK(std::equal(std::begin(host.p),std::end(host.p),d->p));
    CHECK(std::equal(std::begin(host.z),std::end(host.z),d->z));
    for (void *p : {static_cast<void *>(in), static_cast<void *>(o), static_cast<void *>(d),
                    static_cast<void *>(w), static_cast<void *>(u), static_cast<void *>(ok)})
        CHECK(cudaFree(p) == cudaSuccess);
    std::puts("GPU and host draws agree");
}
#endif

static I canonical(I a, I p) { return (a%p+p)%p; }

// Independent schoolbook convolution using signed test bounds and host division.
template<int N, int M, int H, int P, int D, int B>
static void checkPre(const U (&primes)[P], I width, I gadget, int trials) {
    using S = Sampler<N,M,H,P,D,B>;
    constexpr int K = S::K, W = S::W;
    typename S::Input a{};
    std::copy_n(primes,P,a.primes);
    a.s = Q::integer(width);
    a.g = Q::integer(gadget);
    a.r = Q::raw(4);
    for (I &v : a.trap) v = I(randomWord()%3)-1;
    for (int row = 0; row < H; ++row)
        for (int l = 0; l < P; ++l) {
            I q = I(primes[l]);
            auto col = [&](int k) { return a.a+((row*W+k)*P+l)*N; };
            for (int k = 0; k < M; ++k)
                for (int i = 0; i < N; ++i) col(k)[i] = randomWord()%q;
            for (int k = 0; k < K; ++k) {
                I v[N]{};
                if (k/D == row*P+l) {
                    v[0] = 1;
                    for (int j = 0; j < k%D; ++j) v[0] *= B;
                }
                for (int m = 0; m < M; ++m)
                    for (int i = 0; i < N; ++i)
                        for (int j = 0; j < N; ++j)
                            v[(i+j)%N] -= (i+j < N ? 1 : -1)*I(col(m)[i])*a.trap[(m*K+k)*N+j];
                for (int i = 0; i < N; ++i) col(M+k)[i] = canonical(v[i],q);
            }
        }
    typename S::Offline o;
    auto validWidth = a.s;
    a.s = a.g;
    CHECK(!S::setup(a,o));
    a.s = Q::raw(~U(0));
    CHECK(!S::setup(a,o));
    a.s = validWidth;
    a.primes[0] = 2;
    CHECK(!S::setup(a,o));
    a.primes[0] = primes[0];
    CHECK(S::setup(a,o));
    std::vector<U> coins(4096);
    typename S::Draw d;
    Tape empty{nullptr,0,0};
    CHECK(!S::samplePre(a,o,empty,weights,d));
    for (int trial = 0; trial < trials; ++trial) {
        for (int i = 0; i < H*P*N; ++i) a.target[i] = randomWord()%primes[(i/N)%P];
        std::generate(coins.begin(),coins.end(),randomWord);
        Tape t{coins.data(),coins.size(),0};
        CHECK(S::samplePre(a,o,t,weights,d));
        if (trial == 0) {
            Tape shortTape{coins.data(),t.used-1,0};
            typename S::Draw incomplete;
            CHECK(!S::samplePre(a,o,shortTape,weights,incomplete));
        }
        for (int row = 0; row < H; ++row)
            for (int l = 0; l < P; ++l) {
                I q = primes[l], y[N]{};
                for (int k = 0; k < W; ++k)
                    for (int i = 0; i < N; ++i)
                        for (int j = 0; j < N; ++j) {
                            I c = I(a.a[((row*W+k)*P+l)*N+i])*d.x[k*N+j];
                            y[(i+j)%N] += (i+j < N ? c : -c)%q;
                        }
                for (int i = 0; i < N; ++i) {
                    int idx = (row*P+l)*N+i;
                    I z = 0;
                    for (int k = D-1; k >= 0; --k)
                        z = z*B+d.z[((row*P+l)*D+k)*N+i];
                    CHECK(canonical(z,q) == I(d.v[idx]));
                    CHECK(canonical(y[i],q) == I(a.target[idx]));
                }
            }
#ifdef __CUDACC__
        if constexpr (std::is_same_v<S, Case>) {
            if (trial == 0) device(a,coins,d);
        }
#endif
    }
    std::printf("SampleG and SamplePre passed: N=%d M=%d H=%d P=%d D=%d B=%d trials=%d\n",
                N,M,H,P,D,B,trials);
}

// Fail the entire draw if any tile lane reports an invalid result.
template<class T> struct Buffer {
    T *data;
    explicit Buffer(U n) {
        CHECK(n && n <= SIZE_MAX/sizeof(T));
#ifdef __CUDACC__
        data = allocate<T>(n);
        std::fill_n(data,n,T{});
#else
        data = new T[n]{};
#endif
    }
    ~Buffer() {
#ifdef __CUDACC__
        CHECK(cudaFree(data) == cudaSuccess);
#else
        delete[] data;
#endif
    }
    Buffer(const Buffer &) = delete;
    Buffer &operator=(const Buffer &) = delete;
    T &operator[](U i) { return data[i]; }
};

#ifdef __CUDACC__
template<class Op>
__global__ void streamKernel(Op op, U n, int *bad) {
    U i = U(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i < n && !op(i)) atomicExch(bad,1);
}
#endif

template<class Op> static void dispatch(U n, Op op) {
#ifdef __CUDACC__
    Buffer<int> bad(1);
    CHECK(n && n <= U(0x7fffffff)*64);
    streamKernel<<<unsigned((n+63)/64),64>>>(op,n,bad.data);
    CHECK(cudaGetLastError() == cudaSuccess);
    CHECK(cudaDeviceSynchronize() == cudaSuccess && !bad[0]);
#else
    for (U i = 0; i < n; ++i) CHECK(op(i));
#endif
}

template<U N> struct TransformRows {
    C *a;
    const C *roots;
    bool inverse;
    PRE_HD bool operator()(U i) const { return transform<N>(a+i*N,roots,inverse); }
};

// For both profiles the shifted rounding and GPV tables are narrow.
struct RoundTile {
    const C *centers;
    const U *words, *w;
    Q r;
    I *out;
    PRE_HD bool operator()(U i) const {
        Tape t{words+i,1,0};
        return gaussian(t,w,centers[i].re,r,out[i]);
    }
};
template<U N, int D, int B> struct GadgetTile {
    const U *v, *words, *w;
    Q g;
    U prime;
    I *z;
    PRE_HD bool operator()(U i) const {
        Tape t{words+i*D,D,0};
        return sampleG<D,B,N>(v[i],prime,g,t,w,z+i);
    }
};

// Abar has a single constant 1 in column zero. T is [I;0], so the public
// right block is G minus a single 1 in column zero.
template<U N, U M, int D, int B>
static U publicProduct(const I *x, U i, U limb, U q) {
    U v = 0;
    for (int j = D; j-- > 0;)
        v = (v*B+residue(x[(M+limb*D+j)*N+i],q))%q;
    return (v+residue(x[i],q)+q-residue(x[M*N+i],q))%q;
}

template<U N, U M, int D, int B, U Radix, U Width, size_t P>
static void profile(const U (&q)[P], const U (&p)[P], Pair s, Pair r, Pair g, bool run) {
    using S = Sampler<N,M,1,P,D,B>;
    constexpr U K = S::K, W = S::W;
    static_assert(M >= K && Width == Radix*Radix);
    static_assert(N != 32768 || N*M*M > 0x7fffffff);
    for (U i = 0; i < 2*P; ++i) {
        U prime = i < P ? q[i] : p[i-P];
        CHECK(prime < (U(1)<<31) && prime%(2*N) == 1);
        for (U j = 0; j < i; ++j) CHECK(prime != (j < P ? q[j] : p[j-P]));
        for (U j = 3; j*j <= prime; j += 2) CHECK(prime%j);
    }
    typename S::Scale scale;
    Q rounding{r,false,false}, gadget{g,false,false};
    CHECK(scale.init({s,false,false},rounding,gadget));
    Buffer<U> w(70), words(std::max(N*D,U(65536)));
    std::copy_n(weights,70,w.data);
    Buffer<C> roots(2*N), values(W*N);
    makeRoots<N>(roots.data);
    for (U i = 0; i < N; ++i) values[i].re = Q::integer(I(i%7)-3);
    dispatch(1,TransformRows<N>{values.data,roots.data,false});
    std::vector<Q> input(N);
    for (U i = 0; i < N; ++i) input[i] = Q::integer(I(i%7)-3);
    for (U j : {U(0),N/3,N-1}) {
        C diff = values[j]-embed<N>(input.data(),roots.data,j);
        CHECK(ulps(diff.re) < (U(1)<<45) && ulps(diff.im) < (U(1)<<45));
    }
    dispatch(1,TransformRows<N>{values.data,roots.data,true});
    for (U i = 0; i < N; ++i) {
        CHECK(ulps(values[i].re-input[i]) < (U(1)<<36));
        CHECK(ulps(values[i].im) < (U(1)<<36));
    }
    Buffer<C> trap(2*M*K), lower(2*M*M);
    for (U i = 0; i < K; ++i) trap[i*K+i].re = Q::raw(1);
    for (U i = 0; i < M*K; ++i)
        trap[M*K+i] = {Q::integer(I(i%3)-1),Q::integer(I(i%5)-2)};
    dispatch(2,typename S::FactorTile{scale,trap.data,lower.data});
    CHECK(lower[0].re.positive() && lower[2*M*M-1].re.positive());
    CHECK(!eq(lower[0].re.mag,lower[M*M].re.mag));
    // Distinct factors at the end of the slot interval exercise tile-local
    // offsets and the full stride independently of the constant fixture.
    {
        C *scratch = values.data;
        std::fill_n(scratch,N,C{});
        scratch[N-2].re = scratch[N-1].re = Q::raw(1);
        dispatch(2,typename S::ApplyTile{scale,trap.data,lower.data,scratch,N-2,false});
        for (U i = 0; i < M; ++i)
            for (U j = 0; j < 2; ++j) {
                C got = scratch[i*N+N-2+j], want = lower[j*M*M+i*M];
                CHECK(ulps(got.re-want.re) == 0 && ulps(got.im-want.im) == 0);
            }
    }
    CDT grid;
    CHECK(grid.init({},Q::raw(U(1)<<48),weights) && grid.step == (U(1)<<48));
    CHECK(grid.count == 48 && eq(grid.cumulative[47],gridTotal));
    std::vector<U> coins(65536);
    Tape tape{coins.data(),0,0};
    U length = run ? W*N : N;
    for (U i = 0; i < length; ++i) {
        if (tape.size-tape.used < 384) {
            std::generate(coins.begin(),coins.end(),randomWord);
            tape = {coins.data(),coins.size(),0};
        }
        values[i] = {};
        CHECK(normal(grid,tape,weights,values[i].re));
    }
    if (run) {
        dispatch(W,TransformRows<N>{values.data,roots.data,false});
        for (U first = 0; first < N; first += 1024)
            dispatch(std::min(U(1024),N-first),
                typename S::ApplyTile{scale,trap.data,lower.data,values.data,first,true});
        dispatch(W,TransformRows<N>{values.data,roots.data,true});
    }
    Buffer<I> x(length);
    for (U first = 0; first < length; first += 65536) {
        U count = std::min(U(65536),length-first);
        std::generate_n(words.data,count,randomWord);
        dispatch(count,RoundTile{values.data+first,words.data,w.data,rounding,x.data+first});
    }
    Buffer<U> v(N);
    Buffer<I> z(D*N);
    std::vector<U> target(P*N);
    for (U l = 0; l < P; ++l) {
        U count = run ? N : 3;
        for (U i = 0; i < count; ++i) {
            U u = target[l*N+i] = randomWord()%q[l];
            v[i] = run ? (u+q[l]-publicProduct<N,M,D,B>(x.data,i,l,q[l]))%q[l]
                       : (i == 0 ? 0 : i == 1 ? q[l]-1 : u);
        }
        std::generate_n(words.data,count*D,randomWord);
        dispatch(count,GadgetTile<N,D,B>{v.data,words.data,w.data,gadget,q[l],z.data});
        for (U i = 0; i < count; ++i) {
            U sum = 0;
            for (int j = D; j-- > 0;) {
                I digit = z[j*N+i];
                sum = (sum*B+canonical(digit,q[l]))%q[l];
                if (run) {
                    U k = l*D+j;
                    for (U row : {k,M+k}) {
                        Q y = Q::integer(x[row*N+i])+Q::integer(digit);
                        CHECK(!y.bad && !(y.mag.hi >> 63));
                        x[row*N+i] = y.neg ? -I(y.mag.hi) : I(y.mag.hi);
                    }
                }
            }
            CHECK(sum == v[i]);
        }
    }
    if (run)
        for (U l = 0; l < P; ++l)
            for (U i = 0; i < N; ++i)
                CHECK((publicProduct<N,M,D,B>(x.data,i,l,q[l]) == target[l*N+i]));
    std::printf("fixed n=%zu q=%zu p=%zu D=%zu m_B=%zu B=%zu W=%zu\n",
        size_t(N),P,P,size_t(K),size_t(W),size_t(Radix),size_t(Width));
    std::puts(run ? "Streamed SamplePre passed all target coefficients" :
                     "Tables, transform, two LDL blocks and all gadget limbs passed");
}

static void checkProfile(bool calendar, bool run) {
    if (calendar)
        profile<32768,265,2,4096,16,256>(calendar_q,calendar_p,calendar_s,calendar_r,calendar_g,run);
    else
        profile<16,126,3,1024,2,4>(smallNoisy_q,smallNoisy_p,smallNoisy_s,smallNoisy_r,smallNoisy_g,run);
}

int main(int argc, char **argv) {
    if (argc == 3 && (!std::strcmp(argv[1],"small") || !std::strcmp(argv[1],"calendar")) &&
        (!std::strcmp(argv[2],"check") || !std::strcmp(argv[2],"run"))) {
        checkProfile(!std::strcmp(argv[1],"calendar"),!std::strcmp(argv[2],"run"));
        return 0;
    }
    if (argc != 1) return 2;
    arithmetic();
    spectral();
    distribution();
    checkPre<4,3,2,2,2,8>({17,41},1024,36,64);
    checkPre<2,2,1,2,3,1024>({1073741441,1073740609},1600000,4693,16);
    checkProfile(false,true);
    checkProfile(true,false);
}
