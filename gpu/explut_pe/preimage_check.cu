#include "preimage.cuh"
#include <algorithm>
#include <cstdio>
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
    Tape t{random.data(),int(random.size()),0};
    for (int width : {4,128}) {
        CDT c;
        Q center = -Q::raw(0,U(1)<<63);
        CHECK(c.init(center,Q::integer(width),weights));
        for (int i = 1; i < c.count; ++i) CHECK(!c.cumulative[i].less(c.cumulative[i-1]));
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
                               const U *coins, int size, int count, Case::Draw *draw, int *status) {
    int i = blockIdx.x*blockDim.x+threadIdx.x;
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
    preimageKernel<<<1,1>>>(in,o,w,u,int(coins.size()),1,d,ok);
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
        Tape t{coins.data(),int(coins.size()),0};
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

int main() {
    arithmetic();
    spectral();
    distribution();
    checkPre<4,3,2,2,2,8>({17,41},1024,36,64);
    checkPre<2,2,1,2,3,1024>({1073741441,1073740609},1600000,4693,16);
}
