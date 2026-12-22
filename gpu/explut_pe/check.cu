#include "ring.cuh"
#include <algorithm>
#include <cstdio>
#include <cstdlib>
#include <vector>

using namespace explut;
#include "vectors.h"

static void check(bool ok) {
    if (!ok) {
        std::fprintf(stderr, "integer check failed\n");
        std::abort();
    }
}
#ifdef __CUDACC__
static void cudaCheck(cudaError_t e) {
    if (e != cudaSuccess) {
        std::fprintf(stderr, "%s\n", cudaGetErrorString(e));
        std::exit(1);
    }
}
#endif

struct Buffer {
    Word *data;
    explicit Buffer(size_t size) {
#ifdef __CUDACC__
        cudaCheck(cudaMallocManaged(&data, size*sizeof(Word)));
#else
        data = new Word[size];
#endif
    }
    Buffer(const Buffer&) = delete;
    Buffer& operator=(const Buffer&) = delete;
    ~Buffer() {
#ifdef __CUDACC__
        cudaCheck(cudaFree(data));
#else
        delete[] data;
#endif
    }
    operator Word*() { return data; }
};

template<class Op> void applyOp(size_t n, Op op) {
#ifdef __CUDACC__
    kernel<<<(n+255)/256,256>>>(n, op);
    cudaCheck(cudaGetLastError());
    cudaCheck(cudaDeviceSynchronize());
#else
    for (size_t i = 0; i < n; ++i) op(i);
#endif
}

void testDc() {
    Buffer q(30), inv(900), a(240), g(30), out(120);
    std::copy_n(moduli,30,q.data);
    std::copy_n(entries,240,a.data);
    for (int t=15; t<30; ++t)
        for (int u=0; u<t; ++u)
            inv[t*30+u] = power(q[t]%q[u],q[u]-2,q[u]);
    for (int k=0; k<=30; ++k) {
        std::copy_n(weights+30*k,30,g.data);
        applyOp(8,Dc<30>{out,a,g,q,inv,8,15,30});
        check(std::equal(out.data,out.data+120,expected+120*k));
    }
}

void testRing(size_t n, size_t limbs, size_t radix) {
    size_t count = n*limbs;
    Buffer q(limbs), psi(limbs), a(count), b(count), c(count), d(count*2*limbs);
    std::vector<Word> original(count);
    for (size_t t=0; t<limbs; ++t) {
        q[t] = moduli[t];
        for (Word i=2;; ++i) {
            psi[t] = power(i,(q[t]-1)/(2*n),q[t]);
            if (power(psi[t],n,q[t]) == q[t]-1) break;
        }
    }
    for (size_t i=0; i<count; ++i)
        original[i] = a[i] = (i*178913+2048) % q[i/n];
    applyOp(count,Decompose{d,a,q,n,limbs,2,4096});
    for (size_t i=0; i<count; ++i) {
        for (size_t u=0; u<limbs; ++u) {
            size_t k = (i/n*2*limbs+u)*n+i%n;
            auto center = [](int64_t r,int64_t l) { return r>l/2 ? r-l : r; };
            auto lo = center(d[k],q[u]), hi = center(d[k+count],q[u]);
            check(std::abs(lo)<=2048 && std::abs(hi)<=2048);
            check(std::abs(lo)!=2048 || hi%2==0);
            check(lo+4096*hi == center(a[i],q[i/n]));
        }
    }
    auto transform = [&](Word *x, bool inverse) {
        if (!inverse) applyOp(count,Twist{x,q,psi,n,limbs,false});
        for (size_t span=inverse?2:n; span>=2 && span<=n;
             span=inverse ? 2*span : span/2)
            applyOp(count/2,Butterfly{x,q,psi,n,limbs,span,inverse});
        if (inverse) applyOp(count,Twist{x,q,psi,n,limbs,true});
    };
    transform(a,false);
    applyOp(count,Inner{c,a,a,q,n,limbs,1});
    transform(c,true);
    for (size_t t=0; t<limbs; ++t) {
        // Independent negacyclic square, all small slots or a practical slice.
        for (size_t j=0; j<std::min(n,size_t(16)); ++j) {
            __int128 sum = 0;
            for (size_t i=0; i<n; ++i) {
                __int128 v = __int128(original[t*n+i])*original[t*n+(n+j-i)%n];
                sum += i>j ? -v : v;
            }
            check(c[t*n+j] == Word((sum%q[t]+q[t])%q[t]));
        }
    }
    // Follow one two-round radix path with both digits nonzero.
    Word gen = 1+2*n/(radix*radix);
    Word k1 = power(gen,radix-1,2*n), k2 = power(gen,radix,2*n);
    applyOp(count,Automorphism{b,a,n,k1});
    applyOp(count,Automorphism{c,b,n,k2});
    transform(c,true);
    transform(a,true);
    for (size_t i=0; i<count; ++i) {
        check(a[i]==original[i]);
        size_t e = (i%n)*k1*k2 % (2*n);
        check(c[i-i%n+e%n] == (e>=n && a[i] ? q[i/n]-a[i] : a[i]));
    }
}
int main() {
    testDc();
    testRing(16,2,2);
    testRing(32768,15,16);
    std::puts("Dc, balanced digits, negacyclic NTT, product and radix path passed");
}
