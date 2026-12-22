#include "pe_ring.cuh"
#include <cstdio>
#include <cstdlib>
#include <memory>

namespace {
using namespace explut::pe;
constexpr int cases = 32;

template<class R>
PRE_HD void compute(const R &r, typename R::Poly *record, int digits) {
    const auto &a = record[0], &b = record[1];
    int i = 2;
    record[i++] = r.mul(a,b,true);
    record[i++] = r.mac(a,a,b,true);
    record[i++] = r.inverse(r.pointwiseMac(r.forward(a),r.forward(a),r.forward(b)));
    record[i++] = r.aut(a,9,true);
    record[i++] = r.inverse(r.autSlots(r.forward(a),9));
    record[i++] = r.down(a);
    record[i++] = r.lift(a);
    record[i++] = r.sub(a,b,true);
    record[i++] = r.add(a,b);
    record[i] = {};
    record[i++].a[0][0] = r.decode(a);
    for (int d = 0; d < digits; ++d) record[i++] = r.dc(a,d);
    for (int d = 0; d < digits; ++d) record[i++] = r.digit(a,d);
}

#ifdef __CUDACC__
void check(cudaError_t e) {
    if (e != cudaSuccess) throw std::runtime_error(cudaGetErrorString(e));
}

template<class R>
__global__ void peRingCheck(const R *r, typename R::Poly *data, int digits) {
    compute(*r,data + threadIdx.x*(12+2*digits),digits);
}
#endif

template<class T>
void readWords(T *p, size_t count) {
    if (std::fread(p,sizeof(T),count,stdin) != count)
        throw std::runtime_error("missing pe_ring_vectors.py data");
}

template<int L, int D, int B>
void dense() {
    using R = Ring<16,L,D,B>;
    using P = typename R::Poly;
    static_assert(sizeof(P) == 2*L*16*sizeof(U));
    constexpr int length = 12 + 2*L*D;
    U q[L], p[L];
    readWords(q,L);
    readWords(p,L);
    auto r = std::make_unique<R>();
    r->init(q,p);
    auto data = std::make_unique<P[]>(cases*length);
    auto expected = std::make_unique<P[]>(cases*length);
    readWords(expected.get(),cases*length);
    for (int j = 0; j < cases; ++j) {
        auto record = data.get() + j*length;
        record[0] = expected[j*length];
        record[1] = expected[j*length+1];
#ifndef __CUDACC__
        compute(*r,record,L*D);
#endif
    }
#ifdef __CUDACC__
    constexpr size_t bytes = cases*length*sizeof(P);
    P *dev;
    R *config;
    check(cudaMalloc(&dev,bytes));
    check(cudaMalloc(&config,sizeof(R)));
    check(cudaMemcpy(config,r.get(),sizeof(R),cudaMemcpyHostToDevice));
    check(cudaMemcpy(dev,data.get(),bytes,cudaMemcpyHostToDevice));
    peRingCheck<<<1,cases>>>(config,dev,L*D);
    check(cudaGetLastError());
    check(cudaDeviceSynchronize());
    check(cudaMemcpy(data.get(),dev,bytes,cudaMemcpyDeviceToHost));
    check(cudaFree(config));
    check(cudaFree(dev));
#endif
    for (int j = 0; j < cases*length; ++j)
        for (int t = 0; t < 2*L; ++t)
            for (int i = 0; i < 16; ++i)
                if (data[j].a[t][i] != expected[j].a[t][i]) {
                    std::fprintf(stderr,"L=%d case=%d record=%d tower=%d coefficient=%d\n",
                                 L,j/length,j%length,t,i);
                    throw std::runtime_error("dense ring mismatch");
                }
    std::printf("N=16 L=%d digits=%d passed %d dense cases\n",L,L*D,cases);
}

#ifndef __CUDACC__
// Use heap storage for the degree-32768 multiplication and every output.
using Word = U;
#include "vectors.h"

void calendar() {
    constexpr int n = 32768;
    using R = Ring<n,15,2,4096>;
    using P = R::Poly;
    auto r = std::make_unique<R>();
    r->init(moduli,moduli+15);
    auto x = std::make_unique<P>(), y = std::make_unique<P>();
    for (int t = 0; t < 30; ++t) {
        for (int i = 0; i < n; ++i) x->a[t][i] = entries[t*8+i%8];
        y->a[t][233] = 12937;
    }
    std::unique_ptr<P> z(new P(r->mul(*x,*y,true)));
    for (int t = 0; t < 30; ++t)
        for (int i = 0; i < n; ++i) {
            U a = x->a[t][(i+n-233)%n];
            if (i < 233) a = r->q[t]-a;
            if (z->a[t][i] != a*12937%r->q[t])
                throw std::runtime_error("calendar product mismatch");
        }
    z.reset(new P(r->aut(*x,257,true)));
    for (int t = 0; t < 30; ++t)
        for (int i = 0; i < n; ++i) {
            U a = x->a[t][i];
            if ((i*257/n)%2) a = (r->q[t]-a)%r->q[t];
            if (z->a[t][i*257%n] != a)
                throw std::runtime_error("calendar automorphism mismatch");
        }
    for (int d = 0; d <= 30; ++d) {
        z.reset(new P(d == 0 ? r->down(*x) : r->dc(*x,d-1)));
        for (int t = 0; t < 15; ++t)
            for (int i = 0; i < n; ++i)
                if (z->a[t][i] != expected[(d*15+t)*8+i%8])
                    throw std::runtime_error("calendar projection mismatch");
    }
    std::puts("N=32768 L=15 passed product, Aut, down and all Dc weights");
}
#endif
} // namespace

int main() {
    try {
        dense<4,3,1024>();
        dense<7,3,1024>();
        dense<15,2,4096>();
        if (std::fgetc(stdin) != EOF || std::ferror(stdin))
            throw std::runtime_error("unexpected vector data");
#ifndef __CUDACC__
        calendar();
#endif
        return EXIT_SUCCESS;
    } catch (const std::exception &e) {
        std::fprintf(stderr,"%s\n",e.what());
        return EXIT_FAILURE;
    }
}
