#pragma once
#include "explut_pe_core.cuh"

namespace explut::calendar {
using V = std::uint32_t;
using R = pe::Ring<32768,15,2,4096>;

// Packed arrays contain exactly the active towers, q or q || p. Each
// polynomial starts on a tower boundary. Products use 64-bit Shoup factors.
namespace packed {
using pe::U;
constexpr size_t n = 32768, limbs = 15;

#ifdef __CUDACC__
template<class Job>
__global__ void kernel(Job job, size_t count) {
    for (size_t i = size_t(blockIdx.x)*blockDim.x+threadIdx.x;
         i < count; i += size_t(gridDim.x)*blockDim.x)
        job(i,blockIdx.y);
}
#endif

// All spans are launched in order on the default stream. The digit tile
// uses grid.y so no variable-width quotient is needed for address arithmetic.
template<class Job>
inline void submit(Job job, size_t count, int width=1) {
    if (!count) return;
#ifdef __CUDACC__
    dim3 grid(unsigned(std::min<size_t>((count+127)/128,65535)),width);
    kernel<<<grid,128>>>(job,count);
    pe::checked(cudaGetLastError());
#else
    for (int d = 0; d < width; ++d) {
#ifdef _OPENMP
#pragma omp parallel for schedule(static)
#endif
        for (size_t i = 0; i < count; ++i) job(i,d);
    }
#endif
}
inline void finish() {
#ifdef __CUDACC__
    pe::checked(cudaDeviceSynchronize());
#endif
}

// DIF forward and DIT inverse give the bit-reversed odd-root ordering
// used by Ring::slot. Fuse the twists into the span-n butterflies.
template<bool inverse, size_t towers>
struct Butterfly {
    const R *r;
    V *a;
    unsigned halfLog;
    PRE_HD void operator()(size_t i, int) const {
        unsigned halfSpan = 1u << halfLog;
        unsigned j = i & (halfSpan-1);
        size_t k = 2*i-j;
        unsigned t = (k/n)%towers;
        unsigned e = j << (15-halfLog);
        U m = r->q[t];
        auto w = r->psi[t][inverse ? (-e & (2*n-1)) : e];
        U x = a[k], y = a[k+halfSpan];
        if (!inverse && halfSpan == n/2) {
            x = R::times(x,r->psi[t][j],m);
            y = R::times(y,r->psi[t][j+halfSpan],m);
        }
        if (inverse) y = R::times(y,w,m);
        U sum = R::reduce(x+y,m), delta = R::diff(x,y,m);
        if (!inverse) delta = R::times(delta,w,m);
        if (inverse && halfSpan == n/2) {
            sum = R::times(R::times(sum,r->invN[t],m),r->psi[t][-j & (2*n-1)],m);
            delta = R::times(R::times(delta,r->invN[t],m),r->psi[t][2*n-j-halfSpan],m);
        }
        a[k] = V(sum);
        a[k+halfSpan] = V(delta);
    }
};

template<size_t towers>
inline void transform(const R *r, V *x, int count, bool inverse) {
    size_t pairs = size_t(count)*towers*(n/2);
    for (unsigned s = 0; s < 15; ++s) {
        if (inverse) submit(Butterfly<true,towers>{r,x,s},pairs);
        else submit(Butterfly<false,towers>{r,x,14-s},pairs);
    }
    finish();
}

struct Project {
    const R *r;
    const V *x;
    V *y;
    int first, width;
    PRE_HD void operator()(size_t i, int d) const {
        size_t src = (i/n)*(2*limbs)*n + i%n;
        size_t dst = ((i/n)*width+d)*limbs*n + i%n;
        V v[2*limbs];
        for (int t = 0; t < 30; ++t) {
            U a = x[src+t*n];
            v[t] = first < 0 ? a : R::times(a,r->weight[first+d][t],r->q[t]);
        }
        // Successively divide by odd auxiliary primes, centering each
        // remainder. Calendar primes decrease, so the dropped residue
        // and modulus are already canonical in all surviving towers.
        for (int t = 29; t >= 15; --t) {
            U q = r->q[t], a = v[t];
            for (int u = 0; u < t; ++u) {
                U m = r->q[u];
                if (q < m) {
                    U z = R::reduce(R::diff(v[u],a,m)+(a > q/2 ? q : 0),m);
                    v[u] = R::times(z,r->inv[t][u],m);
                } else {
                    v[u] = r->drop(v[u],a,t,u);
                }
            }
        }
        for (int t = 0; t < 15; ++t) y[dst+t*n] = v[t];
    }
};

struct Digits {
    const R *r;
    const V *x;
    V *y;
    int first, width;
    PRE_HD void operator()(size_t i, int d) const {
        int digit = first+d, t = digit/2;
        int q = int(r->q[t]);
        int a = int(x[((i/n)*limbs+t)*n+i%n]);
        if (a > q/2) a -= q;
        int rem = 0;
        for (int k = 0; k <= (digit & 1); ++k) {
            rem = unsigned(a) & 4095;
            int h = (a-rem)/4096;
            if (rem > 2048 || (rem == 2048 && (h & 1))) rem -= 4096;
            a = (a-rem)/4096;
        }
        size_t dst = ((i/n)*width+d)*limbs*n + i%n;
        for (int u = 0; u < 15; ++u)
            y[dst+u*n] = V(rem + (rem < 0 ? int(r->q[u]) : 0));
    }
};
} // namespace packed

inline void ntt(const R *r, V *x, int count, bool inverse, bool big=false) {
    if (count < 0) throw std::invalid_argument("negative NTT count");
    if (big) packed::transform<30>(r,x,count,inverse);
    else packed::transform<15>(r,x,count,inverse);
}

// Non-overlapping coefficient arrays. The destination is indexed by
// [polynomial][digit within tile][q tower][coefficient]. first=-1
// performs downscaling without applying a gadget weight.
inline void project(const R *r, const V *x, V *y, int count, int first=-1, int width=1) {
    if (count < 0 || width < 1 || width > 30 || first < -1 ||
        first > 30-width || (first == -1 && width != 1))
        throw std::invalid_argument("invalid projection tile");
    packed::submit(packed::Project{r,x,y,first,width},size_t(count)*packed::n,width);
    packed::finish();
}
inline void digits(const R *r, const V *x, V *y, int count, int first=0, int width=30) {
    if (count < 0 || width < 1 || width > 30 || first < 0 || first > 30-width)
        throw std::invalid_argument("invalid digit tile");
    packed::submit(packed::Digits{r,x,y,first,width},size_t(count)*packed::n,width);
    packed::finish();
}
} // namespace explut::calendar
