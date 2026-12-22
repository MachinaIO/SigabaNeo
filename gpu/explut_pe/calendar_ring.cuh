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

#ifdef __CUDACC__
// The high word of floor(w*2^64/m) is floor(w*2^32/m).
// A 32-bit Shoup reduction gives a result below 2m without a carry.
__device__ __forceinline__ V mul32(V x,R::Factor w,V m) {
    V z=x*V(w.w)-__umulhi(x,V(w.pre>>32))*m;
    return z>=m ? z-m : z;
}

// Negacyclic CT and its GS inverse. At span 2h the group g has
// twiddle psi^rev15(N/(2h)+g). The first seven layers operate on
// columns with stride 256, the last eight on contiguous 256-point rows.
// Each block owns 2048 words, with adjacent lanes loading adjacent
// words. Only the boundary between the two passes needs global storage.
template<bool inverse,bool high,int towers>
__global__ void pass(const R *r,V *data) {
    __shared__ V a[2048];
    unsigned t=(blockIdx.x/16)%towers, lane=threadIdx.x;
    unsigned base=high ? blockIdx.x%16*16 : blockIdx.x%16*2048;
    V *x=data+(blockIdx.x/16)*n+base;
    V m=r->q[t];
    #pragma unroll
    for(unsigned k=lane;k<2048;k+=256)
        a[k]=x[high ? (k>>4)*256+(k&15) : k];
    constexpr int levels=high?7:8;
    #pragma unroll
    for(int i=0;i<levels;++i) {
        __syncthreads();
        int log=inverse?i:levels-1-i;
        unsigned h=1u<<(log+(high?4:0));
        #pragma unroll
        for(unsigned j=lane;j<1024;j+=256) {
            unsigned k=2*j-(j&(h-1));
            unsigned group=high ? k/(2*h) : (base+k)/(2*h);
            unsigned e=__brev((1u<<(levels-1-log+(high?0:7)))+group)>>17;
            auto w=r->psi[t][inverse ? 65536-e : e];
            V u=a[k],v=a[k+h];
            if(!inverse) v=mul32(v,w,m);
            V sum=u+v,diff=u+m-v;
            sum=sum>=m ? sum-m : sum;
            diff=diff>=m ? diff-m : diff;
            if(inverse) diff=mul32(diff,w,m);
            a[k]=sum;
            a[k+h]=diff;
        }
    }
    __syncthreads();
    #pragma unroll
    for(unsigned k=lane;k<2048;k+=256) {
        V z=a[k];
        if(inverse && high) z=mul32(z,r->invN[t],m);
        x[high ? (k>>4)*256+(k&15) : k]=z;
    }
}
#endif

// Validate before the narrowing conversion, also on the host path.
// Every supported transform uses sixteen blocks per active tower.
template<size_t towers>
inline unsigned transformBlocks(int count) {
    static_assert(towers==2 || towers==15 || towers==30);
    if(count<0 || size_t(count)>0x7fffffffU/(16*towers))
        throw std::invalid_argument("invalid calendar NTT grid");
    return unsigned(size_t(count)*towers*16);
}

template<size_t towers>
inline void transform(const R *r, V *x, int count, bool inverse) {
    const unsigned blocks=transformBlocks<towers>(count);
    if(!blocks) return;
#ifdef __CUDACC__
    if(inverse) {
        pass<true,false,towers><<<blocks,256>>>(r,x);
        pe::checked(cudaGetLastError());
        pass<true,true,towers><<<blocks,256>>>(r,x);
    } else {
        pass<false,true,towers><<<blocks,256>>>(r,x);
        pe::checked(cudaGetLastError());
        pass<false,false,towers><<<blocks,256>>>(r,x);
    }
    pe::checked(cudaGetLastError());
#else
    size_t pairs = size_t(count)*towers*(n/2);
    for (unsigned s = 0; s < 15; ++s) {
        if (inverse) submit(Butterfly<true,towers>{r,x,s},pairs);
        else submit(Butterfly<false,towers>{r,x,14-s},pairs);
    }
    finish();
#endif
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
#ifdef __CUDA_ARCH__
        // Calendar bases are strictly decreasing (checked at startup).
        #pragma unroll
        for(int t=0;t<30;++t) {
            V a=x[src+t*n];
            v[t]=first<0 ? a : mul32(a,r->weight[first+d][t],r->q[t]);
        }
        #pragma unroll
        for(int t=29;t>=15;--t) {
            V q=r->q[t], a=v[t];
            int centered=int(a)-int(a>q/2 ? q : 0);
            #pragma unroll
            for(int u=0;u<t;++u) {
                V m=r->q[u];
                // Shoup accepts noncanonical operands less than 2^32.
                v[u]=mul32(v[u]+m-centered,r->inv[t][u],m);
            }
        }
#else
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
#endif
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

}
inline void digits(const R *r, const V *x, V *y, int count, int first=0, int width=30) {
    if (count < 0 || width < 1 || width > 30 || first < 0 || first > 30-width)
        throw std::invalid_argument("invalid digit tile");
    packed::submit(packed::Digits{r,x,y,first,width},size_t(count)*packed::n,width);

}
} // namespace explut::calendar
