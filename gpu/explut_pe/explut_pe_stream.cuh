#pragma once
#include "calendar_ring.cuh"
#include "calendar_sampler.cuh"
#include <cstdio>
#include <vector>
#include <array>
#include <functional>
#include <limits>
#include <utility>

// A deterministic replay harness. Uniform public draws are made in NTT
// order. Only the producer of a ciphertext tile has access to Enc coins.
// All persistent extension-key coordinates use a separate replay stream.
namespace explut::calendar {
using pre::I;
using pre::U;
using pre::Q;
using pre::CDT;
constexpr size_t N=32768, L=15, P=N*L, T=30, J=60, M=265, A=M+T;
constexpr int W=256, H=45;
constexpr I cutoff=2610114297LL;
static_assert(W*(A+H*J+T+1)+J==774716);
static_assert(sizeof(size_t)==8);
inline void require(bool v,const char *msg) {
    if (!v) throw std::runtime_error(msg);
}
PRE_HD inline int group(int e) { return 1+256*(e&255); }
PRE_HD inline int dateTable(int step,int index) {
    int x=index/8,z=index%8;
    if (!step) return z ? 6 : x==1 ? 2 : x==2 ? 5 : x==3 ? 1 : 6;
    int last=z<3 ? 31 : 34-z;
    return z>=6 || x<1 || x>last || ((z==0 || z==2) && x<15)
        || ((z==0 || z==1) && x>15);
}
inline int predicate(int month,int day) {
    return dateTable(1,8*day+dateTable(0,8*month));
}
inline int shift(int pkg) {
    return pkg<2 ? 0 : pkg<17 ? pkg-1 : (pkg-16)*16;
}
inline std::array<int,H> helpers() {
    std::array<int,H> result{};
    int h=0;
    for(int i=1;i<W;++i) if(i<16 || i>240 || !(i%16)) result.at(h++)=i;
    require(h==H,"helper count");
    return result;
}

// Managed tiles are released at the end of each contraction. Track live
// allocations independently of cudaMemGetInfo (managed pages may migrate).
inline size_t live=0, peak=0;
template<class Z> struct Tile {
    Z *p=nullptr;
    size_t size;
    explicit Tile(size_t n):size(n) {
        require(n && n<=((size_t(12)<<30)-live)/sizeof(Z),"tile budget");
#ifdef __CUDACC__
        pe::checked(cudaMallocManaged(&p,n*sizeof(Z)));
#else
        p=new Z[n];
#endif
        live+=size*sizeof(Z);
        peak=std::max(peak,live);
    }
    Tile(const Tile &)=delete;
    Tile &operator=(const Tile &)=delete;
    Tile(Tile &&other) noexcept:p(other.p),size(other.size) { other.p=nullptr; }
    ~Tile() {
        if(!p) return;
        live-=size*sizeof(Z);
#ifdef __CUDACC__
        cudaFree(p);
#else
        delete[] p;
#endif
    }
    void clear() {
#ifdef __CUDACC__
        pe::checked(cudaMemset(p,0,size*sizeof(Z)));
        pe::checked(cudaDeviceSynchronize());
#else
        std::fill_n(p,size,Z{});
#endif
    }
};
struct Block:Tile<V> {
    explicit Block(size_t n):Tile<V>(n*P) {}
    V *operator[](size_t j) const { return p+j*P; }
};
template<class Job> inline void apply(size_t n,Job job) {
    require(n<=size_t(INT32_MAX),"launch size");
#ifdef __CUDACC__
    pe::execute<<<(n+127)/128,128>>>(job,int(n));
    pe::checked(cudaGetLastError());
    pe::checked(cudaDeviceSynchronize());
#else
#ifdef _OPENMP
#pragma omp parallel for schedule(static) if(n>=32768)
#endif
    for (size_t i=0;i<n;++i) job(i);
#endif
}
PRE_HD inline U mix(U x) {
    x+=0x9e3779b97f4a7c15ULL;
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
// Each stream uses a distinct domain tag and a polynomial index. Rejections
// cannot shift another coefficient's tape. These are regression coins only.
PRE_HD inline U stream(U seed,U tag,U index=0) {
    return mix(seed^mix((tag<<48)+index));
}
PRE_HD inline U remainder(U x,U q) {
#ifdef __CUDA_ARCH__
    U y;
    asm("rem.u64 %0, %1, %2;":"=l"(y):"l"(x),"l"(q));
    return y;
#else
    return x%q;
#endif
}
struct peSetupUniform {
    const R *r; V *out; U seed; int towers; int *bad;
    PRE_HD void operator()(size_t i) const {
        U m=r->q[(i/N)%towers], limit=remainder(U(0)-m,m);
        for(int k=0;k<128;++k) {
            U x=mix(seed+i*128+k);
            if(x>=limit) {out[i]=remainder(x,m);return;}
        }
#ifdef __CUDA_ARCH__
        atomicExch(bad,1);
#else
        *bad=1;
#endif
    }
};
struct Tables {
    U weights[70];
    CDT trap,key,chi;
    V aux[L], invW[L];
};
struct peKeyGenDraw {
    const CDT *cdt; const U *weights; I *out; U seed; I bound; int *bad;
    PRE_HD void operator()(size_t i) const {
        U offset=seed+384*i;
        for(int k=0;k<128;++k) {
            U base=offset+3*k;
            U triple[]={mix(base),mix(base+1),mix(base+2)};
            pre::Tape tape{triple,3,0};
            I z;
            if(cdt->draw(tape,weights,z)) {
                if(z>=-bound && z<=bound) {
                    if(out) out[i]=z;
                    return;
                }
                break;
            }
        }
#ifdef __CUDA_ARCH__
        atomicExch(bad,1);
#else
#ifdef _OPENMP
#pragma omp atomic write
#endif
        *bad=1;
#endif
    }
};
struct peEncSigned {
    const R *r; V *dst; const I *src; int towers;
    PRE_HD void operator()(size_t i) const {
        size_t poly=i/(towers*N);
        I z=src[poly*N+i%N];
        U m=r->q[i/N%towers],v=remainder(z<0 ? -U(z) : U(z),m);
        dst[i]=z<0 && v ? m-v : v;
    }
};
// A batch of slot-wise dot products, optionally with one automorphism on
// each left operand. Inputs are contiguous except for broadcast stride zero.
struct peMulSlots {
    const R *r; V *dst; const V *x,*y;
    size_t sx,sy; int k,towers,sign,e; bool reset;
    PRE_HD void operator()(size_t i) const {
        int l=i/N%towers;
        size_t span=N*towers,b=i/span,a=i%span;
        size_t u=e ? a-a%N+R::slot(a%N,group(e)) : a;
        U sum=0;
        for(int j=0;j<k;++j) {
            U v=x[b*sx+u+j*span];
            sum=y ? r->macSlot(sum,v,y[b*sy+a+j*span],l) : v;
        }
        U v=reset ? 0 : dst[i],m=r->q[l];
        dst[i]=sign<0 ? R::diff(v,sum,m) : R::reduce(v+sum,m);
    }
};
struct peSetupEmbed {
    const R *r; const Tables *tables; V *out; const V *a,*down; int first;
    PRE_HD void operator()(size_t i) const {
        int l=i/N%L;
        U m=r->q[l];
        size_t j=i/P;
        U x=a[i];
        if(first+int(j)>=int(M)) {
            int d=first+int(j)-int(M);
            x=R::diff(r->weight[d][l].w,x,m);
        }
        size_t idx=2*j*P+i%P;
        out[idx]=r->macSlot(out[idx],tables->aux[l],R::diff(x,down[i],m),l);
    }
};
struct peEncPayload {
    const R *r; V *dst; const V *s; int e,move,sign,first;
    PRE_HD void operator()(size_t i) const {
        int j=first+int(i/P),l=i/N%L;
        U g=r->weight[j%T][l].w,m=r->q[l];
        if(!g) return;
        size_t a=i%N;
        U v=j<int(T) ? s[l*N+R::slot(a,group(e))] : 1;
        U x=r->macSlot(0,v,g,l);
        if(move) x=R::times(x,r->psi[l][((2*reverseBits(a,N)+1)*move)%(2*N)],m);
        dst[i]=sign>0 ? R::reduce(dst[i]+x,m) : R::diff(dst[i],x,m);
    }
};
struct peEncDelta {
    const R *r; const Tables *t; V *ct; const V *d,*s;
    PRE_HD void operator()(size_t i) const {
        int l=i/N%L;
        size_t j=i/P,idx=2*j*P+i%P;
        U z=r->macSlot(0,d[(j/2)*P+i%P],t->aux[l],l);
        if(!(j&1)) z=r->macSlot(0,s[i%P],z,l);
        ct[idx]=R::diff(ct[idx],z,r->q[l]);
    }
};
struct peDecLut {
    const R *r; const Tables *t; V *v; int step,e;
    PRE_HD void operator()(size_t l) const {
        U m=r->q[l];
        for(int u=0;u<W;++u) {
            int z=dateTable(step,u);
            unsigned a=unsigned((step ? 0 : z)-group(e)*u)&(2*N-1);
            V &x=v[l*N+a%N];
            U y=step && !z ? 0 : t->invW[l];
            x=a>=N ? R::diff(x,y,m) : R::reduce(x+y,m);
        }
    }
};
struct peDecGadget {
    const R *r; V *dst; const V *v; int d;
    PRE_HD void operator()(size_t i) const {
        int l=i/N;
        dst[i]=R::times(v[i],r->weight[d][l],r->q[l]);
    }
};
struct peKeyGenCorrection {
    const R *r; V *dst; const V *v;
    PRE_HD void operator()(size_t i) const {
        int l=i/N;
        U x=dst[i];
        for(int d=2*l;d<2*l+2;++d) x=r->macSlot(x,v[d*P+i],r->weight[d][l].w,l);
        dst[i]=x;
    }
};
// Reconstruct a signed convolution in the first two q towers. Before
// calling this kernel the coefficient bounds imply |T*z| < q0*q1/2.
struct peKeyGenLift {
    const R *r; const V *v; I *x;
    PRE_HD void operator()(size_t i) const {
        size_t a=i/N*P+i%N;
        U m=r->q[0],n=r->q[1],u=v[a];
        U k=R::times(R::diff(v[a+N],R::reduce(u,n),n),r->inv[0][1],n);
        U z=u+k*m;
        x[i]+=z>m*n/2 ? -I(m*n-z) : I(z);
    }
};

struct Public {
    U seed;
    std::vector<V> anchor; // first Q row in coefficient order
};
struct Key {
    U seed;
    std::vector<I> anchors; // before the per-row automorphism
};
struct Cipher {
    // Enc owns the closure state. Dec can request only encrypted columns.
    std::function<void(V*,int)> helper;
    std::function<void(V*,int)> bottom;
    std::function<void(V*,int,int)> compact;
    std::function<void(V*,int,int)> anchor;
    std::function<void(V*)> message;
};
template<class Z> inline U digest(const Z *x,size_t n) {
    U h=14695981039346656037ULL;
    for(size_t i=0;i<n;++i) h=(h^U(x[i]))*1099511628211ULL;
    return h;
}
struct Engine {
    std::unique_ptr<R,pe::Release<R>> ring=pe::buffer<R>();
    std::unique_ptr<Tables,pe::Release<Tables>> tables=pe::buffer<Tables>();
    R *r=ring.get();
    Tables *t=tables.get();
    pre::Pair sigma,trap,gadget;
    const std::array<int,H> indices=helpers();
    Engine(const U *q,const U *p,const U *w,pre::Pair s,pre::Pair a,pre::Pair g):
        sigma(s),trap(a),gadget(g) {
        r->init(q,p);
        std::copy_n(w,70,t->weights);
        require(t->trap.init({},Q{a,false,false},w) && t->key.init({},Q{s,false,false},w)
             && t->chi.init({},Q::raw(3,3504881374004814807ULL),w),"CDT");
        for(size_t i=0;i<L;++i) {
            U v=1;
            for(size_t j=0;j<L;++j) v=v*p[j]%q[i];
            t->aux[i]=v;
            t->invW[i]=((W-1)*q[i]+1)/W;
        }
    }
    void uniform(V *dst,int n,U seed,bool big=false) const {
        Tile<int> bad(1);
        bad.clear();
        apply(n*P*(big?2:1),peSetupUniform{r,dst,seed,big?30:15,bad.p});
        require(!*bad.p,"uniform abort");
    }
    void draw(I *dst,int n,U seed,const CDT &table,I bound) const {
        Tile<int> bad(1);
        bad.clear();
        apply(n*N,peKeyGenDraw{&table,t->weights,dst,seed,bound,bad.p});
        require(!*bad.p,"CDT abort or cutoff");
    }
    void encode(V *v,const I *a,int count,bool big=false) const {
        apply(count*P*(big?2:1),peEncSigned{r,v,a,big?30:15});
        ntt(r,v,count,false,big);
    }
    void noise(V *v,int count,U seed,bool big=false,bool key=false) const {
        Tile<I> a(count*N);
        draw(a.p,count,seed,key?t->key:t->chi,key?cutoff:31);
        encode(v,a.p,count,big);
    }
    // Output, inputs and strides are measured in whole polynomials.
    void op(V *dst,const V *x,int count,int sign=1,int e=0,bool reset=false,bool big=false) const {
        size_t span=big ? 2*P : P;
        apply(count*span,peMulSlots{r,dst,x,nullptr,span,0,1,big?30:15,sign,e,reset});
    }
    void dot(V *dst,const V *x,const V *y,int k,int sign=1,int e=0,bool reset=false) const {
        apply(P,peMulSlots{r,dst,x,y,0,0,k,15,sign,e,reset});
    }
    void encrypt(V *dst,const V *s,const V *a,int count,bool big=false,int sign=1) const {
        size_t span=big ? 2*P : P;
        apply(count*span,peMulSlots{r,dst,s,a,0,span,1,big?30:15,sign,0,false});
    }
    void helper(const Public &pk,V *out,int row,int e) const {
        uniform(out,J,stream(pk.seed,10+row,e));
    }
    void top(const Public &pk,V *out,int pkg) const {
        int e=shift(pkg);
        if(!e) uniform(out,J,stream(pk.seed,12,pkg));
        else {
            Block a(J);
            helper(pk,a.p,0,W-e);
            op(out,a.p,J,1,e,true);
        }
    }
    void compact(const Public &pk,V *out,int row,int pkg,int j) const {
        uniform(out,2*T,stream(pk.seed,13+row,pkg*J+j),true);
    }
    void setup(U seed,Public &pk,std::vector<I> &master) const {
        pk.seed=stream(seed,1);
        master.resize(M*T*N);
        pk.anchor.resize(2*A*P);
        Block left(M);
        uniform(left.p,M,stream(seed,2));
        Block right(T);
        right.clear();
        for(size_t i=0;i<M;++i) {
            Tile<I> a(T*N);
            draw(a.p,T,stream(seed,3,i),t->trap,48);
            std::copy_n(a.p,T*N,master.data()+i*T*N);
            Block v(T);
            encode(v.p,a.p,T);
            encrypt(right.p,left[i],v.p,T);
        }
        for(int j=0;j<int(A);++j) {
            Block u(2),d(1);
            uniform(u.p,1,stream(seed,4,j),true);
            project(r,u.p,d.p,1);
            ntt(r,d.p,1,false);
            ntt(r,u.p,1,false,true);
            apply(P,peSetupEmbed{r,t,u.p,j<int(M)?left[j]:right[j-M],d.p,j});
            ntt(r,u.p,1,true,true);
            std::copy_n(u.p,2*P,pk.anchor.data()+2*j*P);
        }
    }
    // The compact producer sees no BP or key. Its randomness is indexed by
    // package and column, so repeated reads reproduce identical ciphertext.
    Cipher enc(const Public &pk,U seed,int month,int day,bool message) const {
        require(unsigned(month)<32 && unsigned(day)<32,"calendar symbols");
        auto s=std::make_shared<Block>(2);
        Tile<I> a(N);
        for(size_t i=0;i<N;++i) {
            U x=0;
            for(int j=0;j<128 && !x;++j) x=mix(stream(seed,20)+128*i+j);
            require(x!=0,"ternary abort");
            a.p[i]=I(x%3)-1;
        }
        encode(s->p,a.p,1,true);
        Cipher ct;
        ct.helper=[=,&pk](V *v,int e) {
            Block b(J);
            noise(v,J,stream(seed,21,e));
            helper(pk,b.p,1,e);
            op(v,b.p,J);
            helper(pk,b.p,0,e);
            encrypt(v,s->p,b.p,J);
            apply(J*P,peEncPayload{r,v,s->p,e,0,-1,0});
        };
        auto h=ct.helper;
        ct.bottom=[=,&pk](V *v,int pkg) {
            int e=shift(pkg);
            Block b(J);
            if(e) {
                Block y(J);
                h(y.p,W-e);
                helper(pk,b.p,1,W-e);
                op(b.p,y.p,J,-1);
                op(v,b.p,J,1,e,true);
            } else {
                noise(v,J,stream(seed,22,pkg));
                top(pk,b.p,pkg);
                encrypt(v,s->p,b.p,J,false,-1);
                apply(J*P,peEncPayload{r,v,s->p,0,8*(pkg?day:month),1,0});
            }
        };
        auto bot=ct.bottom;
        ct.compact=[=,&pk](V *v,int pkg,int j) {
            Block b(4*T),u(2);
            op(u.p,s->p,1,1,shift(pkg),true,true);
            noise(v,2*T,stream(seed,23,pkg*J+j),true);
            compact(pk,b.p,1,pkg,j);
            op(v,b.p,2*T,1,0,false,true);
            compact(pk,b.p,0,pkg,j);
            encrypt(v,u.p,b.p,2*T,true);
            Block bottom(J),d(T);
            bot(bottom.p,pkg);
            ntt(r,bottom[j],1,true);
            digits(r,bottom[j],d.p,1);
            ntt(r,d.p,T,false);
            apply(2*T*P,peEncDelta{r,t,v,d.p,u.p});
        };
        ct.anchor=[=,&pk](V *v,int first,int count) {
            // Fixed coordinate seeds irrespective of the consumer tile size.
            Block b(2*count);
            for(int i=0;i<count;++i) {
                noise(v+2*i*P,1,stream(seed,24,first+i),true);
                uniform(b[2*i],1,stream(pk.seed,15,first+i),true);
            }
            op(v,b.p,count,1,0,false,true);
            std::copy_n(pk.anchor.data()+2*first*P,2*count*P,b.p);
            ntt(r,b.p,count,false,true);
            encrypt(v,s->p,b.p,count,true);
        };
        ct.message=[=,&pk](V *v) {
            Block b(1);
            noise(v,1,stream(seed,25));
            uniform(b.p,1,stream(pk.seed,16));
            encrypt(v,s->p,b.p,1);
            uniform(b.p,1,stream(pk.seed,17));
            op(v,b.p,1);
            if(message) {
                b.clear();
                for(size_t l=0;l<L;++l) b.p[l*N]=(r->q[l]+1)/2;
                ntt(r,b.p,1,false);
                op(v,b.p,1);
            }
        };
        return ct;
    }

    // Internal matrices stay in slot order. The optional third row is
    // online only. EvalCT recomputes the two public rows without the MSK.
    void product(const Public &pk,const Cipher *ct,const Block &src,Block &dst,int pkg) const {
        int rows=ct?3:2;
        Block hi(2*T*T),tmp(T);
        for(int side=0;side<2;++side) {
            op(tmp.p,src[side*J+T],T,1,0,true);
            ntt(r,tmp.p,T,true);
            digits(r,tmp.p,hi[side*T*T],T);
        }
        ntt(r,hi.p,2*T*T,false);
        Block a(J),b(J);
        top(pk,a.p,pkg);
        ntt(r,a.p,J,true);
        if(ct) { ct->bottom(b.p,pkg); ntt(r,b.p,J,true); }
        Block v(4*T),expanded(2*5*T);
        for(int j=0;j<int(J);++j) {
            digits(r,a[j],tmp.p,1);
            ntt(r,tmp.p,T,false);
            for(int row=0;row<rows;++row)
                dot(dst[row*J+j],src[row*J],tmp.p,T,1,0,true);
            if(ct) {
                digits(r,b[j],tmp.p,1);
                ntt(r,tmp.p,T,false);
                dot(dst[2*J+j],src[2*J+T],tmp.p,T);
            }
            for(int row=0;row<rows;++row) {
                if(row==2) ct->compact(v.p,pkg,j);
                else compact(pk,v.p,row,pkg,j);
                ntt(r,v.p,2*T,true,true);
                for(int d=0;d<int(T);d+=5) {
                    project(r,v[4*d],expanded.p,10,0,T);
                    ntt(r,expanded.p,10*T,false);
                    for(int k=0;k<10;++k)
                        dot(dst[row*J+j],expanded[k*T],hi[((k&1)*T+d+k/2)*T],T);
                }
            }
        }
    }
    Block branch(const Public &pk,const Cipher *ct,const Block &prev,int pkg) const {
        int e=shift(pkg),rows=ct?3:2;
        Block y(rows*J);
        if(!e) { product(pk,ct,prev,y,pkg); return y; }
        Block x(rows*J);
        op(x.p,prev.p,rows*J,1,e,true);
        product(pk,ct,x,y,pkg);
        Block h(rows*J),d(J);
        helper(pk,h.p,0,e);
        helper(pk,h[J],1,e);
        if(ct) ct->helper(h[2*J],e);
        ntt(r,y.p,2*J,true);
        for(int j=0;j<int(J);++j) {
            digits(r,y[j],d.p,1);
            digits(r,y[J+j],d[T],1);
            ntt(r,d.p,J,false);
            for(int row=0;row<rows;++row) {
                if(row==2) op(x[2*J+j],y[2*J+j],1,1,0,true);
                dot(x[row*J+j],h[row*J],d.p,J,1,0,row!=2);
            }
        }
        return x;
    }
    void lut(const Block &x,Block &out,int rows,int step,int e) const {
        Block v(1),g(1),d(2);
        v.clear();
        apply(L,peDecLut{r,t,v.p,step,e});
        for(int j=0;j<int(T);++j) {
            apply(P,peDecGadget{r,g.p,v.p,j});
            // A gadget column has support in just one source tower.
            int first=j&~1;
            digits(r,g.p,d.p,1,first,2);
            ntt(r,d.p,2,false);
            for(int k=0;k<rows*2;++k) dot(out[k*T+j],x[k*T+first],d.p,2);
        }
    }
    Block evaluate(const Public &pk,const Cipher *ct=nullptr) const {
        int rows=ct?3:2;
        Block state(rows*J);
        helper(pk,state.p,0,0);
        helper(pk,state[J],1,0);
        if(ct) ct->helper(state[2*J],0);
        for(int step=0;step<2;++step) {
            Block root=branch(pk,ct,state,step);
            state.clear();
            // Depth-first traversal retains the root and just one low
            // digit. No W-sized collection of routed matrices is resident.
            for(int lo=0;lo<16;++lo) {
                auto visit=[&](const Block &parent) {
                    lut(parent,state,rows,step,lo);
                    for(int hi=1;hi<16;++hi) {
                        Block leaf=branch(pk,ct,parent,16+hi);
                        lut(leaf,state,rows,step,lo+16*hi);
                    }
                };
                if(lo) visit(branch(pk,ct,root,1+lo));
                else visit(root);
                std::printf("Eval%s step=%d low=%d complete\n",ct?"CT":"PK",step,lo);
            }
        }
        return state;
    }
    // Contract extension coordinates in the same order on both paths.
    // The helper gadget at row i-e contributes positively to target i.
    void extension(const Public &pk,const Cipher *ct,const Block &out,const Block &dc,
                   U seed,int i,V *sum) const {
        Block h(J),key(J),b(J);
        for(int e:indices) {
            noise(key.p,J,stream(seed,30,i*W+e),false,true);
            if(ct) {
                ct->helper(h.p,e);
                helper(pk,b.p,1,e);
                op(h.p,b.p,J,-1);
                dot(sum,h.p,key.p,J,-1,i);
                b.clear();
                apply(P,peKeyGenCorrection{r,b.p,key[T]});
                op(sum,b.p,1,-1);
            } else {
                helper(pk,h.p,0,e);
                dot(sum,h.p,key.p,J,-1,i);
                noise(key.p,J,stream(seed,30,((i+W-e)%W)*W+e),false,true);
                apply(P,peKeyGenCorrection{r,sum,key.p});
            }
        }
        noise(key.p,T,stream(seed,31,i),false,true);
        dot(sum,dc.p,key.p,T,-1,i);
        if(!ct) {
            noise(key.p,1,stream(seed,32,i),false,true);
            op(sum,key.p,1,-1);
        }
        if(!i) {
            noise(key.p,J,stream(seed,33),false,true);
            if(ct) {
                dot(sum,out[2*J],key.p,J,-1);
                dot(sum,out[J],key.p,J);
            } else dot(sum,out.p,key.p,J,-1);
        }
    }
    void preimage(const std::vector<I> &ms,Spectral &spectral,const Block &a,
                  const V *target,U seed,I *anchor) const {
        std::array<U,L> primes;
        std::copy_n(r->q,L,primes.data());
        std::vector<U> v(P);
        Tile<I> x(A*N),z(T*N);
        spectral.perturb(stream(seed,34),x.p);
        Block residual(1),p(A);
        op(residual.p,target,1,1,0,true);
        encode(p.p,x.p,A);
        dot(residual.p,a.p,p.p,A,-1);
        ntt(r,residual.p,1,true);
        std::copy_n(residual.p,P,v.data());
        spectral.gadget(stream(seed,35),primes.data(),v.data(),z.p);
        for(size_t k=0;k<T*N;++k) {
            require(z.p[k]>=-1000000 && z.p[k]<=1000000,"gadget lift bound");
            x.p[M*N+k]+=z.p[k];
        }
        require(2ULL*48*1000000*T*N<primes[0]*primes[1],"CRT lift capacity");
        Block g(T),row(T),acc(1);
        encode(g.p,z.p,T);
        Tile<I> signedRow(T*N);
        for(size_t j=0;j<M;++j) {
            std::copy_n(ms.data()+j*T*N,T*N,signedRow.p);
            encode(row.p,signedRow.p,T);
            dot(acc.p,row.p,g.p,T,1,0,true);
            ntt(r,acc.p,1,true);
            apply(N,peKeyGenLift{r,acc.p,x.p+j*N});
        }
        for(size_t k=0;k<A*N;++k)
            require(x.p[k]>=-cutoff && x.p[k]<=cutoff,"anchor cutoff");
        encode(p.p,x.p,A);
        dot(residual.p,a.p,p.p,A,1,0,true);
        op(residual.p,target,1,-1);
        require(std::all_of(residual.p,residual.p+P,[](V v){return !v;}),"preimage equation");
        std::copy_n(x.p,A*N,anchor);
    }
    Key keyGen(const Public &pk,const std::vector<I> &ms,U seed) const {
        auto out=evaluate(pk);
        Block a(A),dc(T),v(2),sum(1),target(1);
        for(size_t j=0;j<A;++j) {
            std::copy_n(pk.anchor.data()+2*j*P,2*P,v.p);
            project(r,v.p,a[j],1);
            if(!j) project(r,v.p,dc.p,1,0,T);
        }
        ntt(r,a.p,A,false);
        ntt(r,dc.p,T,false);
        Spectral spectral(ms.data(),t->weights,sigma,trap,gadget);
        Key key{seed,std::vector<I>(W*A*N)};
        for(int i=0;i<W;++i) {
            if(i) sum.clear();
            else uniform(sum.p,1,stream(pk.seed,16));
            extension(pk,nullptr,out,dc,seed,i,sum.p);
            op(target.p,sum.p,1,1,W-i,true);
            preimage(ms,spectral,a,target.p,stream(seed,36,i),key.anchors.data()+i*A*N);
            std::printf("KeyGen row=%d equation verified\n",i);
        }
        return key;
    }
    bool dec(const Public &pk,const Key &key,const Cipher &ct) const {
        auto out=evaluate(pk,&ct);
        Block a(A),dc(T),v(2),u(2),d(T),phase(1),b(1);
        ct.message(phase.p);
        uniform(b.p,1,stream(pk.seed,17));
        op(phase.p,b.p,1,-1);
        for(size_t j=0;j<A;++j) {
            ct.anchor(v.p,j,1);
            uniform(u.p,1,stream(pk.seed,15,j),true);
            ntt(r,v.p,1,true,true);
            ntt(r,u.p,1,true,true);
            project(r,v.p,a[j],1);
            project(r,u.p,d.p,1);
            op(a[j],d.p,1,-1);
            if(!j) {
                project(r,v.p,dc.p,1,0,T);
                project(r,u.p,d.p,1,0,T);
                op(dc.p,d.p,T,-1);
            }
        }
        ntt(r,a.p,A,false);
        ntt(r,dc.p,T,false);
        Block k(A);
        Tile<I> x(A*N);
        for(int i=0;i<W;++i) {
            std::copy_n(key.anchors.data()+i*A*N,A*N,x.p);
            encode(k.p,x.p,A);
            dot(b.p,a.p,k.p,A,1,0,true);
            op(phase.p,b.p,1,-1,i);
            extension(pk,&ct,out,dc,key.seed,i,phase.p);
        }
        ntt(r,phase.p,1,true);
        auto coeff=std::make_unique<R::Poly>();
        for(size_t l=0;l<L;++l) coeff->a[l][0]=phase.p[l*N];
        std::printf("phase=%016llx ",(unsigned long long)digest(phase.p,P));
        return r->decode(*coeff);
    }
};
} // namespace explut::calendar
