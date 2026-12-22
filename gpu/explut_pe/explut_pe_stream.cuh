#pragma once
#include "calendar_ring.cuh"
#include "calendar_sampler.cuh"
#include <cstdio>
#include <vector>
#include <array>
#include <functional>
#include <limits>
#include <optional>
#include <utility>

// In-process handles only. The engine and immutable PK must outlive their producers.
// Use tape::Input(store,id) for Setup, KeyGen and Enc. Dec takes no coins.
// Integer arguments preserve the deterministic regression schedule.
namespace explut::calendar {
using pre::I;
using pre::U;
using pre::Q;
using pre::CDT;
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

// For n=32768, 257^e mod 65536 = 1+256*e. Thus the ascending
// exponents above have exactly the order of Params.helperIndices.
inline U rankOf(int e) {
    static const auto list=helpers();
    const auto it=std::find(list.begin(),list.end(),e);
    require(it!=list.end(),"invalid helper exponent");
    return it-list.begin();
}

// The default stream orders device work, including tile reuse. Transfers
// at CPU consumption points synchronize all preceding producers.
template<class Z> inline void upload(Z *dst,const Z *src,size_t n) {
#ifdef __CUDACC__
    pe::checked(cudaMemcpy(dst,src,n*sizeof(Z),cudaMemcpyHostToDevice));
#else
    std::copy_n(src,n,dst);
#endif
}
template<class Z> inline void download(Z *dst,const Z *src,size_t n) {
#ifdef __CUDACC__
    pe::checked(cudaMemcpy(dst,src,n*sizeof(Z),cudaMemcpyDeviceToHost));
#else
    std::copy_n(src,n,dst);
#endif
}
template<class Z> inline std::vector<Z> readback(const Z *p,size_t n) {
    std::vector<Z> v(n);
    download(v.data(),p,n);
    return v;
}
inline size_t live=0, peak=0;
template<class Z> struct Tile {
    Z *p=nullptr;
    size_t size;
    explicit Tile(size_t n):size(n) {
        require(n && n<=((size_t(12)<<30)-live)/sizeof(Z),"tile budget");
#ifdef __CUDACC__
        pe::checked(cudaMallocAsync(&p,n*sizeof(Z),0));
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
        cudaFreeAsync(p,0);
#else
        delete[] p;
#endif
    }
    void clear() {
#ifdef __CUDACC__
        pe::checked(cudaMemsetAsync(p,0,size*sizeof(Z)));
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
// Batched companion slices [column][one compact component]. Map
// back to the original column-local coin coordinate before sampling.
struct Slice {
    int k=-1,tag=0,pkg=0;
    PRE_HD U base(U seed,size_t i,size_t span,U stride) const {
        return k<0 ? seed+i*stride :
            stream(seed,tag,pkg*J+i/span)+stride*(k*span+i%span);
    }
};
struct IndexedUniform {
    const R *r;
    V *out;
    int towers;
    PRE_HD int operator()(U i,const U *words) const {
        unsigned l=i/N%towers;
        U x=*words,m=r->q[l];
        if(x<r->rest[l]) return 1;
        if(out) out[i]=R::reduce(x-pre::mulhi(x,r->reciprocal[l])*m,m);
        return 0;
    }
};
struct IndexedSecret {
    I *out;
    PRE_HD int operator()(U i,const U *words) const {
        if(!*words) return 1; // 2^64 mod 3
        out[i]=I(*words%3)-1;
        return 0;
    }
};
struct IndexedDraw {
    const CDT *table;
    const U *weights;
    I *out;
    I bound;
    PRE_HD int operator()(U i,const U *words) const {
        I z;
        if(!spectral::attempt(*table,weights,words,z)) return 1;
        if(z < -bound || z > bound) return -1;
        if(out) out[i]=z;
        return 0;
    }
};
struct peSetupUniform {
    const R *r; V *out; U seed; int towers; int *bad; Slice slice{};
    PRE_HD void operator()(size_t i) const {
        unsigned l=(i/N)%towers;
        U m=r->q[l], limit=r->rest[l];
        U base=slice.base(seed,i,2*P,128);
        for(int k=0;k<128;++k) {
            U x=mix(base+k);
            if(x>=limit) {out[i]=R::reduce(x-pre::mulhi(x,r->reciprocal[l])*m,m);return;}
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
    const CDT *cdt; const U *weights; I *out; U seed; I bound; int *bad; Slice slice{};
    PRE_HD void operator()(size_t i) const {
        U offset=slice.base(seed,i,N,384);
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
            sum=y ? sum+v*y[b*sy+a+j*span] : v;
        }
        U v=reset ? 0 : dst[i],m=r->q[l];
        // k <= 295, m < 2^24, hence the exact sum fits in 57 bits.
        if(y) sum=R::reduce(sum-pre::mulhi(sum,r->reciprocal[l])*m,m);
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
    const R *r; const Tables *t; V *ct; const V *d,*s; int k;
    PRE_HD void operator()(size_t i) const {
        int l=i/N%L;
        size_t j=i/P,idx=2*j*P+i%P;
        U z=r->macSlot(0,d[i],t->aux[l],l);
        if(!(k&1)) z=r->macSlot(0,s[i%P],z,l);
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
        size_t a=i/N*2*N+i%N;
        U m=r->q[0],n=r->q[1],u=v[a];
        U k=R::times(R::diff(v[a+N],R::reduce(u,n),n),r->inv[0][1],n);
        U z=u+k*m;
        x[i]+=z>m*n/2 ? -I(m*n-z) : I(z);
    }
};

// One thread accumulates a 4-column rectangle for up to four
// parents at a fixed tower and frequency. 30 products fit in 53 bits.
template<int parents> struct peMulBatch {
    const R *r;
    V *out;
    const V *left,*right;
    PRE_HD void operator()(size_t i) const {
        size_t a=i%P,j=(i/P%15)*4,b=i/(P*15)*parents;
        U acc[parents][4]{};
        for(size_t k=0;k<T;++k) {
            V v[4];
            for(int c=0;c<4;++c) v[c]=right[((j+c)*T+k)*P+a];
            for(int h=0;h<parents;++h) {
                U w=left[((b+h)*T+k)*P+a];
                for(int c=0;c<4;++c) acc[h][c]+=w*v[c];
            }
        }
        U m=r->q[a/N],inv=r->reciprocal[a/N];
        for(int h=0;h<parents;++h) for(int c=0;c<4;++c) {
            V &dst=out[((b+h)*J+j+c)*P+a];
            U x=acc[h][c]+dst;
            dst=R::reduce(x-pre::mulhi(x,inv)*m,m);
        }
    }
};
using Family=std::vector<V>;
struct Cipher;
using Online=std::vector<Cipher>;
struct Public {
    tape::Input coins;
    std::vector<V> anchor; // first Q row in coefficient order
};
struct Key {
    tape::Input coins;
    Store<I> anchors; // before the per-row automorphism
    U hash=14695981039346656037ULL;
};
struct Cipher {
    // Enc owns the closure state. Dec can request only encrypted columns.
    bool indexed=false;
    std::function<void(V*,int)> helper;
    std::function<void(V*,int)> bottom;
    std::function<void(V*,int,int,const V*)> compact;
    std::function<void(V*,int,int)> anchor;
    std::function<void(V*)> message;
};
template<class Z> inline U digest(const Z *x,size_t n) {
    U h=14695981039346656037ULL;
    for(size_t i=0;i<n;++i) h=(h^U(x[i]))*1099511628211ULL;
    return h;
}
inline void checkAnchor(const I *v,U n) {
    for(U k=0;k<n;++k)
        if(v[k]<-cutoff || v[k]>cutoff) throw tape::AnchorCutoff("anchor cutoff");
}
// Each call owns just one output row. The initial perturbation was
// batched. On every retry the complete perturbation overwrites that row
// before any syndrome or gadget digit is formed, with the same target.
template<class Perturb,class Finish>
U completeColumn(const tape::Input &input,U row,bool ready,Perturb perturb,Finish finish) {
    for(U t=0;t<input.columnAttempts();++t) {
        const char *reason="perturbation exhaustion";
        try {
            if(t) perturb(t);
            if(t || ready) {
                finish(t);
                return t;
            }
        } catch(const tape::Exhausted &) {
            reason="sampler exhaustion";
        } catch(const tape::AnchorCutoff &) {
            reason="anchor cutoff";
        }
        if(input.regression())
            std::printf("Column row=%zu attempt=%zu start=%zu rejected: %s\n",
                size_t(row),size_t(t),size_t(input.columnBase(row,t)),reason);
    }
    throw tape::Abort("calendar column candidates exhausted");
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
        for(unsigned i=0;i<2*L;++i)
            require(r->q[i]<(1u<<24) && (!i || r->q[i]<r->q[i-1]),"calendar prime order");
#ifdef __CUDACC__
        cudaMemPool_t pool;
        int device;
        pe::checked(cudaGetDevice(&device));
        pe::checked(cudaDeviceGetDefaultMemPool(&pool,device));
        U retain=U(12)<<30;
        pe::checked(cudaMemPoolSetAttribute(pool,cudaMemPoolAttrReleaseThreshold,&retain));
#endif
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
    void uniform(V *dst,int n,U seed,bool big=false,Slice slice={}) const {
        Tile<int> bad(1);
        bad.clear();
        apply(n*P*(big?2:1),peSetupUniform{r,dst,seed,big?30:15,bad.p,slice});
        require(!readback(bad.p,1)[0],"uniform abort");
    }
    void draw(I *dst,int n,U seed,const CDT &table,I bound,Slice slice={}) const {
        Tile<int> bad(1);
        bad.clear();
        apply(n*N,peKeyGenDraw{&table,t->weights,dst,seed,bound,bad.p,slice});
        require(!readback(bad.p,1)[0],"CDT abort or cutoff");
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
    // FiniteCore.rns returns coefficients. The raw first anchor is
    // projected before the embedding NTT. All other consumers expect slots.
    void publicDraw(const tape::Input &input,V *dst,U n,U base,int tag,U index=0,
                    bool big=false,bool raw=false) const {
        if(!input.indexed()) {
            uniform(dst,n,stream(input.seed,tag,index),big);
            return;
        }
        spectral::indexed<1>(input,tape::Stage::Setup,base,n*P*(big?2:1),
                             IndexedUniform{r,dst,big?30:15});
        if(dst && !raw) ntt(r,dst,n,false,big);
    }
    // Setup and Enc must reject even if a lazy producer is never called.
    // Scan only the deferred regions, keeping no padded tape or PK/CT copy.
    void validatePublic(const tape::Input &input) const {
        require(input.indexed(),"expected indexed Setup");
        publicDraw(input,nullptr,A,tape::anchors+2*A*tape::narrow,15,0,true);
        publicDraw(input,nullptr,(tape::compact-tape::message)/tape::narrow,
                   tape::message,16);
        publicDraw(input,nullptr,2*tape::companions,tape::compact,13,0,true);
        if(input.regression()) spectral::measured.deferredSetup+=
            (tape::setupWords-tape::anchors-2*A*tape::narrow)/tape::ub;
    }
    void validateErrors(const tape::Input &input) const {
        spectral::indexed<3>(input,tape::Stage::Enc,tape::errors,
            (tape::encWords-tape::errors)/tape::db,IndexedDraw{&t->chi,t->weights,nullptr,31});
        if(input.regression()) spectral::measured.deferredEnc+=(tape::encWords-tape::errors)/tape::db;
    }
    void noiseAt(const tape::Input &input,V *dst,int n,U base,int tag,U index=0,
                 bool big=false,bool key=false) const {
        if(!input.indexed()) {
            noise(dst,n,stream(input.seed,tag,index),big,key);
            return;
        }
        Tile<I> values(n*N);
        // All extension blocks (including the terminal prefetch in KeyGen
        // and its replay in Dec) use this branch. Spectral columns never do.
        IndexedDraw job{key?&t->key:&t->chi,t->weights,values.p,key?cutoff:31};
        if(key && input.retriesExtension())
            spectral::indexed<3,1,true>(input,tape::Stage::KeyGen,base,n*N,job);
        else spectral::indexed<3>(input,key?tape::Stage::KeyGen:tape::Stage::Enc,base,n*N,job);
        encode(dst,values.p,n,big);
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
        U base=e ? tape::publicHelper(rankOf(e),row) : tape::init+row*J*tape::narrow;
        publicDraw(pk.coins,out,J,base,10+row,e);
    }
    void top(const Public &pk,V *out,int pkg) const {
        int e=shift(pkg);
        if(!e) publicDraw(pk.coins,out,J,tape::top+pkg*J*tape::narrow,12,pkg);
        else {
            Block a(J);
            helper(pk,a.p,0,W-e);
            op(out,a.p,J,1,e,true);
        }
    }
    void compact(const Public &pk,V *out,int row,int pkg,int k) const {
        if(!pk.coins.indexed()) {
            uniform(out,J,pk.coins.seed,true,Slice{k,13+row,pkg});
            return;
        }
        if(pk.coins.regression()) {
            U pos=row*tape::companions+tape::companion(pkg,0,k);
            spectral::generated<1,1,false,2*P>(pk.coins,tape::Stage::Setup,
                tape::compact+2*pos*tape::narrow,J*2*P,IndexedUniform{r,out,30});
        } else for(U j=0;j<J;++j) {
            U pos=row*tape::companions+tape::companion(pkg,j,k);
            publicDraw(pk.coins,out+2*j*P,1,tape::compact+2*pos*tape::narrow,13+row,0,true,true);
        }
        ntt(r,out,J,false,true);
    }
    void setup(tape::Input input,Public &result,std::vector<I> &ms) const {
        if(input.indexed()) validatePublic(input);
        Public pk;
        std::vector<I> master;
        pk.coins=input.indexed() ? input : tape::Input(stream(input.seed,1));
        master.resize(M*T*N);
        pk.anchor.resize(2*A*P);
        Block left(M);
        publicDraw(input,left.p,M,tape::left,2);
        Block right(T);
        right.clear();
        for(size_t i=0;i<M;++i) {
            Tile<I> a(T*N);
            if(input.indexed())
                spectral::indexed<3>(input,tape::Stage::Setup,i*T*tape::noise,T*N,
                    IndexedDraw{&t->trap,t->weights,a.p,std::numeric_limits<I>::max()});
            else draw(a.p,T,stream(input.seed,3,i),t->trap,48);
            download(master.data()+i*T*N,a.p,T*N);
            Block v(T);
            encode(v.p,a.p,T);
            encrypt(right.p,left[i],v.p,T);
        }
        for(int j=0;j<int(A);++j) {
            Block u(2),d(1);
            publicDraw(input,u.p,1,tape::anchors+2*j*tape::narrow,4,j,true,true);
            project(r,u.p,d.p,1);
            ntt(r,d.p,1,false);
            ntt(r,u.p,1,false,true);
            apply(P,peSetupEmbed{r,t,u.p,j<int(M)?left[j]:right[j-M],d.p,j});
            ntt(r,u.p,1,true,true);
            download(pk.anchor.data()+2*j*P,u.p,2*P);
        }
        result=std::move(pk);
        ms=std::move(master);
    }
    // The compact producer sees no BP or key. Its randomness is indexed by
    // package and column, so repeated reads reproduce identical ciphertext.
    Cipher enc(const Public &pk,tape::Input input,int month,int day,bool message) const {
        require(input.indexed()==pk.coins.indexed(),"mixed calendar coin modes");
        require(unsigned(month)<32 && unsigned(day)<32,"calendar symbols");
        auto s=std::make_shared<Block>(2);
        Tile<I> a(N);
        if(input.indexed()) {
            spectral::indexed<1>(input,tape::Stage::Enc,0,N,IndexedSecret{a.p});
            validateErrors(input);
        } else {
            std::vector<I> secret(N);
            for(size_t i=0;i<N;++i) {
                U x=0;
                for(int j=0;j<128 && !x;++j) x=mix(stream(input.seed,20)+128*i+j);
                require(x!=0,"ternary abort");
                secret[i]=I(x%3)-1;
            }
            upload(a.p,secret.data(),N);
        }
        encode(s->p,a.p,1,true);
        return producers(pk,input,month,day,message,s);
    }
    // Internal component shared with bounded tape probes. Inputs have
    // already passed the stage checks in enc().
    Cipher producers(const Public &pk,tape::Input input,int month,int day,bool message,
                     std::shared_ptr<Block> s) const {
        Cipher ct;
        ct.indexed=input.indexed();
        ct.helper=[=,&pk](V *v,int e) {
            Block b(J);
            noiseAt(input,v,J,e ? tape::encHelper+rankOf(e)*J*tape::noise : tape::encInit,21,e);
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
                noiseAt(input,v,J,tape::encTop+pkg*J*tape::noise,22,pkg);
                top(pk,b.p,pkg);
                encrypt(v,s->p,b.p,J,false,-1);
                apply(J*P,peEncPayload{r,v,s->p,0,8*(pkg?day:month),1,0});
            }
        };
        // The supplied bottom row is the coefficient-domain Enc output.
        ct.compact=[=,&pk](V *v,int pkg,int k,const V *bottom) {
            Block b(2*J),u(2),d(J);
            op(u.p,s->p,1,1,shift(pkg),true,true);
            Tile<I> error(J*N);
            if(input.regression()) {
                spectral::generated<3,1,false,N>(input,tape::Stage::Enc,
                    tape::encCompact+tape::companion(pkg,0,k)*tape::noise,J*N,
                    IndexedDraw{&t->chi,t->weights,error.p,31});
            } else if(input.indexed()) {
                for(U j=0;j<J;++j)
                    spectral::indexed<3>(input,tape::Stage::Enc,
                        tape::encCompact+tape::companion(pkg,j,k)*tape::noise,N,
                        IndexedDraw{&t->chi,t->weights,error.p+j*N,31});
            } else draw(error.p,J,input.seed,t->chi,31,Slice{k,23,pkg});
            encode(v,error.p,J,true);
            compact(pk,b.p,1,pkg,k);
            op(v,b.p,J,1,0,false,true);
            compact(pk,b.p,0,pkg,k);
            encrypt(v,u.p,b.p,J,true);
            digits(r,bottom,d.p,J,k/2,1);
            ntt(r,d.p,J,false);
            apply(J*P,peEncDelta{r,t,v,d.p,u.p,k});
        };
        ct.anchor=[=,&pk](V *v,int first,int count) {
            // Fixed coordinates irrespective of the consumer tile size.
            Block b(2*count);
            for(int i=0;i<count;++i) {
                noiseAt(input,v+2*i*P,1,tape::errors+(first+i)*tape::noise,24,first+i,true);
                publicDraw(pk.coins,b[2*i],1,tape::anchors+2*(A+first+i)*tape::narrow,
                           15,first+i,true);
            }
            op(v,b.p,count,1,0,false,true);
            upload(b.p,pk.anchor.data()+2*first*P,2*count*P);
            ntt(r,b.p,count,false,true);
            encrypt(v,s->p,b.p,count,true);
        };
        ct.message=[=,&pk](V *v) {
            Block b(1);
            noiseAt(input,v,1,tape::errors+A*tape::noise,25);
            publicDraw(pk.coins,b.p,1,tape::message,16);
            encrypt(v,s->p,b.p,1);
            publicDraw(pk.coins,b.p,1,tape::message+tape::narrow,17);
            op(v,b.p,1);
            if(message) {
                std::vector<V> half(P);
                for(size_t l=0;l<L;++l) half[l*N]=(r->q[l]+1)/2;
                upload(b.p,half.data(),P);
                ntt(r,b.p,1,false);
                op(v,b.p,1);
            }
        };
        return ct;
    }

    // Host order [row][parent][column][tower][slot]. Expand one
    // component of all 60 columns, reuse it for every low-digit parent,
    // then release it. Only the first two rows contribute to high digits.
    Family branch(const Public &pk,const Online &cts,const Family &prev,int pkg,int count) const {
        int e=shift(pkg),rows=2+int(cts.size());
        size_t stride=count*J*P;
        require((count==1 || count==16) && prev.size()==rows*stride,"branch shape");
        if(pk.coins.regression()) spectral::measured.branches+=count*std::max<size_t>(1,cts.size());
        Family result(prev.size());
        {
            Block coeff(count*J),topRow(J),bottom(J),left(count*T),expanded(J*T);
            Block dst(count*J),compactRow(2*J);
            for(int side=0;side<2;++side) for(int b=0;b<count;++b) {
                upload(topRow.p,prev.data()+side*stride+(b*J+T)*P,T*P);
                op(coeff[(side*count+b)*T],topRow.p,T,1,e,true);
            }
            ntt(r,coeff.p,count*J,true);
            auto mac=[&] {
                if(count==1) apply(15*P,peMulBatch<1>{r,dst.p,left.p,expanded.p});
                else apply(4*15*P,peMulBatch<4>{r,dst.p,left.p,expanded.p});
            };
            auto low=[&](const V *mat,const V *src) {
                digits(r,mat,expanded.p,J);
                ntt(r,expanded.p,J*T,false);
                for(int b=0;b<count;++b) {
                    upload(compactRow.p,src+b*J*P,T*P);
                    op(left[b*T],compactRow.p,T,1,e,true);
                }
                mac();
            };
            top(pk,topRow.p,pkg);
            ntt(r,topRow.p,J,true);
            for(int row=0;row<rows;++row) {
                dst.clear();
                low(topRow.p,prev.data()+row*stride);
                if(row>=2) {
                    cts[row-2].bottom(bottom.p,pkg);
                    ntt(r,bottom.p,J,true);
                    low(bottom.p,prev.data()+row*stride+T*P);
                }
                for(int k=0;k<int(J);++k) {
                    if(row>=2) cts[row-2].compact(compactRow.p,pkg,k,bottom.p);
                    else compact(pk,compactRow.p,row,pkg,k);
                    ntt(r,compactRow.p,J,true,true);
                    project(r,compactRow.p,expanded.p,J,0,T);
                    ntt(r,expanded.p,J*T,false);
                    // source side k%2, column k/2. The decomposition
                    // acts on that column independently for each parent.
                    for(int b=0;b<count;++b)
                        digits(r,coeff[((k%2)*count+b)*T+k/2],left[b*T],1);
                    ntt(r,left.p,count*T,false);
                    mac();
                }
                download(result.data()+row*stride,dst.p,stride);
            }
        }
        if(!e) return result;
        Block h(rows*J),y(rows*J),d(J);
        helper(pk,h.p,0,e);
        helper(pk,h[J],1,e);
        for(int row=2;row<rows;++row) cts[row-2].helper(h[row*J],e);
        for(int b=0;b<count;++b) {
            for(int row=0;row<rows;++row)
                upload(y[row*J],result.data()+row*stride+b*J*P,J*P);
            ntt(r,y.p,2*J,true);
            for(int j=0;j<int(J);++j) {
                digits(r,y[j],d.p,1);
                digits(r,y[J+j],d[T],1);
                ntt(r,d.p,J,false);
                for(int row=0;row<rows;++row)
                    dot(y[row*J+j],h[row*J],d.p,J,1,0,row<2);
            }
            for(int row=0;row<rows;++row)
                download(result.data()+row*stride+b*J*P,y[row*J],J*P);
        }
        return result;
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
    Block evaluate(const Public &pk,const Online &cts={}) const {
        int rows=2+int(cts.size());
        Block state(rows*J);
        helper(pk,state.p,0,0);
        helper(pk,state[J],1,0);
        for(int row=2;row<rows;++row) cts[row-2].helper(state[row*J],0);
        for(int step=0;step<2;++step) {
            auto root=branch(pk,cts,readback(state.p,state.size),step,1);
            state.clear();
            Family parents(16*state.size);
            for(int lo=0;lo<16;++lo) {
                auto child=lo ? branch(pk,cts,root,1+lo,1) : root;
                for(int row=0;row<rows;++row)
                    std::copy_n(child.data()+row*J*P,J*P,parents.data()+(row*16+lo)*J*P);
                std::printf("Eval rows=%d step=%d low=%d complete\n",rows,step,lo);
            }
            Block leaf(rows*J);
            for(int hi=0;hi<16;++hi) {
                Family children;
                if(hi) children=branch(pk,cts,parents,16+hi,16);
                const auto &src=hi ? children : parents;
                for(int lo=0;lo<16;++lo) {
                    for(int row=0;row<rows;++row)
                        upload(leaf[row*J],src.data()+(row*16+lo)*J*P,J*P);
                    lut(leaf,state,rows,step,lo+16*hi);
                }
                std::printf("Eval rows=%d step=%d high=%d complete\n",rows,step,hi);
            }
        }
        return state;
    }
    // Stream each helper once, reuse each sampled extension across
    // all online phases. Offline correction at row i+e uses row i's key.
    void extension(const Public &pk,const Online &cts,const Block &out,const Block &dc,
                   const tape::Input &input,Block &sum,const V *outputKey=nullptr) const {
        int count=std::max(1,int(cts.size()));
        Block h(count*J),key(J),b(J);
        for(int e:indices) {
            if(cts.empty()) helper(pk,h.p,0,e);
            else {
                helper(pk,b.p,1,e);
                for(int j=0;j<count;++j) {
                    cts[j].helper(h[j*J],e);
                    op(h[j*J],b.p,J,-1);
                }
            }
            for(int i=0;i<W;++i) {
                noiseAt(input,key.p,J,tape::extension(i,rankOf(e)),30,i*W+e,false,true);
                if(cts.empty()) {
                    dot(sum[i],h.p,key.p,J,-1,i);
                    apply(P,peKeyGenCorrection{r,sum[(i+e)%W],key.p});
                } else {
                    Block correction(1);
                    correction.clear();
                    apply(P,peKeyGenCorrection{r,correction.p,key[T]});
                    for(int j=0;j<count;++j) {
                        dot(sum[j],h[j*J],key.p,J,-1,i);
                        op(sum[j],correction.p,1,-1);
                    }
                }
            }
        }
        for(int i=0;i<W;++i) {
            noiseAt(input,key.p,T,tape::dc+i*T*tape::noise,31,i,false,true);
            if(cts.empty()) {
                dot(sum[i],dc.p,key.p,T,-1,i);
                noiseAt(input,key.p,1,tape::identity+i*tape::noise,32,i,false,true);
                op(sum[i],key.p,1,-1);
            } else for(int j=0;j<count;++j)
                dot(sum[j],dc[j*T],key.p,T,-1,i);
        }
        if(!outputKey) {
            noiseAt(input,key.p,J,tape::output,33,0,false,true);
            outputKey=key.p;
        }
        if(cts.empty()) dot(sum.p,out.p,outputKey,J,-1);
        else for(int j=0;j<count;++j) {
            dot(sum[j],out[(2+j)*J],outputKey,J,-1);
            dot(sum[j],out[J],outputKey,J);
        }
    }
    // Only the first two primes enter the bounded signed lift. Cache
    // their trapdoor spectra for all 256 right-hand sides.
    Tile<V> liftBasis(const std::vector<I> &ms) const {
        Tile<V> basis(M*T*2*N);
        Tile<I> row(T*N);
        for(size_t j=0;j<M;++j) {
            upload(row.p,ms.data()+j*T*N,T*N);
            apply(T*2*N,peEncSigned{r,basis.p+j*T*2*N,row.p,2});
        }
        packed::transform<2>(r,basis.p,M*T,false);
        return basis;
    }
    void preimage(const Tile<V> &basis,Spectral &spectral,const Block &a,
                  const V *target,tape::Input input,I *anchor,U column=0,U attempt=0) const {
        std::array<U,L> primes;
        std::copy_n(r->q,L,primes.data());
        std::vector<U> v(P);
        Tile<I> x(A*N),z(T*N);
        std::vector<I> lift(T*N);
        upload(x.p,anchor,A*N);
        Block residual(1),p(A);
        op(residual.p,target,1,1,0,true);
        encode(p.p,x.p,A);
        dot(residual.p,a.p,p.p,A,-1);
        ntt(r,residual.p,1,true);
        auto coeff=readback(residual.p,P);
        std::copy_n(coeff.data(),P,v.data());
        spectral.gadget(input.indexed()?0:stream(input.seed,35),primes.data(),v.data(),
                        lift.data(),input,column,attempt);
        for(size_t k=0;k<T*N;++k) {
            require(lift[k]>=-1000000 && lift[k]<=1000000,"gadget lift bound");
            anchor[M*N+k]+=lift[k];
        }
        require(2ULL*48*1000000*T*N<primes[0]*primes[1],"CRT lift capacity");
        Tile<V> g(T*2*N),acc(M*2*N);
        upload(z.p,lift.data(),T*N);
        upload(x.p+M*N,anchor+M*N,T*N);
        apply(T*2*N,peEncSigned{r,g.p,z.p,2});
        packed::transform<2>(r,g.p,T,false);
        apply(M*2*N,peMulSlots{r,acc.p,basis.p,g.p,T*2*N,0,T,2,1,0,true});
        packed::transform<2>(r,acc.p,M,true);
        apply(M*N,peKeyGenLift{r,acc.p,x.p});
        download(anchor,x.p,A*N);
        checkAnchor(anchor,A*N);
        encode(p.p,x.p,A);
        dot(residual.p,a.p,p.p,A,1,0,true);
        op(residual.p,target,1,-1);
        download(coeff.data(),residual.p,P);
        require(std::all_of(coeff.begin(),coeff.end(),[](V v){return !v;}),"preimage equation");
    }
    Key keyGen(const Public &pk,const std::vector<I> &ms,tape::Input input) const {
        require(input.indexed()==pk.coins.indexed(),"mixed calendar coin modes");
        // Draw the terminal extension before the expensive public evaluation.
        // This also permits bounded rejection checks at the KeyGen entry.
        std::unique_ptr<Block> last;
        if(input.indexed()) {
            last=std::make_unique<Block>(J);
            noiseAt(input,last->p,J,tape::output,33,0,false,true);
        }
        require(ms.size()==M*T*N && pk.anchor.size()==2*A*P,"calendar master shape");
        auto out=evaluate(pk);
        Block a(A),dc(T),v(2),sum(W),target(1);
        for(size_t j=0;j<A;++j) {
            upload(v.p,pk.anchor.data()+2*j*P,2*P);
            project(r,v.p,a[j],1);
            if(!j) project(r,v.p,dc.p,1,0,T);
        }
        ntt(r,a.p,A,false);
        ntt(r,dc.p,T,false);
        sum.clear();
        publicDraw(pk.coins,sum.p,1,tape::message,16);
        extension(pk,{},out,dc,input,sum,last?last->p:nullptr);
        last.reset();
        std::puts("KeyGen extension complete");
#ifdef __CUDACC__
        cudaMemPool_t pool;
        int device;
        pe::checked(cudaGetDevice(&device));
        pe::checked(cudaDeviceGetDefaultMemPool(&pool,device));
        packed::finish();
        pe::checked(cudaMemPoolTrimTo(pool,0));
#endif
        auto basis=liftBasis(ms);
        Spectral spectral(ms.data(),t->weights,sigma,trap,gadget);
        Key key{input,{}};
        key.anchors.init(W*A*N);
        constexpr int batch=8;
        std::vector<I> anchors(batch*A*N);
        for(int start=0;start<W;start+=batch) {
            U seeds[batch]{};
            if(!input.indexed())
                for(int j=0;j<batch;++j) seeds[j]=stream(stream(input.seed,36,start+j),34);
            bool active[batch]{};
            bool retry=input.columnAttempts()>1;
            spectral.perturbBatch(seeds,batch,anchors.data(),input,start,0,retry?active:nullptr);
            for(int i=start;i<start+batch;++i) {
                op(target.p,sum[i],1,1,W-i,true);
                I *anchor=anchors.data()+(i-start)*A*N;
                auto finish=[&](U attempt) {
                    preimage(basis,spectral,a,target.p,
                             input.indexed()?input:tape::Input(stream(input.seed,36,i)),
                             anchor,i,attempt);
                };
                if(retry) {
                    U accepted=completeColumn(input,i,active[i-start],[&](U attempt) {
                        spectral.perturbBatch(nullptr,1,anchor,input,i,attempt);
                    },finish);
                    if(input.regression()) {
                        spectral::measured.columnRetries+=accepted;
                        if(accepted) std::printf("Column row=%d accepted attempt=%zu start=%zu\n",
                            i,size_t(accepted),size_t(input.columnBase(i,accepted)));
                    }
                } else finish(0);
                std::printf("KeyGen row=%d equation verified\n",i);
            }
            key.anchors.append(anchors.data(),anchors.size());
            if(!input.indexed()) for(I a:anchors) key.hash=(key.hash^U(a))*1099511628211ULL;
        }
        return key;
    }
    std::vector<std::vector<V>> dec(const Public &pk,Key &key,const Online &cts) const {
        require(!cts.empty() && key.coins.indexed()==pk.coins.indexed(),"calendar Dec inputs");
        for(const auto &ct:cts)
            require(ct.indexed==pk.coins.indexed(),"mixed calendar ciphertext modes");
        auto out=evaluate(pk,cts);
        int count=int(cts.size());
        Block a(count*A),dc(count*T),v(2),u(2),d(T),phase(count),b(1);
        for(int z=0;z<count;++z) {
            auto &ct=cts[z];
            ct.message(phase[z]);
            publicDraw(pk.coins,b.p,1,tape::message+tape::narrow,17);
            op(phase[z],b.p,1,-1);
            for(size_t j=0;j<A;++j) {
                ct.anchor(v.p,j,1);
                publicDraw(pk.coins,u.p,1,tape::anchors+2*(A+j)*tape::narrow,15,j,true);
                ntt(r,v.p,1,true,true);
                ntt(r,u.p,1,true,true);
                project(r,v.p,a[z*A+j],1);
                project(r,u.p,d.p,1);
                op(a[z*A+j],d.p,1,-1);
                if(!j) {
                    project(r,v.p,dc[z*T],1,0,T);
                    project(r,u.p,d.p,1,0,T);
                    op(dc[z*T],d.p,T,-1);
                }
            }
        }
        ntt(r,a.p,count*A,false);
        ntt(r,dc.p,count*T,false);
        Block k(A);
        Tile<I> x(A*N);
        std::vector<I> row(A*N);
        key.anchors.rewind();
        for(int i=0;i<W;++i) {
            key.anchors.read(row.data(),A*N);
            upload(x.p,row.data(),A*N);
            encode(k.p,x.p,A);
            for(int z=0;z<count;++z) {
                dot(b.p,a[z*A],k.p,A,1,0,true);
                op(phase[z],b.p,1,-1,i);
            }
        }
        extension(pk,cts,out,dc,key.coins,phase);
        ntt(r,phase.p,count,true);
        std::vector<std::vector<V>> result;
        for(int z=0;z<count;++z) result.push_back(readback(phase[z],P));
        return result;
    }
    bool decrypt(const Public &pk,Key &key,const Cipher &ct) const {
        const auto phases=dec(pk,key,{ct});
        auto coeff=std::make_unique<R::Poly>();
        for(U l=0;l<L;++l) coeff->a[l][0]=phases[0][l*N];
        return r->decode(*coeff);
    }
    // One independent invocation per stage, separated by tape::Stage.
    // Only a finite sampler abort becomes nullopt. Invalid inputs, I/O,
    // device and numerical failures remain errors. Use the individual
    // methods above to reuse Setup or encrypt several independent messages.
    std::optional<bool> runIndexed(std::shared_ptr<const tape::Store> store,U invocation,
                                   int month,int day,bool message) const {
        return runIndexedInput(tape::Input(std::move(store),invocation),month,day,message);
    }
    // Opt-in variant. The KeyGen store must provide tape::keyWordsFive
    // independent words. Setup, Enc and the anchor columns are unchanged.
    std::optional<bool> runIndexedFive(std::shared_ptr<const tape::Store> store,U invocation,
                                       int month,int day,bool message) const {
        return runIndexedInput(tape::Input::fiveCandidates(std::move(store),invocation),
                               month,day,message);
    }
    // ColumnRetry.calendar23 or MarginRetry.calendar64, with five
    // extension candidates and no change to the Setup or Enc layouts.
    std::optional<bool> runIndexedColumns(std::shared_ptr<const tape::Store> store,U invocation,
                                          U attempts,int month,int day,bool message) const {
        return runIndexedInput(tape::Input::columnCandidates(std::move(store),invocation,attempts),
                               month,day,message);
    }
private:
    std::optional<bool> runIndexedInput(const tape::Input &input,int month,int day,bool message) const {
        Public pk;
        std::vector<I> master;
        try {
            setup(input,pk,master);
            auto key=keyGen(pk,master,input);
            std::vector<I>().swap(master);
            return decrypt(pk,key,enc(pk,input,month,day,message));
        } catch(const tape::Abort &) {
            return std::nullopt;
        }
    }
};
} // namespace explut::calendar
