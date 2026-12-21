#pragma once

#include "explut_pe_core.cuh"
#include "calendar_tape.cuh"
#include <cstdio>
#include <cstdlib>
#include <type_traits>
#include <vector>

namespace explut::calendar {
// Optional file backing lets the OS reclaim cold pages while other jobs
// are active. Anonymous temporary files close on exit, including SIGKILL.
// Only sequential whole tiles cross this interface.
template<class Z> class Store {
    static_assert(std::is_trivially_copyable_v<Z>);
    std::unique_ptr<FILE,int(*)(FILE*)> file{nullptr,&std::fclose};
    std::unique_ptr<Z[]> memory;
    size_t size=0,used=0,pos=0,resident=0;
public:
    // CALENDAR_SPLIT keeps a prefix of the repeatedly streamed triangle
    // resident. The remaining bytes and all anchors use anonymous files.
    // Both sides have exactly the same representation as the memory store.
    void init(size_t n,size_t prefix=0) {
        if(size || !n || n>SIZE_MAX/sizeof(Z)) throw std::length_error("calendar store size");
        size=n;
        bool split=std::getenv("CALENDAR_SPLIT");
        resident=split ? std::min(prefix,n) : std::getenv("CALENDAR_SPILL") ? 0 : n;
        if(resident<n) {
            file.reset(std::tmpfile());
            if(!file) throw std::runtime_error("calendar temporary file");
        }
        if(resident) memory.reset(new Z[resident]);
        if(split) std::printf("Calendar scratch resident=%zu file=%zu bytes\n",
                              resident*sizeof(Z),(n-resident)*sizeof(Z));
    }
    void append(const Z *src,size_t n) {
        if(n>size-used) throw std::length_error("calendar store overflow");
        size_t m=used<resident ? std::min(n,resident-used) : 0;
        if(m) std::copy_n(src,m,memory.get()+used);
        if(n>m && std::fwrite(src+m,sizeof(Z),n-m,file.get())!=n-m)
            throw std::runtime_error("calendar scratch write");
        used+=n;
    }
    void rewind() {
        if(used!=size || (file && std::fseek(file.get(),0,SEEK_SET)))
            throw std::runtime_error("calendar scratch rewind");
        pos=0;
    }
    void read(Z *dst,size_t n) {
        if(n>used-pos) throw std::length_error("calendar store underflow");
        size_t m=pos<resident ? std::min(n,resident-pos) : 0;
        if(m) std::copy_n(memory.get()+pos,m,dst);
        if(n>m && std::fread(dst+m,sizeof(Z),n-m,file.get())!=n-m)
            throw std::runtime_error("calendar scratch read");
        pos+=n;
    }
};

namespace spectral {
using namespace pre;
constexpr U N=32768, M=265, L=15, K=2*L, W=M+K, B=4096;
constexpr U tile=256, triangle=M*(M+1)/2;
using S=Sampler<N,M,1,L,2,B>;
using Scale=S::Scale;

// A cached value must have a valid sign and at most 63 whole magnitude bits.
// The short representation is storage only. All arithmetic uses the full Q.
struct Packed {
    Pair re,im;
    PRE_HD static Pair pack(Q q) { return {q.mag.hi | (U(q.neg)<<63),q.mag.lo}; }
    PRE_HD static Q unpack(Pair p) { return Q::raw(p.hi & (~U(0)>>1),p.lo,p.hi>>63); }
    PRE_HD bool store(C x) {
        if (!x.valid() || ((x.re.mag.hi|x.im.mag.hi)>>63)) return false;
        re=pack(x.re);
        im=pack(x.im);
        return true;
    }
    PRE_HD C load() const { return {unpack(re),unpack(im)}; }
};
static_assert(sizeof(Packed)==32 && N*(M*K+triangle)*sizeof(Packed)==45293240320ULL);

template<class T> struct Stage {
    T *data;
    U size;
    explicit Stage(U n) : size(n) {
        if (!n || n>SIZE_MAX/sizeof(T)) throw std::length_error("spectral tile");
#ifdef __CUDACC__
        pe::checked(cudaMalloc(&data,n*sizeof(T)));
#else
        data=new T[n];
#endif
    }
    ~Stage() {
#ifdef __CUDACC__
        cudaFree(data);
#else
        delete[] data;
#endif
    }
    Stage(const Stage &)=delete;
    Stage &operator=(const Stage &)=delete;
    void upload(const T *src,U n) {
        if (n>size) throw std::length_error("spectral upload");
#ifdef __CUDACC__
        pe::checked(cudaMemcpy(data,src,n*sizeof(T),cudaMemcpyHostToDevice));
#else
        std::copy_n(src,n,data);
#endif
    }
    void download(T *dst,U n) const {
        if (n>size) throw std::length_error("spectral download");
#ifdef __CUDACC__
        pe::checked(cudaMemcpy(dst,data,n*sizeof(T),cudaMemcpyDeviceToHost));
#else
        std::copy_n(data,n,dst);
#endif
    }
};

#ifdef __CUDACC__
template<class Job> __global__ void run(Job op,U n,int *bad) {
    U i=U(blockIdx.x)*blockDim.x+threadIdx.x;
    if (i<n && !op(i)) atomicExch(bad,1);
}
#endif

template<class Job> void launch(U n,Job op) {
    int failed=0;
#ifdef __CUDACC__
    Stage<int> flag(1);
    flag.upload(&failed,1);
    run<<<unsigned((n+127)/128),128>>>(op,n,flag.data);
    pe::checked(cudaGetLastError());
    flag.download(&failed,1);
#else
#ifdef _OPENMP
#pragma omp parallel for reduction(|:failed) if(n>=128)
#endif
    for (U i=0;i<n;++i) failed|=!op(i);
#endif
    if (failed) throw std::runtime_error("calendar spectral arithmetic or tape failure");
}

// A job returns zero on success, a one-based primitive to retry, or
// -1 for a cutoff. Only failed coordinates are relaunched. A GPV lane
// owns two slots and retains its accepted lift while retrying its digit.
template<int words,class Job> struct Attempt {
    Job job;
    const U *index,*coins;
    int *status;
    PRE_HD bool operator()(U i) const {
        status[i]=job(index[i],coins+i*words);
        return true;
    }
};

// Test store only. Resolve exactly the same indexed words next to the
// sampler so the full regression need not transmit terabytes over PCIe.
// A companion slice takes one k across J columns of J components each.
struct RegressionCounts {
    U deferredSetup=0,deferredEnc=0,extension=0,fallbacks=0,branches=0;
    U columnRetries=0;
};
inline RegressionCounts measured;
template<int width,int draws,bool five,U span,class Job> struct Generated {
    Job job;
    U domain,base,start,attempts;
    int *flags;
    PRE_HD bool operator()(U lane) const {
        const U i=start+lane;
        U slot=i;
        if constexpr(span!=0) slot+=(i/span)*(J-1)*span;
        U trial[draws]{},candidate=0;
        for(;;) {
            U words[width*draws];
            for(int d=0;d<draws;++d) {
                U pos=base+((slot*draws+d)*128+trial[d])*width;
                if constexpr(five) pos+=tape::candidateStart(candidate,attempts);
                for(int j=0;j<width;++j)
                    words[d*width+j]=tape::RegressionStore::word(domain,pos+j,attempts);
            }
            int result=job(i,words);
            if(!result) return true;
            if(result>draws || result<-1) return false;
            if(result>0 && ++trial[result-1]<128) continue;
            if constexpr(five) {
                if(++candidate<tape::extensionCandidates) {
                    trial[0]=0;
#ifdef __CUDA_ARCH__
                    atomicAdd(flags+1,1);
#else
#ifdef _OPENMP
#pragma omp atomic update
#endif
                    flags[1]++;
#endif
                    continue;
                }
            }
#ifdef __CUDA_ARCH__
            atomicOr(flags,result<0?1:2);
#else
#ifdef _OPENMP
#pragma omp atomic update
#endif
            flags[0]|=result<0?1:2;
#endif
            return true;
        }
    }
};
template<int width,int draws=1,bool five=false,U span=0,class Job>
void generated(const tape::Input &input,tape::Stage stage,U base,U n,Job job) {
    const U limit=five ? tape::columns : input.limit(stage);
    U slots=n;
    if constexpr(span!=0) {
        static_assert(!five && draws==1 && (span==2*P || span==N));
        if(n!=J*span) throw std::invalid_argument("calendar test slice");
        slots=span*((J-1)*J+1);
    }
    if(!n || base>=limit || slots>(limit-base)/(128*width*draws))
        throw std::out_of_range("calendar test tape range");
    int host[2]{};
    Stage<int> flags(2);
    flags.upload(host,2);
    constexpr U chunk=U(1)<<28;
    for(U start=0;start<n;start+=chunk)
        launch(std::min(chunk,n-start),Generated<width,draws,five,span,Job>{
            job,input.domain(stage),base,start,input.columnAttempts(),flags.data});
    flags.download(host,2);
    if(host[0]&1) throw tape::Abort("calendar test tape cutoff or exhaustion");
    if(host[0]&2) throw tape::Exhausted("calendar test tape cutoff or exhaustion");
    if constexpr(five) {
        measured.extension+=n;
        measured.fallbacks+=host[1];
    }
}
template<int width,int draws=1,bool five=false,class Job>
void indexed(const tape::Input &input,tape::Stage stage,U base,U n,Job job) {
    constexpr U words=width*draws, stride=128*width;
    if constexpr(five) {
        static_assert(width==3 && draws==1);
        if(!input.retriesExtension() || stage!=tape::Stage::KeyGen || base%stride ||
           base>=tape::columns || !n || n>(tape::columns-base)/stride)
            throw std::invalid_argument("calendar extension candidate range");
    }
    if(input.regression()) return generated<width,draws,five>(input,stage,base,n,job);
    const U cap=std::min<U>(n,4*N);
    Stage<U> indices(cap),coins(cap*words);
    Stage<int> flags(cap);
    std::vector<U> index(cap),data(cap*words);
    std::vector<int> status(cap);
    // In five-candidate mode the per-coordinate counter is 128*candidate
    // plus the trial within it. Compaction never changes this index.
    std::vector<std::conditional_t<five,std::uint16_t,unsigned char>> trial(cap*draws);
    for(U start=0;start<n;start+=cap) {
        U active=std::min(cap,n-start);
        std::fill(trial.begin(),trial.end(),0);
        for(U i=0;i<active;++i) index[i]=start+i;
        input.read(stage,base+start*draws*stride,stride,width,active*draws,data.data());
        while(active) {
            indices.upload(index.data(),active);
            coins.upload(data.data(),active*words);
            launch(active,Attempt<words,Job>{job,indices.data,coins.data,flags.data});
            flags.download(status.data(),active);
            U next=0;
            for(U i=0;i<active;++i) {
                if(!status[i]) continue;
                U which=0,attempt,interval=0;
                if constexpr(five) {
                    auto &cursor=trial[index[i]-start];
                    if(status[i]==-1) cursor=(cursor/128+1)*128; // accepted outside cutoff
                    else if(status[i]==1) ++cursor; // rejected triple, possibly the last
                    else throw std::runtime_error("invalid extension arithmetic");
                    if(cursor>=128*tape::extensionCandidates)
                        throw tape::Abort("calendar extension candidates exhausted");
                    interval=tape::candidateStart(cursor/128,input.columnAttempts());
                    attempt=cursor%128;
                } else {
                    if(status[i]<0) throw tape::Abort("calendar cutoff");
                    if(status[i]>draws) throw std::runtime_error("invalid spectral arithmetic");
                    which=status[i]-1;
                    attempt=++trial[(index[i]-start)*draws+which];
                    if(attempt>=128) throw tape::Exhausted("calendar retry exhaustion");
                }
                index[next]=index[i];
                U *dst=data.data()+next*words;
                if(next!=i) std::copy_n(data.data()+i*words,words,dst);
                input.read(stage,interval+base+(index[i]*draws+which)*stride+attempt*width,
                           stride,width,1,dst+which*width);
                ++next;
            }
            active=next;
        }
    }
}
PRE_HD inline bool attempt(const CDT &table,const U *w,const U *words,I &z) {
    pre::Tape triple{words,3,0};
    return table.draw(triple,w,z);
}
struct IndexedWhite {
    const CDT *grid;
    const U *weights;
    C *out;
    PRE_HD int operator()(U i,const U *words) const {
        I v;
        if(!attempt(*grid,weights,words,v)) return 1;
        out[i]={Q::integer(v)*Q::raw(0,U(1)<<16),{}};
        return 0;
    }
};
struct IndexedRound {
    Q width;
    const U *weights;
    const C *in;
    I *out;
    PRE_HD int operator()(U i,const U *words) const {
        CDT table;
        if(!table.init(in[i].re,width,weights)) return 2;
        return attempt(table,weights,words,out[i]) ? 0 : 1;
    }
};
struct PairCoins {
    const U *words;
    int draw=0,retry=3;
};
PRE_HD inline bool gaussian(PairCoins &coins,const U *weights,Q center,Q sigma,I &z) {
    CDT table;
    if(!table.init(center,sigma,weights)) return false;
    if(attempt(table,weights,coins.words+3*coins.draw++,z)) return true;
    coins.retry=coins.draw;
    return false;
}
struct IndexedGadget {
    Q width;
    const U *weights,*primes,*v;
    I *z;
    PRE_HD int operator()(U i,const U *words) const {
        U l=i/N,q=primes[l];
        PairCoins coins{words};
        return v[i]<q && sampleG<2,B,N>(v[i],q,width,coins,weights,z+l*N+i)
            ? 0 : coins.retry;
    }
};

// Random access to deterministic regression tapes. Each CDT owns 128 triples.
// Even a rejected triple cannot shift a neighboring coefficient's address.
struct Coins {
    U key,draw;
    PRE_HD static U mix(U x) {
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        return x^(x>>31);
    }
    PRE_HD bool sample(const CDT &table,const U *weights,I &z) {
        U base=mix(key)+384*draw++;
        for (U j=0;j<128;++j) {
            U words[3]={mix(base+3*j),mix(base+3*j+1),mix(base+3*j+2)};
            pre::Tape t{words,3,0};
            if (table.draw(t,weights,z)) return true;
        }
        return false;
    }
};
PRE_HD inline bool gaussian(Coins &coins,const U *weights,Q center,Q sigma,I &z) {
    CDT table;
    return table.init(center,sigma,weights) && coins.sample(table,weights,z);
}

struct White {
    U seed;
    const CDT *grid;
    const U *weights;
    C *out;
    PRE_HD bool operator()(U i) const {
        Coins coins{seed,i};
        I v;
        if (!coins.sample(*grid,weights,v)) return false;
        out[i]={Q::integer(v)*Q::raw(0,U(1)<<16),{}};
        return true;
    }
};
struct Round {
    U seed;
    Q width;
    const U *weights;
    const C *in;
    I *out;
    PRE_HD bool operator()(U i) const {
        Coins coins{seed,W*N+i};
        return gaussian(coins,weights,in[i].re,width,out[i]);
    }
};
struct Gadget {
    U seed;
    Q width;
    const U *weights,*primes,*v;
    I *z;
    PRE_HD bool operator()(U i) const {
        U l=i/N, q=primes[l];
        Coins coins{seed,2*W*N+2*i};
        return v[i]<q && sampleG<2,B,N>(v[i],q,width,coins,weights,z+l*N+i);
    }
};

struct ToComplex {
    const I *input;
    C *out;
    PRE_HD bool operator()(U i) const {
        out[i]={Q::integer(input[i]),{}};
        return true;
    }
};

#ifdef __CUDACC__
// Same arithmetic and truncation points as pre::transform. Every butterfly
// writes a disjoint pair. The default stream orders successive spans.
static __global__ void reorder(C *a,const C *roots,bool inverse) {
    U i=U(blockIdx.x)*blockDim.x+threadIdx.x;
    U k=i%N, j=i-k+(__brev(unsigned(k))>>17);
    if (j<i) return;
    C x=a[i],y=a[j];
    a[i]=inverse ? y : y*roots[j%N];
    if (i!=j) a[j]=inverse ? x : x*roots[k];
}
static __global__ void butterfly(C *a,const C *roots,U span,bool inverse) {
    U i=U(blockIdx.x)*blockDim.x+threadIdx.x;
    U j=i & (span/2-1), lo=2*i-j, hi=lo+span/2;
    C root=roots[j*(2*N/span)];
    C x=a[lo],y=a[hi]*(inverse ? root.conj() : root);
    a[lo]=x+y;
    a[hi]=x-y;
}
struct Finish {
    C *a;
    const C *roots;
    bool inverse;
    PRE_HD bool operator()(U i) const {
        if (inverse) a[i]=(a[i]*roots[i%N].conj())/Q::raw(N);
        return a[i].valid();
    }
};
#endif
inline void fft(U rows,C *a,const C *roots,bool inverse) {
#ifdef __CUDACC__
    reorder<<<unsigned(rows*N/128),128>>>(a,roots,inverse);
    pe::checked(cudaGetLastError());
    for (U span=2;span<=N;span*=2) {
        butterfly<<<unsigned(rows*N/256),128>>>(a,roots,span,inverse);
        pe::checked(cudaGetLastError());
    }
    launch(rows*N,Finish{a,roots,inverse});
#else
    int failed=0;
#ifdef _OPENMP
#pragma omp parallel for reduction(|:failed) if(rows>1)
#endif
    for (U i=0;i<rows;++i) failed|=!pre::transform<N>(a+i*N,roots,inverse);
    if (failed) throw std::runtime_error("calendar spectral FFT overflow");
#endif
}

struct Transpose {
    const C *src;
    Packed *dst;
    U rows;
    PRE_HD bool operator()(U i) const { return dst[(i%N)*rows+i/N].store(src[i]); }
};

#ifdef __CUDACC__
// One block owns an entire spectral slot. A column of L is published
// before any rank-one update reads it. The diagonal is scaled last.
static __global__ void factorBlocks(Scale scale,const Packed *trap,C *lower,int *bad) {
    const Packed *t=trap+U(blockIdx.x)*M*K;
    C *a=lower+U(blockIdx.x)*M*M;
    for (U index=threadIdx.x;index<M*M;index+=blockDim.x) {
        U i=index/M,k=index%M;
        if (k>i) continue;
        C gram{};
        for (U j=0;j<K;++j) gram=gram+t[i*K+j].load()*t[k*K+j].load().conj();
        a[index]=C{i==k ? scale.b : Q{}, {}}-gram*scale.alpha;
    }
    __syncthreads();
    for (U k=0;k<M;++k) {
        Q d=a[k*M+k].re;
        if (!d.positive()) {
            if (!threadIdx.x) atomicExch(bad,1);
            return; // uniform across the block
        }
        for (U i=k+1+threadIdx.x;i<M;i+=blockDim.x) {
            C &l=a[i*M+k];
            l=l/d;
            if (!l.valid()) atomicExch(bad,1);
        }
        __syncthreads();
        for (U i=k+1+threadIdx.x;i<M;i+=blockDim.x) {
            C v=a[i*M+k]*d;
            for (U j=k+1;j<=i;++j) {
                C &entry=a[i*M+j];
                entry=entry-v*a[j*M+k].conj();
                if (!entry.valid()) atomicExch(bad,1);
                if (i==j) entry.im={};
            }
        }
        __syncthreads();
    }
    for (U k=threadIdx.x;k<M;k+=blockDim.x) {
        Q d=root(a[k*M+k].re);
        a[k*M+k]={d,{}};
        for (U i=k+1;i<M;++i) a[i*M+k]=a[i*M+k]*d;
    }
}
#endif

struct PackLower {
    const C *a;
    Packed *out;
    PRE_HD bool operator()(U index) const {
        U j=index%M, i=index/M%M, slot=index/(M*M);
        return j>i || out[slot*triangle+i*(i+1)/2+j].store(a[index]);
    }
};
inline void factor(U count,Scale scale,const Packed *trap,C *lower,Packed *packed) {
    int failed=0;
#ifdef __CUDACC__
    Stage<int> flag(1);
    flag.upload(&failed,1);
    factorBlocks<<<unsigned(count),256>>>(scale,trap,lower,flag.data);
    pe::checked(cudaGetLastError());
    flag.download(&failed,1);
#else
#ifdef _OPENMP
#pragma omp parallel for reduction(|:failed) if(count>1)
#endif
    for (U slot=0;slot<count;++slot) {
        std::vector<C> t(M*K);
        for (U j=0;j<M*K;++j) t[j]=trap[slot*M*K+j].load();
        failed|=!S::factorSlot(scale,t.data(),lower+slot*M*M);
    }
#endif
    if (failed) throw std::runtime_error("calendar spectral LDL failure");
    launch(count*M*M,PackLower{lower,packed});
}

// Using a separate output tile preserves all inputs while different
// threads form rows of the same slot. The sum order matches applySlot.
struct Apply {
    Scale scale;
    const Packed *trap,*lower;
    const C *in;
    C *out;
    U stride;
    PRE_HD bool operator()(U index) const {
        U slot=index/W,i=index%W;
        C v{};
        if (i<M) {
            for (U k=0;k<K;++k)
                v=v+trap[(slot*M+i)*K+k].load()*in[(M+k)*stride+slot];
            v=v*scale.cross;
            for (U k=0;k<=i;++k)
                v=v+lower[slot*triangle+i*(i+1)/2+k].load()*in[k*stride+slot];
        } else v=in[i*stride+slot]*scale.bottom;
        out[index]=v;
        return v.valid();
    }
};
struct Scatter {
    const C *tileData;
    C *out;
    PRE_HD bool operator()(U i) const {
        out[(i%W)*N+i/W]=tileData[i];
        return true;
    }
};

// Reuse a single page-locked host tile for the spectral stream.
template<class Z> struct Staging {
    Z *data;
    explicit Staging(size_t n) {
#ifdef __CUDACC__
        pe::checked(cudaMallocHost(&data,n*sizeof(Z)));
#else
        data=new Z[n];
#endif
    }
    Staging(const Staging &)=delete;
    Staging &operator=(const Staging &)=delete;
    ~Staging() {
#ifdef __CUDACC__
        cudaFreeHost(data);
#else
        delete[] data;
#endif
    }
};

// A failed first white or rounding draw invalidates only that column.
// A singleton retry has no mask and reports exhaustion to the row loop.
template<class Draw> void prepareLane(bool *active,U lane,Draw draw) {
    try { draw(); }
    catch(const tape::Exhausted &) {
        if(!active) throw;
        active[lane]=false;
    }
}

struct Engine {
    Scale scale;
    Q r,g;
    Stage<C> roots{2*N};
    Stage<U> weights{70};
    Stage<CDT> grid{1};
    std::unique_ptr<Packed[]> trap;
    Store<Packed> lower;

    Engine(const U *w,Pair s,Pair round,Pair gadget)
        : r{round,false,false},g{gadget,false,false} {
        CDT table{};
        if (!scale.init({s,false,false},r,g) || !table.init({},Q::raw(U(1)<<48),w))
            throw std::runtime_error("calendar sampling widths");
        weights.upload(w,70);
        grid.upload(&table,1);
        std::vector<C> values(2*N);
        makeRoots<N>(values.data());
        roots.upload(values.data(),2*N);
    }
    void init(const I *master) {
        trap.reset(new Packed[N*M*K]);
        {
            constexpr U batch=128;
            Stage<I> x(batch*N);
            Stage<C> a(batch*N);
            Stage<Packed> transpose(batch*N);
            std::unique_ptr<Packed[]> tmp(new Packed[batch*N]);
            for (U j=0;j<M*K;j+=batch) {
                U rows=std::min(batch,M*K-j);
                x.upload(master+j*N,rows*N);
                launch(rows*N,ToComplex{x.data,a.data});
                fft(rows,a.data,roots.data,false);
                launch(rows*N,Transpose{a.data,transpose.data,rows});
                transpose.download(tmp.get(),rows*N);
                for (U i=0;i<N;++i)
                    std::copy_n(tmp.get()+i*rows,rows,trap.get()+i*M*K+j);
            }
        }
        constexpr U prefix=U(25)<<30;
        static_assert(N*triangle*sizeof(Packed)-prefix+256*W*N*sizeof(I)<(U(31)<<30));
        lower.init(N*triangle,prefix/sizeof(Packed));
        Staging<Packed> host(tile*triangle);
        Stage<Packed> t(tile*M*K),out(tile*triangle);
        Stage<C> a(tile*M*M);
        for (U i=0;i<N;i+=tile) {
            t.upload(trap.get()+i*M*K,tile*M*K);
            factor(tile,scale,t.data,a.data,out.data);
            out.download(host.data,tile*triangle);
            lower.append(host.data,tile*triangle);
        }
    }
    // Upload each dense triangle once per batch. No spectral sum
    // crosses a sample boundary or changes its scalar summation order.
    void perturbBatch(const U *seeds,U count,I *p,const tape::Input &input={},U first=0,
                      U attempt=0,bool *active=nullptr) {
        Stage<C> noise(count*W*N);
        if(active) std::fill_n(active,count,true);
        for(U j=0;j<count;++j) {
            C *row=noise.data+j*W*N;
            if(input.indexed()) prepareLane(active,j,[&] {
                indexed<3>(input,tape::Stage::KeyGen,input.columnBase(first+j,attempt),W*N,
                           IndexedWhite{grid.data,weights.data,row});
            });
            else launch(W*N,White{seeds[j],grid.data,weights.data,row});
        }
        // Never run arithmetic on a partially sampled row. The ordinary
        // batched transform consists of independent contiguous W-row FFTs.
        if(active && std::none_of(active,active+count,[](bool x){return x;})) return;
        auto transformActive=[&](bool inverse) {
            if(!active || std::all_of(active,active+count,[](bool x){return x;}))
                fft(count*W,noise.data,roots.data,inverse);
            else for(U j=0;j<count;++j) if(active[j])
                fft(W,noise.data+j*W*N,roots.data,inverse);
        };
        transformActive(false);
        {
            Stage<Packed> t(tile*M*K),a(tile*triangle);
            Staging<Packed> pinned(tile*triangle);
            Stage<C> result(tile*W);
            lower.rewind();
            for (U i=0;i<N;i+=tile) {
                std::copy_n(trap.get()+i*M*K,tile*M*K,pinned.data);
                t.upload(pinned.data,tile*M*K);
                lower.read(pinned.data,tile*triangle);
                a.upload(pinned.data,tile*triangle);
                for(U j=0;j<count;++j) {
                    if(active && !active[j]) continue;
                    C *row=noise.data+j*W*N+i;
                    launch(tile*W,Apply{scale,t.data,a.data,row,result.data,N});
                    launch(tile*W,Scatter{result.data,row});
                }
            }
        }
        transformActive(true);
        Stage<I> rounded(W*N);
        for(U j=0;j<count;++j) {
            if(active && !active[j]) continue;
            if(input.indexed()) prepareLane(active,j,[&] {
                indexed<3>(input,tape::Stage::KeyGen,input.columnBase(first+j,attempt)+W*tape::noise,W*N,
                           IndexedRound{r,weights.data,noise.data+j*W*N,rounded.data});
            });
            else launch(W*N,Round{seeds[j],r,weights.data,noise.data+j*W*N,rounded.data});
            if(!active || active[j]) rounded.download(p+j*W*N,W*N);
        }
    }
    void gadget(U seed,const U *primes,const U *v,I *z,const tape::Input &input={},U row=0,
                U attempt=0) {
        Stage<U> q(L),target(L*N);
        Stage<I> digits(K*N);
        q.upload(primes,L);
        target.upload(v,L*N);
        if(input.indexed())
            indexed<3,2>(input,tape::Stage::KeyGen,input.columnBase(row,attempt)+2*W*tape::noise,L*N,
                         IndexedGadget{g,weights.data,q.data,target.data,digits.data});
        else launch(L*N,Gadget{seed,g,weights.data,q.data,target.data,digits.data});
        digits.download(z,K*N);
    }
};
inline void check(bool ok) {
    if (!ok) throw std::runtime_error("calendar sampler smoke mismatch");
}
inline void smoke(const U *w,Pair s,Pair r,Pair g) {
    Engine e(w,s,r,g);
    constexpr U seed=1584;
    Stage<C> values(N);
    launch(N,White{seed,e.grid.data,e.weights.data,values.data});
    std::vector<C> roots(2*N),ref(N),got(N);
    makeRoots<N>(roots.data());
    values.download(ref.data(),N);
    auto compare=[](C x,C y) {
        C d=x-y;
        check(d.valid() && !(d.re.mag.hi|d.re.mag.lo|d.im.mag.hi|d.im.mag.lo));
    };
    for (bool inverse : {false,true}) {
        fft(1,values.data,e.roots.data,inverse);
        check(transform<N>(ref.data(),roots.data(),inverse));
        values.download(got.data(),N);
        for (U i=0;i<N;++i) compare(got[i],ref[i]);
    }
    // Use distinct complex trap entries and check the packed GPU factor
    // application against the scalar dense reference at full M and K.
    std::vector<C> t(M*K),a(M*M);
    std::vector<Packed> packed(M*K);
    for (U i=0;i<M*K;++i) {
        t[i]={Q::integer(I(i%17)-8),Q::integer(I(i%23)-11)};
        check(packed[i].store(t[i]));
    }
    Stage<Packed> trap(M*K),lower(triangle);
    Stage<C> scratch(M*M),out(W);
    trap.upload(packed.data(),M*K);
    factor(1,e.scale,trap.data,scratch.data,lower.data);
    launch(W,Apply{e.scale,trap.data,lower.data,values.data,out.data,1});
    out.download(got.data(),W);
    check(S::factorSlot(e.scale,t.data(),a.data()));
    check(S::applySlot(e.scale,t.data(),a.data(),ref.data()));
    for (U i=0;i<W;++i) compare(got[i],ref[i]);
    Stage<I> rounded(W);
    launch(W,Round{seed,e.r,e.weights.data,out.data,rounded.data});
    std::vector<I> p(W);
    rounded.download(p.data(),W);
    U digest=14695981039346656037ULL;
    for (I x:p) digest=(digest^U(x))*1099511628211ULL;
    U q=16580609;
    std::vector<U> targets(N);
    for (U i=0;i<N;++i) targets[i]=(q-i-1);
    Stage<U> prime(1),v(N);
    Stage<I> digits(2*N);
    prime.upload(&q,1);
    v.upload(targets.data(),N);
    launch(N,Gadget{seed,e.g,e.weights.data,prime.data,v.data,digits.data});
    std::vector<I> z(2*N);
    digits.download(z.data(),2*N);
    for (U i=0;i<N;++i) {
        check(residue(z[i]+I(B)*z[N+i],q)==targets[i]);
        digest=(digest^U(z[i]))*1099511628211ULL;
        digest=(digest^U(z[N+i]))*1099511628211ULL;
    }
    std::printf("Calendar sampler smoke digest=%016llx\n",static_cast<unsigned long long>(digest));
}
} // namespace spectral

struct Spectral : private spectral::Engine {
    Spectral(const pre::I *trap,const pre::U *weights,pre::Pair s,pre::Pair r,pre::Pair g)
        : Engine(weights,s,r,g) { init(trap); }
    using Engine::perturbBatch;
    using Engine::gadget;
    static void smoke(const pre::U *weights,pre::Pair s,pre::Pair r,pre::Pair g) {
        spectral::smoke(weights,s,r,g);
    }
};
} // namespace explut::calendar
