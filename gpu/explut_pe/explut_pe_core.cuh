#pragma once
#include "preimage.cuh"
#include "pe_ring.cuh"
#include <algorithm>
#include <stdexcept>
#include <memory>
#include <new>

// Dense reference schedule for Params.small and Params.smallNoisy. Public matrices
// are sampled directly instead of being expanded from a public hash seed.
namespace explut::pe {

using pre::Q;
using pre::I;
using pre::CDT;
using pre::Pair;
using Word = pre::U;

#ifdef __CUDACC__
inline void checked(cudaError_t e) {
    if (e != cudaSuccess) throw std::runtime_error(cudaGetErrorString(e));
}
template<class Job> __global__ void execute(Job job, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i < n) job(i);
}
#endif

// One launch produces disjoint indexed outputs. All dependencies, including
// access by the host to managed memory, follow a successful synchronization.
template<class Job> void launch(int n, Job job) {
#ifdef __CUDACC__
    execute<<<(n + 31) / 32, 32>>>(job,n);
    checked(cudaGetLastError());
    checked(cudaDeviceSynchronize());
#else
    for (int i = 0; i < n; ++i) job(i);
#endif
}

template<class T> struct Release {
    void operator()(T *p) const noexcept {
#ifdef __CUDACC__
        p->~T();
        cudaFree(p);
#else
        delete p;
#endif
    }
};
template<class T> auto buffer() {
#ifdef __CUDACC__
    T *p;
    checked(cudaMallocManaged(&p,sizeof(T)));
    ::new (p) T{};
#else
    auto p = new T{};
#endif
    return std::unique_ptr<T,Release<T>>(p);
}

// A table index is z + 2*x[read]. Intermediate outputs are exponents,
// and the last table produces a coefficient. A zero result authorizes.
struct Program {
    unsigned steps, read[2], table[2][4];
    unsigned reserved = 0;
    void validate() const {
        if (!steps || steps > 2) throw std::invalid_argument("BP length");
        for (unsigned i = 0; i < steps; ++i) {
            if (read[i] > 1) throw std::invalid_argument("BP read");
            for (auto x : table[i]) if (x > 1) throw std::invalid_argument("BP table");
        }
    }
};

// A tape is finite. Unbiased rejection, cutoff failures, invalid factors and
// exhausted substreams all abort the stage. Discard all outputs on exception.
struct Tape {
    const Word *words;
    Word size, used;
    bool padded = false;

    // In padded mode each primitive consumes its entire reservation even
    // when an early trial succeeds. The selected rank is the first word
    // in each triple, including step-one tables with unconditional acceptance.
    PRE_HD bool draw(const CDT &table,const Word *weights,I &z) {
        constexpr Word width=3*128;
        if (used>=size || (padded && size-used<width)) return false;
        pre::Tape sub{words+used,padded ? width : size-used,0};
        bool ok=table.draw(sub,weights,z);
        used+=padded ? width : sub.used;
        return ok;
    }
};

// The same adapters are selected by ADL in Sampler::samplePre.
PRE_HD inline bool gaussian(Tape &t,const Word *weights,Q center,Q sigma,I &z) {
    CDT table;
    return table.init(center,sigma,weights) && t.draw(table,weights,z);
}
PRE_HD inline bool normal(const CDT &table,Tape &t,const Word *weights,Q &z) {
    I a;
    if (!t.draw(table,weights,a)) return false;
    z=Q::integer(a)*Q::raw(0,Word(1)<<16);
    return true;
}

inline Word uniform(Tape &t, Word modulus) {
    if (t.used>=t.size || (t.padded && t.size-t.used<128))
        throw std::runtime_error("uniform reservation");
    Word start=t.used;
    for (int i=0;i<128 && t.used<t.size;++i) {
        Word sample=t.words[t.used++];
        if (sample >= (Word(0)-modulus)%modulus) {
            if (t.padded) t.used=start+128;
            return sample%modulus;
        }
    }
    throw std::runtime_error("uniform tape exhausted");
}

template<int L, int M> struct PE {
    static_assert((L == 4 && M == 24) || (L == 7 && M == 126));
    static constexpr int N=16, W=4, D=3, B=1024, T=L*D, J=2*T, A=M+T;
    static constexpr int packages=4, slots=packages*J*T*2, rowWords=32768;
    static constexpr Word paddedRowWords=(2*A+T)*N*384;
    // Setup draws M*T trap polynomials at q-independent signed width.
    // All rows except the two Q anchors and two Q compact rows use q.
    static constexpr Word setupWords=M*T*N*384ULL+
        ((M+2+10*J)+4*A+4*slots)*L*N*128ULL;
    static constexpr Word keyWords=(W*(3*J+T+1)+J)*N*384ULL+W*paddedRowWords;
    // The compact fixtures share their basis and key sampler. Only the
    // noisy fixture reserves CDT triples for fresh encryption error.
    static constexpr Word encWords(I errorCutoff) {
        return N*128ULL + (errorCutoff ? (A+1+6*J+slots)*N*384ULL : 0);
    }
    static constexpr I keyCutoff = L == 4 ? 6347743 : 10505694;
    using R = Ring<N,L,D,B>;
    using P = typename R::Poly;
    using S = pre::Sampler<N,M,1,L,D,B>;
    struct Matrix {
        struct Rows {
            P data[2*J];
            PRE_HD P *operator[](int i) { return data+i*J; }
            PRE_HD const P *operator[](int i) const { return data+i*J; }
        } row;
    };
    struct Row { P v[J]; };
    struct Config {
        R ring;
        Word weights[70];
        Q sigma, trapWidth, gadgetWidth;
        P p, half, gadget[J], unit, invW;
        PRE_HD static int group(int e) { return 1+8*(e&3); }
        PRE_HD static int shift(int pkg) { return pkg < 2 ? 0 : pkg-1; }
        PRE_HD static int index(int pkg,int j,int d,int side) {
            return ((pkg*J+j)*T+d)*2+side;
        }
        void init(const U *q, const U *aux, const Word *w, Pair s, Pair r, Pair g) {
            ring.init(q,aux);
            std::copy_n(w,70,weights);
            sigma={s,false,false}; trapWidth={r,false,false}; gadgetWidth={g,false,false};
            p={}; half={}; unit={}; invW={};
            for (auto &x : gadget) x={};
            for (int i=0; i<L; ++i) {
                U v=1;
                for (int k=0;k<L;++k) v = v*aux[k]%q[i];
                p.a[i][0]=v;
                half.a[i][0]=(q[i]+1)/2;
                unit.a[i][0]=1;
                invW.a[i][0]=(3*q[i]+1)/4;
                for (int d=0;d<D;++d)
                    gadget[i*D+d].a[i][0]=gadget[T+i*D+d].a[i][0]=(U(1)<<(10*d));
            }
        }
        PRE_HD P fromSigned(const I *v, bool big=false) const {
            P x{};
            for (int l=0;l<(big?2*L:L);++l)
                for (int i=0;i<N;++i) x.a[l][i] = pre::residue(v[i],ring.q[l]);
            return x;
        }
        P random(Tape &t, bool big=false) const {
            P x{};
            for (int l=0;l<(big?2*L:L);++l)
                for (int i=0;i<N;++i) x.a[l][i] = uniform(t,ring.q[l]);
            return x;
        }
        P noise(Tape &t,const CDT &table,I cutoff,bool big=false) const {
            I x[N];
            for (auto &v : x) {
                if (!t.draw(table,weights,v) || v < -cutoff || v > cutoff)
                    throw std::runtime_error("CDT failure or cutoff");
            }
            return fromSigned(x,big);
        }
        PRE_HD P move(const P &x,int exponent) const {
            P y{};
            for (int i=0;i<N;++i) {
                int j=(i+exponent)&(2*N-1);
                for (int l=0;l<L;++l) {
                    U a=x.a[l][i];
                    y.a[l][j&(N-1)]=j>=N && a ? ring.q[l]-a : a;
                }
            }
            return y;
        }
    };
    struct Public {
        P anchor[2][A], message[2];
        Matrix init, helper[3];
        Row top[packages];
        P compact[2][slots];
    };
    struct Master { I trap[M*T*N]; };
    struct Cipher {
        P anchor[A], message;
        Row init, helper[3], bottom[2];
        P compact[slots];
    };
    struct Gate { Matrix input, product; };
    struct Step { Gate branch[W]; Matrix output; };
    struct Key {
        Program program;
        Step steps[2];
        P anchor[W][A], compressed[W][T], id[W];
        Row helper[W][3], output;
    };
    struct Online { Row state, branch[W], routed; };

    // Statistical TrapGen [a | G-aT]. Randomly embed the first row in Q
    // by retaining the remainder u-p*round(u/p) from a uniform u in R_Q.
    struct peSetup {
        const Config *c; Public *pk; const Master *ms; const P *left;
        PRE_HD void operator()(int j) const {
            const R &r=c->ring;
            P x{};
            if (j<M) x=left[j];
            else {
                P acc{};
                for (int i=0;i<M;++i)
                    acc=r.mac(acc,left[i],c->fromSigned(ms->trap+(i*T+j-M)*N));
                x=r.sub(c->gadget[j-M],acc);
            }
            P &u=pk->anchor[0][j];
            u=r.add(u,r.mul(c->p,r.sub(x,r.down(u)),true),true);
        }
    };
    static void setup(const Config &c,Tape &t,Public &pk,Master &ms) {
        CDT table;
        if (!table.init({},c.trapWidth,c.weights)) throw std::runtime_error("trap width");
        for (auto &v : ms.trap)
            if (!t.draw(table,c.weights,v)) throw std::runtime_error("trap tape exhausted");
        struct Left { P v[M]; };
        auto a=buffer<Left>();
        for (P &x : a->v) x=c.random(t);
        for (auto &row : pk.anchor) for (P &x : row) x=c.random(t,true);
        launch(A,peSetup{&c,&pk,&ms,a->v});
        for (P &x : pk.message) x=c.random(t);
        for (P &x : pk.init.row.data) x=c.random(t);
        for (auto &h : pk.helper) for (P &x : h.row.data) x=c.random(t);
        for (int a0=0;a0<packages;++a0) for (int j=0;j<J;++j) {
            int e=c.shift(a0);
            pk.top[a0].v[j]= e ? c.ring.aut(pk.helper[3-e].row[0][j],c.group(e)) : c.random(t);
        }
        for (auto &row : pk.compact) for (P &x : row) x=c.random(t,true);
    }

    // Prelude. The destination holds the fresh error polynomials on entry.
    struct peEnc {
        const Config *c; const Public *pk; Cipher *ct; const P *s; int x0,x1; bool msg;
        PRE_HD void operator()(int j) const {
            const R &r=c->ring;
            if (j<A) ct->anchor[j]=r.add(ct->anchor[j],r.mac(pk->anchor[1][j],*s,pk->anchor[0][j],true),true);
            if (j==0) {
                ct->message=r.add(ct->message,r.mac(pk->message[1],*s,pk->message[0]));
                if (msg) ct->message=r.add(ct->message,c->half);
            }
            if (j>=J) return;
            for (int e=0;e<4;++e) {
                const Matrix &m=e ? pk->helper[e-1] : pk->init;
                P &dst=e ? ct->helper[e-1].v[j] : ct->init.v[j];
                P payload=j<T ? r.mul(r.aut(*s,c->group(e)),c->gadget[j]) : c->gadget[j];
                dst=r.add(dst,r.sub(r.mac(m.row[1][j],*s,m.row[0][j]),payload));
            }
            for (int a=0;a<2;++a) {
                P payload=j<T ? r.mul(*s,c->gadget[j]) : c->gadget[j];
                P &dst=ct->bottom[a].v[j];
                dst=r.add(dst,r.sub(c->move(payload,2*(a?x1:x0)),r.mul(*s,pk->top[a].v[j])));
            }
        }
    };
    PRE_HD static P bottom(const Config &c,const Public &pk,const Cipher &ct,int pkg,int j) {
        int e=c.shift(pkg);
        return e ? c.ring.aut(c.ring.sub(pk.helper[3-e].row[1][j],ct.helper[3-e].v[j]),c.group(e))
                 : ct.bottom[pkg].v[j];
    }
    struct peCompanion {
        const Config *c; const Public *pk; Cipher *ct; const P *s;
        PRE_HD void operator()(int offset) const {
            const R &r=c->ring;
            int a=offset/(2*T*J), j=offset/(2*T)%J, d=offset/2%T;
            P digit=r.digit(bottom(*c,*pk,*ct,a,j),d);
            P secret=r.aut(*s,c->group(c->shift(a)),true);
            P delta=r.mul(c->p,digit,true);
            if (!(offset&1)) delta=r.mul(secret,delta,true);
            P b=r.mac(pk->compact[1][offset],secret,pk->compact[0][offset],true);
            ct->compact[offset]=r.add(ct->compact[offset],r.sub(b,delta,true),true);
        }
    };
    static void enc(const Config &c,Tape &t,const Public &pk,int x0,int x1,bool msg,Cipher &ct,I errorCutoff) {
        if (unsigned(x0)>1 || unsigned(x1)>1) throw std::invalid_argument("attribute");
        auto s=buffer<P>();
        I secret[N];
        for (auto &v : secret) v=I(uniform(t,3))-1;
        *s=c.fromSigned(secret,true);
        CDT chi;
        if (errorCutoff && !chi.init({},Q::raw(3,3504881374004814807ULL),c.weights)) throw std::runtime_error("chi");
        auto error=[&](bool big=false) { return errorCutoff ? c.noise(t,chi,errorCutoff,big) : P{}; };
        for (P &x : ct.anchor) x=error(true);
        ct.message=error();
        for (P &x : ct.init.v) x=error();
        for (auto &h : ct.helper) for (P &x : h.v) x=error();
        for (auto &row : ct.bottom) for (P &x : row.v) x=error();
        for (P &x : ct.compact) x=error(true);
        launch(A,peEnc{&c,&pk,&ct,s.get(),x0,x1,msg});
        launch(slots,peCompanion{&c,&pk,&ct,s.get()});
    }

    // The cache stores routed A and pre-helper T for each edge. EvalCT
    // reads the same cached decompositions as EvalPK, never the trapdoor.
    struct Scratch { P digits[T][J], partial[2][J][T]; };
    struct peDigits {
        const Config *c; const Matrix *input; Scratch *work;
        PRE_HD void operator()(int i) const {
            int d=i/J, k=i%J;
            const R &r=c->ring;
            work->digits[d][k]=r.forward(r.digit(input->row[k/T][T+d],k%T));
        }
    };
    struct peMul {
        const Config *c; const Public *pk; const Cipher *ct; Scratch *work; int pkg;
        PRE_HD void operator()(int i) const {
            int row=i/(J*T), j=i/T%J, d=i%T;
            const R &r=c->ring;
            P sum{};
            for (int k=0;k<J;++k) {
                int a=c->index(pkg,j,d,k/T);
                const P &b=ct ? ct->compact[a] : pk->compact[row][a];
                P z=r.forward(r.dc(b,k%T));
                sum=r.pointwiseMac(sum,z,work->digits[d][k]);
            }
            work->partial[row][j][d]=r.inverse(sum);
        }
    };
    struct peProduct {
        const Config *c; const Public *pk; const Cipher *ct; const Scratch *work;
        const P *input; P *out; int pkg;
        PRE_HD void operator()(int i) const {
            int row=i/J, j=i%J;
            const R &r=c->ring;
            P sum{};
            P y{};
            if (ct) y=bottom(*c,*pk,*ct,pkg,j);
            for (int d=0;d<T;++d) {
                // No companion for the top row. Its digits are public.
                sum=r.mac(sum,input[row*J+d],r.digit(pk->top[pkg].v[j],d));
                if (ct) sum=r.mac(sum,input[T+d],r.digit(y,d));
                sum=r.add(sum,work->partial[row][j][d]);
            }
            out[i]=sum;
        }
    };
    struct peSwitch {
        const R *r; const P *src; P *dst; int k;
        PRE_HD void operator()(int i) const { dst[i]=r->aut(src[i],k); }
    };
    struct peHelper {
        const R *r; const P *helper; const Matrix *product; P *out; bool online;
        PRE_HD void operator()(int i) const {
            int row=i/J, j=i%J;
            P sum{};
            for (int k=0;k<J;++k)
                sum=r->mac(sum,helper[row*J+k],r->digit(product->row[k/T][j],k%T));
            out[i]=online ? r->add(out[i],sum) : sum;
        }
    };
    struct peLut {
        const Config *c; const Program *program; int step; const Matrix *pkBranches;
        const Row *ctBranches; P *out;
        PRE_HD void operator()(int i) const {
            int row=i/J, j=i%J;
            const R &r=c->ring;
            P sum{};
            for (int e=0;e<W;++e) {
                P v{};
                for (int u=0;u<W;++u) {
                    int value=program->table[step][u];
                    bool last=unsigned(step+1)==program->steps;
                    if (!last || value)
                        v=r.add(v,c->move(c->invW,(last?0:value)-c->group(e)*u));
                }
                P g=r.mul(v,c->gadget[j]);
                for (int d=0;d<T;++d) {
                    int k=(j/T)*T+d;
                    const P &a=ctBranches ? ctBranches[e].v[k] : pkBranches[e].row[row][k];
                    sum=r.mac(sum,a,r.digit(g,d));
                }
            }
            out[i]=sum;
        }
    };

    static void product(const Config &c,const Public &pk,const Cipher *ct,
                        const Matrix &routed,const P *src,P *dst,int pkg,Scratch &work) {
        int n=ct ? J : 2*J;
        launch(T*J,peDigits{&c,&routed,&work});
        launch(n*T,peMul{&c,&pk,ct,&work,pkg});
        launch(n,peProduct{&c,&pk,ct,&work,src,dst,pkg});
    }
    // e=1,2 have parent 0. e=3 has parent 1 and appends the high bit.
    static void evalPK(const Config &c,const Public &pk,Key &key) {
        auto work=buffer<Scratch>();
        struct Branches { Matrix state[W]; };
        auto b=buffer<Branches>();
        for (unsigned t=0;t<key.program.steps;++t) {
            Step &s=key.steps[t];
            for (int e=0;e<W;++e) {
                Gate &g=s.branch[e];
                int shift=e==3 ? 2 : e;
                int pkg=e ? shift+1 : key.program.read[t];
                const Matrix &prev=e ? b->state[e-shift] : t ? key.steps[t-1].output : pk.init;
                launch(2*J,peSwitch{&c.ring,prev.row[0],g.input.row[0],c.group(shift)});
                product(c,pk,nullptr,g.input,g.input.row[0],g.product.row[0],pkg,*work);
                if (e) launch(2*J,peHelper{&c.ring,pk.helper[shift-1].row[0],&g.product,
                                              b->state[e].row[0],false});
                else b->state[e]=g.product;
            }
            launch(2*J,peLut{&c,&key.program,int(t),b->state,nullptr,s.output.row[0]});
        }
    }
    static void evalCT(const Config &c,const Public &pk,const Key &key,const Cipher &ct,Online &o) {
        auto work=buffer<Scratch>();
        o.state=ct.init;
        for (unsigned t=0;t<key.program.steps;++t) {
            const Step &s=key.steps[t];
            for (int e=0;e<W;++e) {
                const Gate &g=s.branch[e];
                int shift=e==3 ? 2 : e;
                int pkg=e ? shift+1 : key.program.read[t];
                const Row &prev=e ? o.branch[e-shift] : o.state;
                launch(J,peSwitch{&c.ring,prev.v,o.routed.v,c.group(shift)});
                product(c,pk,&ct,g.input,o.routed.v,o.branch[e].v,pkg,*work);
                if (e) launch(J,peHelper{&c.ring,ct.helper[shift-1].v,&g.product,o.branch[e].v,true});
            }
            launch(J,peLut{&c,&key.program,int(t),nullptr,o.branch,o.state.v});
        }
    }

    struct Sampling {
        typename S::Input input[W];
        typename S::Offline offline;
        typename S::Draw draw[W];
        typename S::Scale scale;
        const Word *coins;
        Word stride;
        bool padded;
        bool factorOK[N], drawOK[W];
    };
    struct peFactor {
        Sampling *w;
        PRE_HD void operator()(int slot) const {
            auto &o=w->offline;
            for (int a=0;a<M*T;++a) {
                Q v[N];
                for (int k=0;k<N;++k) v[k]=Q::integer(w->input[0].trap[a*N+k]);
                o.trap[slot*M*T+a]=pre::embed<N>(v,o.roots,slot);
            }
            w->factorOK[slot]=S::factorSlot(w->scale,o.trap+slot*M*T,o.lower+slot*M*M);
        }
    };
    // Residual in group row i, with extension coordinates sampled first.
    // Each helper at row a contributes a negative gadget to row a+e.
    struct peKeyGen {
        const Config *c; const Public *pk; const Key *key; Sampling *w;
        PRE_HD void operator()(int i) const {
            const R &r=c->ring;
            P y{};
            if (!i) {
                y=pk->message[0];
                const auto &out=key->steps[key->program.steps-1].output;
                for (int j=0;j<J;++j) y=r.sub(y,r.mul(out.row[0][j],key->output.v[j]));
            }
            for (int e=1;e<W;++e) for (int j=0;j<J;++j) {
                P h=r.aut(pk->helper[e-1].row[0][j],c->group(i));
                y=r.sub(y,r.mul(h,key->helper[i][e-1].v[j]));
                if (j<T) y=r.mac(y,c->gadget[j],key->helper[(i+W-e)&3][e-1].v[j]);
            }
            for (int d=0;d<T;++d) {
                P b=r.aut(r.dc(pk->anchor[0][0],d),c->group(i));
                y=r.sub(y,r.mul(b,key->compressed[i][d]));
            }
            y=r.aut(r.sub(y,key->id[i]),c->group(W-i));
            for (int l=0;l<L;++l)
                for (int j=0;j<N;++j) w->input[i].target[l*N+j]=y.a[l][j];
        }
    };
    struct peSample {
        const Config *c; Sampling *w; Key *key;
        PRE_HD void operator()(int i) const {
            Tape t{w->coins+i*w->stride,w->stride,0,w->padded};
            const auto &in=w->input[i];
            auto &draw=w->draw[i];
            w->drawOK[i]=false;
            if (!S::samplePre(in,w->offline,t,c->weights,draw)) return;
            if (w->padded && t.used!=t.size) return;
            P check{};
            for (int j=0;j<A;++j) {
                P b{};
                for (int l=0;l<L;++l)
                    for (int k=0;k<N;++k) b.a[l][k]=in.a[(j*L+l)*N+k];
                for (int k=0;k<N;++k) {
                    I z=draw.x[j*N+k];
                    if (z < -keyCutoff || z > keyCutoff) return;
                }
                P x=c->fromSigned(draw.x+j*N);
                check=c->ring.mac(check,b,x);
                key->anchor[i][j]=c->ring.aut(x,c->group(i));
            }
            for (int l=0;l<L;++l)
                for (int k=0;k<N;++k) if (check.a[l][k]!=in.target[l*N+k]) return;
            w->drawOK[i]=true;
        }
    };
    static void keyGen(const Config &c,Tape &t,const Public &pk,const Master &ms,
                       const Program &program,Key &key) {
        program.validate();
        key.program=program;
        evalPK(c,pk,key);
        CDT table;
        if (!table.init({},c.sigma,c.weights)) throw std::runtime_error("key width");
        auto draw=[&]() { return c.noise(t,table,keyCutoff); };
        for (auto &a : key.helper) for (auto &row : a) for (P &x : row.v) x=draw();
        for (auto &a : key.compressed) for (P &x : a) x=draw();
        for (P &x : key.id) x=draw();
        for (P &x : key.output.v) x=draw();
        auto w=buffer<Sampling>();
        auto &in=w->input[0];
        in.s=c.sigma; in.r=c.trapWidth; in.g=c.gadgetWidth;
        std::copy_n(ms.trap,M*T*N,in.trap);
        for (int l=0;l<L;++l) in.primes[l]=c.ring.q[l];
        for (int j=0;j<A;++j) {
            P b=c.ring.down(pk.anchor[0][j]);
            for (int l=0;l<L;++l) std::copy_n(b.a[l],N,in.a+(j*L+l)*N);
        }
        for (int i=1;i<W;++i) w->input[i]=in;
        // Contiguous disjoint reservations make the draw independent of the
        // scheduler. The ignored suffix of each row is never reassigned.
        w->padded=t.padded;
        w->stride=t.padded ? paddedRowWords : rowWords;
        Word count=W*w->stride;
        if (t.used>t.size || count>t.size-t.used) throw std::runtime_error("SamplePre reservation");
#ifdef __CUDACC__
        Word *raw;
        checked(cudaMallocManaged(&raw,count*sizeof(Word)));
        std::unique_ptr<Word,Release<Word>> coins(raw);
        std::copy_n(t.words+t.used,count,raw);
        w->coins=raw;
#else
        w->coins=t.words+t.used;
#endif
        t.used+=count;
        if (!w->scale.init(in.s,in.r,in.g)) throw std::runtime_error("SamplePre scale");
        pre::makeRoots<N>(w->offline.roots);
        w->offline.bottom=w->scale.bottom;
        w->offline.cross=w->scale.cross;
        launch(N,peFactor{w.get()});
        for (bool ok : w->factorOK) if (!ok) throw std::runtime_error("SamplePre factor");
        launch(W,peKeyGen{&c,&pk,&key,w.get()});
        launch(W,peSample{&c,w.get(),&key});
        for (bool ok : w->drawOK) if (!ok) throw std::runtime_error("SamplePre equation, cutoff or draw");
    }

    struct Phase { P row[W]; P phase; bool bit; };
    struct peDec {
        const Config *c; const Public *pk; const Key *key; const Cipher *ct;
        const Row *out; Phase *result;
        PRE_HD void operator()(int i) const {
            const R &r=c->ring;
            P sum{};
            for (int j=0;j<A;++j) {
                P b=r.sub(r.down(ct->anchor[j]),r.down(pk->anchor[1][j]));
                sum=r.mac(sum,r.aut(b,c->group(i)),key->anchor[i][j]);
            }
            for (int e=1;e<W;++e) for (int j=0;j<J;++j) {
                P h=r.aut(r.sub(ct->helper[e-1].v[j],pk->helper[e-1].row[1][j]),c->group(i));
                if (j>=T) h=r.add(h,c->gadget[j]);
                sum=r.mac(sum,h,key->helper[i][e-1].v[j]);
            }
            for (int d=0;d<T;++d) {
                P b=r.sub(r.dc(ct->anchor[0],d),r.dc(pk->anchor[1][0],d));
                sum=r.mac(sum,r.aut(b,c->group(i)),key->compressed[i][d]);
            }
            // The identity extension's decryption row is zero.
            if (!i) {
                const auto &a=key->steps[key->program.steps-1].output;
                for (int j=0;j<J;++j)
                    sum=r.mac(sum,r.sub(out->v[j],a.row[1][j]),key->output.v[j]);
            }
            result->row[i]=sum;
        }
    };
    struct peDecode {
        const R *r; const Public *pk; const Cipher *ct; Phase *result;
        PRE_HD void operator()(int) const {
            P z=r->sub(ct->message,pk->message[1]);
            for (int i=0;i<W;++i) z=r->sub(z,result->row[i]);
            result->phase=z;
            result->bit=r->decode(z);
        }
    };
    static bool dec(const Config &c,const Public &pk,const Key &key,const Cipher &ct,Phase &result) {
        auto o=buffer<Online>();
        evalCT(c,pk,key,ct,*o);
        launch(W,peDec{&c,&pk,&key,&ct,&o->state,&result});
        launch(1,peDecode{&c.ring,&pk,&ct,&result});
        return result.bit;
    }
};
} // namespace explut::pe
