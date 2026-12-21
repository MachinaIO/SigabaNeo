// Differential execution of real padded queries. The unmodified CPU
// implementation supplies both the initial image and independent final
// outputs. The specializations below only observe inputs before each CPU loop.
#define main pe_reference_main
#include "explut_pe_check.cu"
#undef main
#include "ReplayMemory.h"
#include "Kernels.h"
#include <fstream>
#include <iostream>
#include <string>

namespace explut::pe {
template<class T> struct Capture {
    inline static Capture *active = nullptr;
    typename T::P left[T::A-T::T], anchor[T::A], secret;
    typename T::Sampling sample;
    typename T::Cipher ct;
    std::vector<Word> coins;

    void save(typename T::peSetup j) {
        std::copy_n(j.left,T::A-T::T,left);
        std::copy_n(j.pk->anchor[0],T::A,anchor);
    }
    void save(typename T::peFactor j) {
        sample=*j.w;
        coins.assign(j.w->coins,j.w->coins+T::W*j.w->stride);
        sample.coins=coins.data();
        // These fields must instead be filled from the replay's Setup.
        for (auto &in : sample.input) {
            std::memset(in.a,0,sizeof in.a);
            std::memset(in.trap,0,sizeof in.trap);
        }
    }
    void save(typename T::peEnc j) {
        secret=*j.s;
        ct=*j.ct;
    }
};
#define OBSERVE(L,M,job) \
    template<> void launch(int n,PE<L,M>::job j) { \
        Capture<PE<L,M>>::active->save(j); \
        for (int i=0;i<n;++i) j(i); \
    }
OBSERVE(4,24,peSetup)
OBSERVE(4,24,peFactor)
OBSERVE(4,24,peEnc)
OBSERVE(7,126,peSetup)
OBSERVE(7,126,peFactor)
OBSERVE(7,126,peEnc)
#undef OBSERVE
} // namespace explut::pe

namespace {
using namespace native;
static_assert(__BYTE_ORDER__ == __ORDER_LITTLE_ENDIAN__ && sizeof(void*)==8);
void require(bool ok, const char *why) { if (!ok) throw std::runtime_error(why); }

struct Replay {
    Heap heap;
    std::string stem;
    std::ofstream abi, plan, stats;
    bool images;
    unsigned serial=0;
    int grids=0, active=0, padding=0;
    size_t checked=0;

    Replay(std::string name,bool emit) : stem(name), abi(name+".abi"),
        stats(name+".csv"), images(emit) {
        stats.exceptions(std::ios::badbit | std::ios::failbit);
        stats<<"grid,kernel,active,padded,reads,read_bytes,writes,write_bytes,"
               "distinct_read_bytes,distinct_write_bytes,shared_read_bytes,"
               "local_reads,local_read_bytes,local_writes,local_write_bytes,param_reads,param_read_bytes\n";
        abi.exceptions(std::ios::badbit | std::ios::failbit);
    }
    template<class J> void grid(const char *name, Kernel kernel, int n, J job) {
        static_assert(std::is_trivially_copyable_v<J> && sizeof(J)%8==0);
        __builtin_clear_padding(&job);
        auto args=reinterpret_cast<const Byte *>(&job);
        abi<<name<<" "<<n;
        for (size_t i=0;i<sizeof job;i+=8) abi<<" "<<load<Addr>(args+i);
        abi<<"\n";
        if (images) plan<<"run "<<name<<" "<<n<<" "<<n<<" 0 "<<image(args,sizeof job)<<"\n";
        int physical=(n+31)/32*32;
        heap.clearWrites();
        std::cout<<stem<<" grid "<<++grids<<" "<<name<<" active="<<n
                 <<" padded="<<physical-n<<std::endl;
        active+=n;
        padding+=physical-n;
        heap.beginGrid();
        for (int lane=0;lane<physical;++lane) {
            heap.selectLane(lane);
            auto &a=heap.access;
            auto before=a.read.events+a.write.events;
            kernel(heap,args,n,lane);
            if (lane>=n) require(before==a.read.events+a.write.events,"padding touched heap");
        }
        heap.wait();
        auto &a=heap.access;
        require(a.read.events && a.write.events && a.param.events>=unsigned(physical),
                "missing access instrumentation");
        auto counts=[&](Count v){ stats<<","<<v.events<<","<<v.bytes; };
        stats<<grids<<","<<name<<","<<n<<","<<physical-n;
        counts(a.read); counts(a.write);
        stats<<","<<a.distinctRead<<","<<a.distinctWrite<<","<<a.shared;
        counts(a.localRead); counts(a.localWrite); counts(a.param);
        stats<<"\n";
        for (int lane=0;lane<n;++lane) job(lane);
    }
    // Each comparison requires fresh stores, even for zero outputs.
    void check(const void *p, size_t n, bool emit=true) {
        Addr a=uintptr_t(p);
        auto &r=heap.find(a,n);
        auto expected=static_cast<const Byte *>(p);
        for (size_t i=0;i<n;++i) {
            auto j=a-r.base+i;
            if (r.written[j]!=1 || r.bytes[j]!=expected[i])
                throw std::runtime_error("missing or wrong byte at offset "+std::to_string(j));
            r.written[j]=2;
        }
        if (emit && plan.is_open()) plan<<"check "<<a<<" "<<image(p,n)<<"\n";
        checked+=n;
    }
    void complex(const explut::pre::C *p, size_t n) {
        static_assert(sizeof(explut::pre::C)==48 && offsetof(explut::pre::Q,bad)==17);
        if (images) plan<<"complex "<<uintptr_t(p)<<" 48 "<<image(p,n*sizeof(*p))<<"\n";
        auto &region=heap.find(uintptr_t(p),n*sizeof(*p));
        auto flags=region.written.data()+(uintptr_t(p)-region.base);
        for (size_t i=0;i<n;++i) {
            check(&p[i].re,18,false);
            check(&p[i].im,18,false);
            // PTX may use a vector store covering the six padding bytes.
            for (int offset : {18,42}) std::memset(flags+48*i+offset,2,6);
        }
    }
    std::string image(const void *data,size_t n) {
        auto path=stem+"-"+std::to_string(serial++)+".bin";
        std::ofstream out(path,std::ios::binary);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out.write(static_cast<const char *>(data),n);
        out.close();
        return path;
    }

    // ReplayChecks runs a contiguous chain of grids. A new segment starts
    // from native replay bytes at a host transition or diagnostic checkpoint.
    // Only the native run carries one heap all the way through the graph.
    void begin(const std::string &part,size_t regions) {
        if (!images) return;
        plan.open(stem+"-"+part+stem.back()+".plan");
        plan.exceptions(std::ios::badbit | std::ios::failbit);
        for (size_t i=0;i<regions;++i) {
            auto &r=heap.regions.at(i);
            size_t end=r.bytes.size();
            while (end && !r.bytes[end-1]) --end;
            plan<<"alloc "<<r.base<<" "<<r.bytes.size()<<" "
                <<(i==10 ? "-" : image(r.bytes.data(),end))<<"\n";
        }
    }
    void end() { if (images) plan.close(); }
};

template<int L,int M> void run(const std::string &stem,I errorCutoff,bool two,bool images) {
    using T=PE<L,M>;
    using P=typename T::P;
    constexpr int A=T::A,D=T::T,J=T::J;
    auto c=buffer<typename T::Config>();
    U q[L],p[L];
    std::copy_n(vectors_pe::small_q,L,q);
    std::copy_n(vectors_pe::small_p,L,p);
    auto sigma=vectors_pe::small_s;
    if constexpr (L==4) {
        std::copy_n(vectors_pe::small_q+4,3,p);
        p[3]=vectors_pe::small_p[0];
        sigma={976575,18334920392339118982ULL};
    }
    c->init(q,p,vectors_pe::weights,sigma,vectors_pe::small_r,vectors_pe::small_g);
    auto input=buffer<Capture<T>>();
    auto pk=buffer<typename T::Public>();
    auto key=buffer<typename T::Key>();
    auto master=buffer<typename T::Master>();
    auto refCT=buffer<typename T::Cipher>();
    auto ref=buffer<typename T::Phase>();
    // Same SplitMix64 stream and padded reservations as explut_pe_check.cu.
    Word seed=1584;
    std::vector<Word> tape;
    auto fresh=[&](Word n) {
        tape.resize(n);
        for (auto &v : tape) v=word(seed);
        return Tape{tape.data(),n,0,true};
    };
    Capture<T>::active=input.get();
    auto t=fresh(T::setupWords);
    T::setup(*c,t,*pk,*master);
    require(t.used==t.size,"Setup tape");
    t=fresh(T::keyWords);
    Program program=two ? Program{2,{0,1},{{0,0,1,1},{0,1,1,0}}}
                        : Program{1,{0,0},{{1,1,0,0},{0,0,0,0}}};
    T::keyGen(*c,t,*pk,*master,program,*key);
    require(t.used==t.size,"KeyGen tape");
    t=fresh(T::encWords(errorCutoff));
    T::enc(*c,t,*pk,1,0,true,*refCT,errorCutoff);
    require(t.used==t.size,"Enc tape");
    T::dec(*c,*pk,*key,*refCT,*ref);
    Capture<T>::active=nullptr;
    std::vector<Word>().swap(tape);
    auto refPK=buffer<typename T::Public>();
    auto refKey=buffer<typename T::Key>();
    *refPK=*pk;
    *refKey=*key;
    std::copy_n(input->anchor,A,pk->anchor[0]);
    std::memset(key->steps,0,sizeof key->steps);
    std::memset(key->anchor,0,sizeof key->anchor);
    auto *ct=&input->ct;
    auto *w=&input->sample;
    auto *secret=&input->secret;
    auto *left=input->left;
    auto scratch=buffer<typename T::Scratch>();
    auto online=buffer<typename T::Online>();
    auto phase=buffer<typename T::Phase>();
    std::vector<typename T::Matrix> branches(4);
    Replay r(stem,images);
    auto &h=r.heap;
    auto add=[&](auto *ptr,size_t count=1){ h.add(ptr,count*sizeof(*ptr)); };
    add(c.get()); add(pk.get()); add(ct); add(key.get()); add(w); add(scratch.get());
    add(online.get()); add(master.get()); add(secret); add(left,M); add(phase.get());
    add(branches.data(),4); add(w->coins,4*w->stride);
    r.abi<<L<<" "<<M<<" "<<program.steps;
    for (int i : {0,1,2,3,7,9,8,4,5,11,6,10}) r.abi<<" "<<h.regions[i].base;
    r.abi<<" "<<uintptr_t(w->factorOK)<<" "<<uintptr_t(w->drawOK)<<"\n";

#define GRID(name,n,...) do { \
    static_assert(sizeof(typename T::name)==(L==4 ? name##4Size : name##7Size)); \
    r.grid(#name,L==4 ? name##4 : name##7,n,typename T::name{__VA_ARGS__}); \
} while(false)
    // The first eleven allocations match ReplayChecks.layout. The next
    // two are the offline branch buffer and the sample tape, respectively.
    r.begin("setup",11);
    GRID(peSetup,A,c.get(),pk.get(),master.get(),left);
    r.check(pk->anchor[0],sizeof pk->anchor[0]);
    require(!std::memcmp(refPK.get(),pk.get(),sizeof *pk),"CPU public mismatch");
    auto projected=c->ring.down(pk->anchor[0][0]);
    if (images) r.plan<<"down "<<r.image(&projected,sizeof(P)/2)<<"\n";
    r.end();
    auto eval=[&](bool on,int step) {
        r.begin(step ? (on ? "onlineB" : "firstB") : (on ? "online" : "first"),12);
        auto &s=key->steps[step];
        auto cipher=on ? ct : nullptr;
        int n=on ? J : 2*J;
        for (int e=0;e<4;++e) {
            int shift=e==3 ? 2 : e, pkg=e ? shift+1 : key->program.read[step];
            auto &g=s.branch[e];
            auto src=on ? (e ? online->branch[e-shift].v : online->state.v)
                        : (e ? branches[e-shift] : step ? key->steps[step-1].output : pk->init).row[0];
            auto route=on ? online->routed.v : g.input.row[0];
            auto dest=on ? online->branch[e].v : g.product.row[0];
            GRID(peSwitch,n,&c->ring,src,route,c->group(shift));
            r.check(route,n*sizeof(P));
            GRID(peDigits,D*J,c.get(),&g.input,scratch.get());
            r.check(scratch->digits,sizeof scratch->digits);
            GRID(peMul,n*D,c.get(),pk.get(),cipher,scratch.get(),pkg);
            r.check(scratch->partial,n*D*sizeof(P));
            GRID(peProduct,n,c.get(),pk.get(),cipher,scratch.get(),route,dest,pkg);
            r.check(dest,n*sizeof(P));
            if (e) {
                auto helper=on ? ct->helper[shift-1].v : pk->helper[shift-1].row[0];
                auto dst=on ? dest : branches[e].row[0];
                GRID(peHelper,n,&c->ring,helper,&g.product,dst,on);
                r.check(dst,n*sizeof(P));
            } else if (!on) {
                r.end();
                h.copy(&branches[0],&g.product,sizeof g.product);
                branches[0]=g.product;
                r.check(&branches[0],sizeof g.product);
                r.begin(step ? "branchesB" : "branches",12);
            }
        }
        auto out=on ? online->state.v : s.output.row[0];
        GRID(peLut,n,c.get(),&key->program,step,on ? nullptr : branches.data(),
             on ? online->branch : nullptr,out);
        r.check(out,n*sizeof(P));
        r.end();
    };
    for (unsigned step=0;step<program.steps;++step) eval(false,step);

    // Dense.prepare on the published heap, checked against the CPU projection.
    auto ring=load<typename T::R>(h.read(uintptr_t(c.get()),sizeof(typename T::R)));
    for (auto &in : w->input) {
        h.copy(in.trap,master->trap,sizeof in.trap);
        std::memcpy(in.trap,master->trap,sizeof in.trap);
        r.check(in.trap,sizeof in.trap);
        for (int j=0;j<A;++j) {
            auto &x=pk->anchor[0][j];
            // Dense.down uses direct modular arithmetic. The CPU oracle
            // independently uses the production Shoup projection.
            P actual=load<P>(h.read(uintptr_t(&x),sizeof x));
            for (int i=0;i<16;++i) {
                for (int t=0;t<2*L;++t)
                    require(actual.a[t][i]<ring.q[t],"noncanonical Setup");
                for (int t=2*L-1;t>=L;--t) {
                    U d=ring.q[t], rem=actual.a[t][i];
                    for (int u=0;u<t;++u) {
                        U mod=ring.q[u], inv=ring.inv[t][u].w;
                        require(d*inv%mod==1,"projection inverse");
                        auto &v=actual.a[u][i];
                        v=(v+mod-rem%mod+(rem>d/2 ? d%mod : 0))*inv%mod;
                    }
                }
            }
            P expected=c->ring.down(x);
            auto dst=in.a+j*L*16;
            std::memcpy(h.write(uintptr_t(dst),sizeof(P)/2),actual.a,sizeof(P)/2);
            std::memcpy(dst,expected.a,sizeof(P)/2);
        }
        r.check(in.a,sizeof in.a);
    }
    r.begin("sample",13);
    GRID(peFactor,16,w);
    r.check(w->factorOK,16);
    for (bool ok : w->factorOK) require(ok,"factor rejected");
    r.complex(w->offline.trap,M*D*16);
    r.complex(w->offline.lower,M*M*16);
    GRID(peKeyGen,4,c.get(),pk.get(),key.get(),w);
    for (auto &in : w->input) r.check(in.target,sizeof in.target);
    GRID(peSample,4,c.get(),w,key.get());
    r.check(w->drawOK,4);
    for (bool ok : w->drawOK) require(ok,"draw rejected");
    r.check(w->draw,sizeof w->draw);
    r.check(key->anchor,sizeof key->anchor);
    r.end();
    require(!std::memcmp(refKey.get(),key.get(),sizeof *key),"CPU key mismatch");
    r.begin("enc",11);
    GRID(peEnc,A,c.get(),pk.get(),ct,secret,1,0,true);
    r.check(ct,offsetof(typename T::Cipher,compact));
    GRID(peCompanion,T::slots,c.get(),pk.get(),ct,secret);
    r.check(ct->compact,sizeof ct->compact);
    require(!std::memcmp(refCT.get(),ct,sizeof *ct),"CPU ciphertext mismatch");
    r.end();
    h.copy(&online->state,&ct->init,sizeof ct->init);
    online->state=ct->init;
    r.check(&online->state,sizeof online->state);
    for (unsigned step=0;step<program.steps;++step) eval(true,step);
    r.begin("tail",11);
    GRID(peDec,4,c.get(),pk.get(),key.get(),ct,&online->state,phase.get());
    r.check(phase->row,sizeof phase->row);
    GRID(peDecode,1,&c->ring,pk.get(),ct,phase.get());
    r.check(&phase->phase,sizeof(P));
    r.check(&phase->bit,1);
    h.clearWrites();
    r.end();
#undef GRID
    require(!std::memcmp(ref.get(),phase.get(),5*sizeof(P)+1),"CPU phase mismatch");
    // The ABI fixture fixes x=10. This is authorized for the one-step
    // query and rejected by XOR. The latter only requires host agreement.
    if (!two) require(phase->bit,"authorized fixture failed");
    require(r.grids==(two ? 88 : 48) &&
            r.active==(L==4 ? (two ? 15653 : 9029) : (two ? 45683 : 26531)) &&
            r.padding==(L==4 ? (two ? 763 : 475) : (two ? 1549 : 861)),"incomplete schedule");
    r.stats.close();
    r.abi.close();
    std::cout<<stem<<" native byte comparisons passed grids="<<r.grids<<" active="<<r.active
             <<" padded="<<r.padding<<" checked="<<r.checked<<" factor=16 draw=4"
             <<" separated="<<r.grids<<" steps="<<program.steps<<" cutoff="<<errorCutoff<<" x=10 message=1 decoded="<<phase->bit<<std::endl;
}
} // namespace

int main(int argc,char **argv) try {
    bool accessOnly=argc==4 && std::string(argv[3])=="--access-only";
    require(argc==3 || accessOnly,"usage: full-replay DIRECTORY [xor-]PROFILE [--access-only]");
    std::string profile=argv[2], stem=std::string(argv[1])+"/"+profile;
    bool two=profile.rfind("xor-",0)==0;
    if (two) profile=profile.substr(4);
    if (profile=="legacy4") run<4,24>(stem,0,two,!accessOnly);
    else if (profile=="small7") run<7,126>(stem,vectors_pe::small_errorCutoff,two,!accessOnly);
    else if (profile=="noisy7") run<7,126>(stem,vectors_pe::smallNoisy_errorCutoff,two,!accessOnly);
    else throw std::runtime_error("unknown profile");
} catch (const std::exception &e) {
    std::cerr<<"Full replay failure: "<<e.what()<<"\n";
    return 1;
}
