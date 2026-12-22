#include "explut_pe_stream.cuh"
#include "calendar_tape_check.cuh"
#include <cstring>
#include <chrono>
#include <cstdlib>
#include <string>
namespace fixtures {
using explut::pre::U;
using explut::pre::Pair;
struct Vector { Pair a,b,m,d,r; bool overflowMul,overflowDiv; };
#include "preimage_tables.h"
}
using namespace explut::calendar;
using namespace fixtures;
// All extension CDT coordinates of this regression tape passed the cutoff.
static constexpr U keySeed=1591;
template<size_t towers>
static void checkTransformExtent() {
    constexpr int limit=0x7fffffffU/(16*towers);
    require(packed::transformBlocks<towers>(limit)==size_t(limit)*16*towers,
            "last legal transform grid");
    packed::transform<towers>(nullptr,nullptr,0,false);
    for(int count:{-1,limit+1,1<<28}) {
        bool rejected=false;
        try { (void)packed::transformBlocks<towers>(count); }
        catch(const std::invalid_argument &) { rejected=true; }
        require(rejected,"unsupported transform grid");
    }
}
static void smoke(Engine &e) {
    checkTransformExtent<2>();
    checkTransformExtent<15>();
    checkTransformExtent<30>();
    for(int m=0;m<32;++m) for(int d=0;d<32;++d) {
        bool yes=(m==1 && d>=15) || (m==2 && d>=1 && d<=29) || (m==3 && d>=1 && d<=15);
        require(predicate(m,d)==!yes,"calendar boundary");
    }
    for(int pkg=2;pkg<32;++pkg) {
        int k=shift(pkg);
        for(int h:{k,W-k})
            require(std::find(e.indices.begin(),e.indices.end(),h)!=e.indices.end(),"missing helper");
    }
    Spectral::smoke(weights,calendar_s,calendar_r,calendar_g);
    Public pk{1584,{}};
    Block b(2),down(1),a(1),f(1),z(1),y(1);
    e.uniform(b.p,1,1584,true);
    project(e.r,b.p,down.p,1);
    ntt(e.r,down.p,1,false);
    ntt(e.r,b.p,1,false,true);
    e.uniform(a.p,1,1585);
    apply(P,peSetupEmbed{e.r,e.t,b.p,a.p,down.p,0});
    ntt(e.r,b.p,1,true,true);
    pk.anchor=readback(b.p,2*P);
    project(e.r,b.p,f.p,1);
    ntt(e.r,f.p,1,false);
    require(readback(f.p,P)==readback(a.p,P),"TrapGen lift");
    e.noise(z.p,1,1590,false,true);
    e.dot(f.p,a.p,z.p,1,1,0,true);
    e.op(y.p,f.p,1,1,37,true);
    e.op(f.p,y.p,1,1,W-37,true);
    e.dot(f.p,a.p,z.p,1,-1);
    require(readback(f.p,P)==std::vector<V>(P),"slot contraction");
    auto ct=e.enc(pk,1586,2,29,true);
    ct.anchor(b.p,0,1);
    ntt(e.r,b.p,1,true,true);
    project(e.r,b.p,y.p,1,29);
    digits(e.r,y.p,f.p,1,28,1);
    ntt(e.r,f.p,1,false);
    ct.message(y.p);
    e.dot(y.p,f.p,z.p,1,-1);
    ntt(e.r,y.p,1,true);
    std::printf("Calendar n=32768 q=15 p=15 D=30 m_B=295 B=16 W=256 helpers=45 "
                "key_length=774716 date_cases=1024 digest=%016llx\n",
                (unsigned long long)digest(readback(y.p,P).data(),P));
}
static void edge(Engine &e) {
    // One full high-digit edge, with the same live parent count as EvalCT.
    Public pk{stream(1584,1),{}};
    auto ct=e.enc(pk,1600,2,29,false);
    Block state(3*J),root(3*J),parent(3*J);
    state.clear();
    e.helper(pk,parent.p,0,0);
    e.helper(pk,parent[J],1,0);
    ct.helper(parent[2*J],0);
    e.op(root.p,parent.p,3*J,1,1,true);
    auto switched=e.branch(pk,{ct},readback(root.p,root.size),17,1);
    Block leaf(3*J);
    upload(leaf.p,switched.data(),leaf.size);
    e.lut(leaf,state,3,0,17);
    std::printf("Calendar full switching edge and LUT digest=%016llx\n",
                (unsigned long long)digest(readback(state.p,state.size).data(),state.size));
}
// 15 primes below 2^24. Reconstruct the phase residual and modulus
// in base 10^9 so the logged margin is exact and directly readable.
struct Wide {
    std::array<U,13> a{};
    void addMul(const Wide &b,U k) {
        U carry=0;
        for(size_t i=0;i<a.size();++i) {
            U v=a[i]+k*b.a[i]+carry;
            a[i]=v%1000000000;
            carry=v/1000000000;
        }
        require(!carry,"CRT overflow");
    }
    U divide(U d) {
        U rem=0;
        for(size_t i=a.size();i--;) {
            U v=rem*1000000000+a[i];
            a[i]=v/d;
            rem=v%d;
        }
        return rem;
    }
    U mod(U d) const { Wide x=*this; return x.divide(d); }
    std::string str() const {
        std::string x;
        for(size_t i=a.size();i--;) x+=std::to_string(1000000000+a[i]).substr(1);
        return x.substr(std::min(x.size()-1,x.find_first_not_of('0')));
    }
    bool operator<(const Wide &b) const {
        return std::lexicographical_compare(a.rbegin(),a.rend(),b.a.rbegin(),b.a.rend());
    }
};
static void margin(const std::vector<V> &phase,bool bit) {
    Wide value,q;
    q.a[0]=1;
    for(int i=0;i<int(L);++i) {
        U m=calendar_q[i],u=q.mod(m),inv=1;
        for(U k=m-2;k;k>>=1,u=u*u%m) if(k&1) inv=inv*u%m;
        U a=(phase[i*N]+2*m-(bit?(m+1)/2:0)-value.mod(m))%m;
        value.addMul(q,a*inv%m);
        q.addMul(q,m-1);
    }
    Wide neg=q;
    I borrow=0;
    for(size_t i=0;i<q.a.size();++i) {
        I v=I(q.a[i])-I(value.a[i])-borrow;
        borrow=v<0;
        neg.a[i]=v+borrow*1000000000;
    }
    q.divide(4);
    bool negative=neg<value;
    auto error=negative ? neg : value;
    std::printf("centered_error=%s%s floor_q_over_4=%s\n",negative?"-":"",
                error.str().c_str(),q.str().c_str());
    require(error<q,"authorized phase margin");
}

struct Timer {
    using Clock=std::chrono::steady_clock;
    Clock::time_point start=Clock::now();
    void report(const char *stage) const {
        packed::finish();
        if(std::getenv("CALENDAR_TIMING"))
            std::printf("%s wall_us=%lld\n",stage,(long long)
                std::chrono::duration_cast<std::chrono::microseconds>(Clock::now()-start).count());
    }
};
// Make streamed Enc accounting disjoint from EvalCT. Synchronize at
// producer boundaries only when measuring. Nested calls (e.g. helper
// inside bottom) are included exactly once in the outer producer.
template<class... Args>
static void timed(std::function<void(Args...)> &fn,long long &total) {
    if(!std::getenv("CALENDAR_TIMING")) return;
    fn=[f=fn,&total](Args... args) {
        packed::finish();
        Timer t;
        f(args...);
        packed::finish();
        total+=std::chrono::duration_cast<std::chrono::nanoseconds>(
            Timer::Clock::now()-t.start).count();
    };
}

static void run(Engine &e,bool sampleOnly,bool five=false,U keyId=keySeed,U attempts=1) {
    Public pk;
    std::vector<I> ms;
    std::shared_ptr<const tape::Store> source;
    auto stage=[&](U id) {
        if(attempts>1) return tape::Input::columnCandidates(source,id,attempts);
        return five ? tape::Input(source,id) : tape::Input(id);
    };
    if(five) {
        require(std::getenv("CALENDAR_SPLIT"),"set CALENDAR_SPLIT=1 for bounded scratch");
        source=std::make_shared<tape::RegressionStore>(attempts);
        spectral::measured={};
        if(attempts>1)
            std::printf("Deterministic indexed SplitMix64 test only, no fair coins. "
                        "Domains [stage:2,hi:2,id:14,lo:46], legacy attempt zero. "
                        "Column candidates=%zu words per column=%zu\n",size_t(attempts),size_t(tape::columnWords));
        else std::puts("Deterministic indexed SplitMix64 test only, no fair coins. Domains [stage:2,id:16,word:46].");
        std::printf("Invocations Setup=1584 KeyGen=%zu Enc=1600,1601,1602,1603\n",size_t(keyId));
        std::printf("n=%zu q=%zu p=%zu T=%zu J=%zu mBar=%zu mB=%zu W=%d helpers=%d "
                    "key_length=774716 candidates=5 trials=128 cutoff=%lld words=%zu/%zu/%zu\n",
                    N,L,L,T,J,M,A,W,H,(long long)cutoff,size_t(tape::setupWords),
                    size_t(tape::keyWordsColumns(attempts)),size_t(tape::encWords));
    }
    std::puts("Setup");
    Timer setup;
    e.setup(stage(1584),pk,ms);
    setup.report("Setup");
    std::printf("Setup %s=1584 public-anchor=%016llx master=%016llx\n",five?"id":"seed",
        (unsigned long long)digest(pk.anchor.data(),pk.anchor.size()),
        (unsigned long long)digest(ms.data(),ms.size()));
    if(five) {
        require(spectral::measured.deferredSetup==229555568640ULL,"Setup deferred count");
        std::printf("Setup deferred checks=%zu\n",size_t(spectral::measured.deferredSetup));
    }
    if(sampleOnly) {
        Block a(A),u(2),target(1);
        for(size_t j=0;j<A;++j) {
            upload(u.p,pk.anchor.data()+2*j*P,2*P);
            project(e.r,u.p,a[j],1);
        }
        ntt(e.r,a.p,A,false);
        e.uniform(target.p,1,stream(pk.coins.seed,16));
        std::puts("Factor all 32768 slots");
        Spectral spectral(ms.data(),weights,calendar_s,calendar_r,calendar_g);
        std::vector<I> x(A*N);
        std::puts("Sample and verify one preimage");
        auto basis=e.liftBasis(ms);
        U seed=stream(stream(keySeed,36,0),34);
        spectral.perturbBatch(&seed,1,x.data());
        e.preimage(basis,spectral,a,target.p,stream(keySeed,36,0),x.data());
        std::printf("Calendar preimage verified digest=%016llx\n",
                    (unsigned long long)digest(x.data(),x.size()));
        return;
    }
    Timer keygen;
    auto key=e.keyGen(pk,ms,five && attempts==1?tape::Input::fiveCandidates(source,keyId):stage(keyId));
    keygen.report("KeyGen");
    std::vector<I>().swap(ms);
    if(five) {
        const auto &m=spectral::measured;
        require(m.branches==512 && m.extension==22911254528ULL,"KeyGen schedule");
        if(attempts>1) std::printf("Whole column retries=%zu\n",size_t(m.columnRetries));
        std::printf("KeyGen id=%llu branches=%zu extension=%zu fallback candidates=%zu "
                    "anchor coordinates=%zu\n",(unsigned long long)keyId,
                    size_t(m.branches),size_t(m.extension),size_t(m.fallbacks),W*A*N);
    } else std::printf("KeyGen seed=%llu anchors=%016llx\n",(unsigned long long)keySeed,
        (unsigned long long)key.hash);
    struct Case {int month,day,m;};
    Case cases[]={{2,29,0},{2,29,1},{2,30,0},{3,16,1}};
    long long streamed[4]{};
    Online cts;
    for(int i=0;i<4;++i) {
        auto [month,day,m]=cases[i];
        U seed=1600+i;
        Timer enc;
        cts.push_back(e.enc(pk,stage(seed),month,day,m));
        Block message(1);
        cts.back().message(message.p);
        enc.report("Enc-producer-and-message");
        auto &ct=cts.back();
        timed(ct.message,streamed[i]);
        timed(ct.bottom,streamed[i]);
        timed(ct.compact,streamed[i]);
        timed(ct.helper,streamed[i]);
        timed(ct.anchor,streamed[i]);
        if(five) require(spectral::measured.deferredEnc==(i+1)*3878944768ULL,"Enc deferred count");
        std::printf("Enc %s=%llu message-block=%016llx\n",five?"id":"seed",(unsigned long long)seed,
            (unsigned long long)digest(readback(message.p,P).data(),P));
    }
    const auto before=spectral::measured;
    Timer dec;
    auto phases=e.dec(pk,key,cts);
    bool valid=true;
    for(int i=0;i<4;++i) {
        auto [month,day,m]=cases[i];
        auto coeff=std::make_unique<R::Poly>();
        for(size_t l=0;l<L;++l) coeff->a[l][0]=phases[i][l*N];
        bool y=e.r->decode(*coeff);
        int reject=predicate(month,day);
        std::printf("phase=%016llx month=%d day=%d F=%d m=%d Dec=%d\n",
            (unsigned long long)digest(phases[i].data(),P),month,day,reject,m,int(y));
        valid &= reject==(i>=2) && (reject || y==bool(m));
    }
    dec.report("Dec-batch-including-streamed-Enc");
    if(std::getenv("CALENDAR_TIMING"))
        for(int i=0;i<4;++i)
            std::printf("Enc-stream %s=%d wall_ns=%lld\n",five?"id":"seed",1600+i,streamed[i]);
    if(five) {
        const auto &m=spectral::measured;
        require(m.branches==2560 && m.extension-before.extension==22902865920ULL,"Dec schedule");
        std::printf("Enc deferred checks=%zu Dec branches=%zu total branches=%zu replayed=%zu "
                    "replay fallback candidates=%zu\n",size_t(m.deferredEnc),size_t(m.branches-before.branches),
                    size_t(m.branches),size_t(m.extension-before.extension),size_t(m.fallbacks-before.fallbacks));
    }
    for(int i=0;i<2;++i) margin(phases[i],cases[i].m);
    require(valid,"calendar decryption");
    std::puts("Calendar authorized 2/2, unauthorized 2/2 completed (Dec bit unrestricted)");
}
int main(int argc,char **argv) try {
    std::setvbuf(stdout,nullptr,_IOLBF,0);
    Engine e(calendar_q,calendar_p,weights,calendar_s,calendar_r,calendar_g);
    if(argc==2 && !std::strcmp(argv[1],"--calendar-check")) smoke(e);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-tape-check")) probe::check(e);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-five-check")) probe::five(e);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-regression-check")) probe::regression(e);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-columns-check")) probe::columnRetries(e);
    else if(argc==3 && !std::strcmp(argv[1],"--calendar-columns-run")) {
        require(!std::strcmp(argv[2],"23") || !std::strcmp(argv[2],"64"),"column count");
        run(e,false,true,1591,std::stoul(argv[2]));
    }
    // Invocation 1591 aborts at the unchanged anchor cutoff on row 241.
    // The CLI runs exactly one invocation, with no automatic restart.
    else if((argc==2 || argc==3) && !std::strcmp(argv[1],"--calendar-five-run")) {
        std::string id=argc==3 ? argv[2] : "1592";
        require(!id.empty() && id.find_first_not_of("0123456789")==std::string::npos &&
                std::stoul(id)<65536,"invalid KeyGen invocation");
        run(e,false,true,std::stoul(id));
    }
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-run")) run(e,false);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-sample")) run(e,true);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-edge")) edge(e);
    else throw std::invalid_argument("expected --calendar-check, --calendar-tape-check, --calendar-five-check, --calendar-regression-check, --calendar-columns-check, --calendar-columns-run 23|64, --calendar-five-run, --calendar-edge, --calendar-sample or --calendar-run");
    packed::finish();
    require(!live,"calendar tile leak");
    std::printf("PE tile high water=%zu bytes\n",peak);
    return 0;
} catch(const std::exception &err) {
    std::fprintf(stderr,"Calendar failed: %s\n",err.what());
    return 1;
}
