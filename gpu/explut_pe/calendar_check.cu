#include "explut_pe_stream.cuh"
#include <cstring>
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
static void smoke(Engine &e) {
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
    pk.anchor.assign(b.p,b.p+2*P);
    project(e.r,b.p,f.p,1);
    ntt(e.r,f.p,1,false);
    require(std::equal(f.p,f.p+P,a.p),"TrapGen lift");
    e.noise(z.p,1,1590,false,true);
    e.dot(f.p,a.p,z.p,1,1,0,true);
    e.op(y.p,f.p,1,1,37,true);
    e.op(f.p,y.p,1,1,W-37,true);
    e.dot(f.p,a.p,z.p,1,-1);
    require(std::all_of(f.p,f.p+P,[](V x){return !x;}),"slot contraction");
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
                (unsigned long long)digest(y.p,P));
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
    auto leaf=e.branch(pk,&ct,root,17);
    e.lut(leaf,state,3,0,17);
    std::printf("Calendar full switching edge and LUT digest=%016llx\n",
                (unsigned long long)digest(state.p,state.size));
}
static void run(Engine &e,bool sampleOnly) {
    Public pk;
    std::vector<I> ms;
    std::puts("Setup");
    e.setup(1584,pk,ms);
    std::printf("Setup seed=1584 public-anchor=%016llx master=%016llx\n",
        (unsigned long long)digest(pk.anchor.data(),pk.anchor.size()),
        (unsigned long long)digest(ms.data(),ms.size()));
    if(sampleOnly) {
        Block a(A),u(2),target(1);
        for(size_t j=0;j<A;++j) {
            std::copy_n(pk.anchor.data()+2*j*P,2*P,u.p);
            project(e.r,u.p,a[j],1);
        }
        ntt(e.r,a.p,A,false);
        e.uniform(target.p,1,stream(pk.seed,16));
        std::puts("Factor all 32768 slots");
        Spectral spectral(ms.data(),weights,calendar_s,calendar_r,calendar_g);
        std::vector<I> x(A*N);
        std::puts("Sample and verify one preimage");
        e.preimage(ms,spectral,a,target.p,stream(keySeed,36,0),x.data());
        std::printf("Calendar preimage verified digest=%016llx\n",
                    (unsigned long long)digest(x.data(),x.size()));
        return;
    }
    auto key=e.keyGen(pk,ms,keySeed);
    std::vector<I>().swap(ms);
    std::printf("KeyGen seed=%llu anchors=%016llx\n",(unsigned long long)keySeed,
        (unsigned long long)digest(key.anchors.data(),key.anchors.size()));
    for(int day:{29,30}) for(int m:{0,1}) {
        U seed=1600+2*(day-29)+m;
        auto ct=e.enc(pk,seed,2,day,m);
        Block message(1);
        ct.message(message.p);
        std::printf("Enc seed=%llu message-block=%016llx\n",(unsigned long long)seed,
            (unsigned long long)digest(message.p,P));
        bool y=e.dec(pk,key,ct);
        int reject=predicate(2,day);
        std::printf("month=2 day=%d F=%d m=%d Dec=%d\n",day,reject,m,int(y));
        require(reject==(day==30) && (reject || y==bool(m)),"calendar decryption");
    }
    std::puts("Calendar authorized 2/2, unauthorized predicate rejected (Dec bit unrestricted)");
}
int main(int argc,char **argv) try {
    std::setvbuf(stdout,nullptr,_IOLBF,0);
    Engine e(calendar_q,calendar_p,weights,calendar_s,calendar_r,calendar_g);
    if(argc==2 && !std::strcmp(argv[1],"--calendar-check")) smoke(e);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-run")) run(e,false);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-sample")) run(e,true);
    else if(argc==2 && !std::strcmp(argv[1],"--calendar-edge")) edge(e);
    else throw std::invalid_argument("expected --calendar-check, --calendar-edge, --calendar-sample or --calendar-run");
    require(!live,"calendar tile leak");
    std::printf("PE tile high water=%zu bytes\n",peak);
    return 0;
} catch(const std::exception &err) {
    std::fprintf(stderr,"Calendar failed: %s\n",err.what());
    return 1;
}
