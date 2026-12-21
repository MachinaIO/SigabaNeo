#include "explut_pe_core.cuh"
#include <cstdio>
#include <vector>
#include <cstring>
#include <type_traits>
namespace vectors_pe {
using U = explut::pre::U;
using explut::pre::Pair;
struct Vector { Pair a,b,m,d,r; bool overflowMul,overflowDiv; };
#include "preimage_tables.h"
}
using namespace explut::pe;

// Reproducible test vectors only. Applications supply their own tapes.
static Word word(Word &seed) {
    Word x=(seed+=0x9e3779b97f4a7c15ULL);
    x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
    x=(x^(x>>27))*0x94d049bb133111ebULL;
    return x^(x>>31);
}
// FNV-1a of every output byte on this ABI, for deterministic cross-backend
// regression testing only. Never hash a real secret key for logging.
template<class T> static U digest(const T &object) {
    static_assert(std::has_unique_object_representations_v<T>);
    const auto *bytes=reinterpret_cast<const unsigned char *>(&object);
    U value=14695981039346656037ULL;
    for (size_t i=0;i<sizeof(T);++i) value=(value^bytes[i])*1099511628211ULL;
    return value;
}
template<class T> static int check(const char *name,const U *q,const U *p,Pair sigma,
                                   bool padded,bool oneStep,I errorCutoff) {
    int failures=0;
    auto c=buffer<typename T::Config>();
    c->init(q,p,vectors_pe::weights,sigma,vectors_pe::smallNoisy_r,vectors_pe::smallNoisy_g);
    auto pk=buffer<typename T::Public>();
    auto master=buffer<typename T::Master>();
    auto key=buffer<typename T::Key>();
    auto ct=buffer<typename T::Cipher>();
    auto phase=buffer<typename T::Phase>();
    std::vector<Word> tape;
    Word seed=1584;
    auto fresh=[&](Word words) {
        tape.resize(padded ? words : 5000000);
        for (Word &x : tape) x=word(seed);
        return Tape{tape.data(),tape.size(),0,padded};
    };
    Tape empty{nullptr,0,0};
    bool failed=false;
    try { T::setup(*c,empty,*pk,*master); } catch (const std::runtime_error &) { failed=true; }
    if (!failed) throw std::runtime_error("empty setup tape");
    auto t=fresh(T::setupWords);
    T::setup(*c,t,*pk,*master);
    if (padded && t.used!=t.size) throw std::runtime_error("Setup tape size");
    std::printf("%s Setup words=%zu public=%016llx master=%016llx\n",
                name,size_t(t.used),digest(*pk),digest(*master));
    // First state remembers x[0], final table rejects unequal attributes.
    Program program{2,{0,1},{{0,0,1,1},{0,1,1,0}}};
    // Compact.query reads x[0] once and rejects exactly symbol zero.
    if (oneStep) program=Program{1,{0,0},{{1,1,0,0},{0,0,0,0}}};
    t=fresh(T::keyWords);
    T::keyGen(*c,t,*pk,*master,program,*key);
    if (padded && t.used!=t.size) throw std::runtime_error("KeyGen tape size");
    std::printf("%s KeyGen words=%zu key=%016llx (four verified preimage equations)\n",
                name,size_t(t.used),digest(*key));
    for (int reject=0;reject<2;++reject) for (int m=0;m<2;++m) {
        int x0=oneStep ? 1-reject : m, x1=oneStep ? m : x0^reject;
        t=fresh(T::encWords(errorCutoff));
        T::enc(*c,t,*pk,x0,x1,m,*ct,errorCutoff);
        if (padded && t.used!=t.size) throw std::runtime_error("Enc tape size");
        bool y=T::dec(*c,*pk,*key,*ct,*phase);
        std::printf("%s Enc words=%zu x=%d%d F=%d m=%d ct=%016llx Dec=%d phase=%016llx\n",
                    name,size_t(t.used),x0,x1,reject,m,digest(*ct),int(y),digest(phase->phase));
        if (!reject && y!=bool(m)) {
            // Retain every failing vector, with the constant phase error in
            // CRT order. The noiseless fixture still has Dc rounding error.
            ++failures;
            auto delta=m ? c->ring.sub(phase->phase,c->half) : phase->phase;
            std::printf("FAIL authorized phase residual mod q_i:");
            for (int i=0;i<T::T/3;++i) std::printf(" %llu",delta.a[i][0]);
            std::puts("");
        }
    }
    return failures;
}
int main(int argc,char **argv) try {
    bool oneStep=argc==2 && std::strcmp(argv[1],"--padded-one-step")==0;
    bool legacy=argc==2 && std::strcmp(argv[1],"--legacy-four-prime")==0;
    bool padded=legacy || oneStep || (argc==2 && std::strcmp(argv[1],"--padded")==0);
    if (!padded && argc!=1) throw std::invalid_argument("expected [--padded | --padded-one-step | --legacy-four-prime]");
    std::setvbuf(stdout,nullptr,_IOLBF,0);
    static_assert(sizeof(vectors_pe::small_q)/sizeof(U)==7 && sizeof(vectors_pe::small_p)/sizeof(U)==7);
    U q[7],p[7];
    std::copy_n(vectors_pe::small_q,7,q);
    std::copy_n(vectors_pe::small_p,7,p);
    // Reproduce the historical failing padded XOR tape on request. These
    // four-prime kernels are also part of the Lachesis dispatch audit.
    if (legacy) {
        const U aux[]={1073739617,1073739361,1073739169,1073739041};
        return check<PE<4,24>>("legacy",q,aux,{976575,18334920392339118982ULL},
                               true,false,0) ? 1 : 0;
    }
    int failures=check<PE<7,126>>("small",q,p,vectors_pe::small_s,
                                  padded,oneStep,vectors_pe::small_errorCutoff);
    failures+=check<PE<7,126>>("smallNoisy",q,p,vectors_pe::smallNoisy_s,
                               padded,oneStep,vectors_pe::smallNoisy_errorCutoff);
    if (failures) {
        std::fprintf(stderr,"ExpLUT PE authorized failures: %d\n",failures);
        return 1;
    }
    std::puts("ExpLUT PE round trips passed (unauthorized output is an unrestricted bit)");
    return 0;
} catch (const std::exception &e) {
    std::fprintf(stderr,"ExpLUT PE failure: %s\n",e.what());
    return 1;
}
