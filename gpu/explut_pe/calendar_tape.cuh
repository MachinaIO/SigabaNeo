#pragma once
#include "fixed_point.cuh"
#include <cstddef>
#include <memory>
#include <stdexcept>
#include <utility>

namespace explut::calendar {
using pre::U;
using pre::I;
constexpr size_t N=32768, L=15, P=N*L, T=30, J=60, M=265, A=M+T;
constexpr int W=256, H=45;
constexpr I cutoff=2610114297LL;

namespace tape {
// FiniteCore addresses in 64-bit words, before any NTT. A wide
// polynomial occupies two consecutive narrow RNS polynomial slots.
constexpr U ub=128, db=3*128, noise=N*db, narrow=P*ub;
constexpr U companions=32*J*J, helpers=H*J;
constexpr U left=M*T*noise, anchors=left+M*narrow;
constexpr U message=anchors+4*A*narrow, init=message+2*narrow;
constexpr U helper=init+2*J*narrow, top=helper+2*helpers*narrow;
constexpr U compact=top+2*J*narrow, setupWords=compact+4*companions*narrow;

constexpr U errors=N*ub, encInit=errors+(A+1)*noise;
constexpr U encHelper=encInit+J*noise, encTop=encHelper+helpers*noise;
constexpr U encCompact=encTop+2*J*noise, encWords=encCompact+companions*noise;

constexpr U dc=W*helpers*noise, identity=dc+W*T*noise;
constexpr U output=identity+W*noise, columns=output+J*noise;
constexpr U columnWords=(2*A+T)*noise, keyWords=columns+W*columnWords;
// Optional ExpLUTSlot.retry with r=5, only for independent extension
// coefficients. Preserve the original KeyGen tape as a prefix, then
// append four full copies of the extension address space with fresh bits.
constexpr U extensionCandidates=5;
constexpr U keyWordsFive=keyWords+(extensionCandidates-1)*columns;
PRE_HD constexpr U candidateStart(U candidate) {
    return candidate==0 ? 0 : keyWords+(candidate-1)*columns;
}
static_assert(columns/noise+W*A==774716);
constexpr U companion(U pkg,U j,U k) { return (pkg*J+j)*J+k; }
constexpr U column(U row) { return columns+row*columnWords; }
constexpr U publicHelper(U rank,U row) { return helper+(2*rank+row)*J*narrow; }
constexpr U extension(U row,U rank) { return (row*H+rank)*J*noise; }

enum class Stage { Setup, KeyGen, Enc };
constexpr U size(Stage s) {
    return s==Stage::Setup ? setupWords : s==Stage::KeyGen ? keyWords : encWords;
}

// Supply immutable, independent fair bits for each (stage, invocation).
// Reusing a pair replays exactly that operation. Use a fresh invocation
// for each independent operation, including each ciphertext in a batch.
// Return the number of bytes written, or throw. For each i in [0,count),
// copy width words starting at first+i*stride, MSB byte first, to dst
// without gaps. A store may page or gather the requested ranges lazily.
// Keep this capability private, including in-process PK/key/CT handles.
struct Store {
    virtual ~Store()=default;
    virtual size_t read(Stage stage,U invocation,U first,U stride,U width,U count,
                        unsigned char *dst) const=0;
};
struct Abort : std::runtime_error { using std::runtime_error::runtime_error; };

// Deterministic regression ONLY. The 2/16/46-bit triple identifies a word
// uniquely for the calendar dimensions. SplitMix64 is just a test vector
// generator. This store neither supplies nor claims independent fair bits.
struct RegressionStore final : Store {
    static_assert(keyWordsFive<(U(1)<<46) && setupWords<(U(1)<<46) && encWords<(U(1)<<46));
    static U domain(Stage stage,U id) {
        if(id>=65536) throw std::out_of_range("calendar test invocation");
        return (U(stage)<<62)|(id<<46);
    }
    PRE_HD static U word(U domain,U address) {
        U x=(domain|address)+0x9e3779b97f4a7c15ULL;
        x=(x^(x>>30))*0xbf58476d1ce4e5b9ULL;
        x=(x^(x>>27))*0x94d049bb133111ebULL;
        return x^(x>>31);
    }
    size_t read(Stage s,U id,U first,U stride,U width,U count,unsigned char *dst) const override {
        const U d=domain(s,id);
        for(U i=0;i<count;++i) for(U j=0;j<width;++j) {
            U x=word(d,first+i*stride+j);
            for(int b=7;b>=0;--b) *dst++=static_cast<unsigned char>(x>>(8*b));
        }
        return count*width*8;
    }
};

class Input {
    std::shared_ptr<const Store> store;
    U invocation=0;
    bool five=false;
public:
    U seed=0; // deterministic regression only
    Input(U regression=0):seed(regression) {}
    Input(std::shared_ptr<const Store> s,U id):store(std::move(s)),invocation(id) {
        if(!store) throw std::invalid_argument("missing calendar tape");
    }
    // Pass this input to keyGen for the optional law. Key retains it for
    // Dec replay. The invocation and all original addresses stay fixed.
    static Input fiveCandidates(std::shared_ptr<const Store> s,U id) {
        Input input(std::move(s),id);
        input.five=true;
        return input;
    }
    bool indexed() const { return bool(store); }
    bool retriesExtension() const { return five; }
    bool regression() const { return dynamic_cast<const RegressionStore *>(store.get())!=nullptr; }
    U domain(Stage stage) const {
        if(!regression()) throw std::invalid_argument("expected deterministic test store");
        return RegressionStore::domain(stage,invocation);
    }
    U limit(Stage stage) const { return five && stage==Stage::KeyGen ? keyWordsFive : size(stage); }
    void read(Stage stage,U first,U stride,U width,U count,U *out) const {
        const U limit=this->limit(stage);
        if(!store || !width || !count || stride<width || first>=limit ||
           width>limit-first || count-1>(limit-first-width)/stride)
            throw std::out_of_range("calendar tape bounds");
        auto bytes=reinterpret_cast<unsigned char *>(out);
        if(store->read(stage,invocation,first,stride,width,count,bytes)!=8*width*count)
            throw std::runtime_error("short calendar tape read");
        for(U i=0;i<count*width;++i) {
            U x=0;
            for(unsigned j=0;j<8;++j) x=(x<<8)|bytes[8*i+j];
            out[i]=x;
        }
    }
};
} // namespace tape
} // namespace explut::calendar
