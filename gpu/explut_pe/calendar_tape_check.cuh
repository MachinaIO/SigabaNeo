#pragma once
#include "explut_pe_stream.cuh"

namespace explut::calendar::probe {
using tape::Stage;
using tape::Input;
constexpr U full=~U(0);

// Sparse fixed vectors only. This test store is deliberately not fair.
struct Fixture final : tape::Store {
    using Word=std::function<U(Stage,U,U)>;
    const Word word;
    explicit Fixture(Word f):word(std::move(f)) {}
    size_t read(Stage s,U id,U first,U stride,U width,U count,unsigned char *out) const override {
        for(U i=0;i<count;++i) for(U j=0;j<width;++j) {
            U x=word(s,id,first+stride*i+j);
            for(int b=7;b>=0;--b) *out++=static_cast<unsigned char>(x>>(8*b));
        }
        return count*width*8;
    }
};
template<class E,class F> void expect(F run,const char *what) {
    try { run(); } catch(const E &) { return; }
    throw std::runtime_error(what);
}
inline void layout() {
    using namespace tape;
    static_assert(setupWords==29536938885120ULL && keyWords==10795081531392ULL &&
                  encWords==1489518985216ULL);
    // Walk actual column slices in consumption order, including both rows
    // of each Q companion, then require exact coverage including the ends.
    std::vector<unsigned char> pk((setupWords-left)/narrow),ct((encWords-errors)/noise),
        key(keyWords/noise);
    auto mark=[](auto &a,U start,U count) {
        for(U i=start;i<start+count;++i) require(!a.at(i)++,"calendar address collision");
    };
    auto pub=[&](U start,U count){mark(pk,(start-left)/narrow,count);};
    auto enc=[&](U start,U count){mark(ct,(start-errors)/noise,count);};
    pub(left,M);
    pub(anchors,4*A);
    pub(message,2);
    pub(init,2*J);
    pub(top,2*J);
    enc(errors,A+1+J);
    enc(encTop,2*J);
    for(int e:calendar::helpers()) {
        U rank=rankOf(e);
        require(group(e)==1+256*e && (rank==0 || calendar::helpers()[rank-1]<e),"helper order");
        for(int r=0;r<2;++r) pub(publicHelper(rank,r),J);
        enc(encHelper+rank*J*noise,J);
        for(int i=0;i<W;++i) mark(key,extension(i,rank)/noise,J);
    }
    for(int pkg=0;pkg<32;++pkg) for(U k=0;k<J;++k) for(U j=0;j<J;++j) {
        U pos=companion(pkg,j,k);
        require(pos==3600*pkg+60*j+2*(k/2)+k%2,"companion order");
        enc(encCompact+pos*noise,1);
        for(U r=0;r<2;++r) pub(compact+2*(r*companions+pos)*narrow,2);
    }
    for(int i=0;i<W;++i) {
        mark(key,dc/noise+i*T,T);
        mark(key,identity/noise+i,1);
        mark(key,column(i)/noise,A);
        mark(key,column(i)/noise+A,A);
        mark(key,column(i)/noise+2*A,T);
    }
    mark(key,output/noise,J);
    for(auto a:{&pk,&ct,&key})
        require(std::find(a->begin(),a->end(),0)==a->end(),"calendar tape gap");
    auto store=std::make_shared<Fixture>([](Stage s,U id,U at) {
        return U(s)+id+at;
    });
    U x;
    for(auto s:{Stage::Setup,Stage::Enc,Stage::KeyGen}) {
        Input in(store,9);
        in.read(s,size(s)-1,1,1,1,&x);
        require(x==size(s)+8+U(s),"final MSB word");
        expect<std::out_of_range>([&]{in.read(s,size(s),1,1,1,&x);},"tape overflow");
        expect<std::out_of_range>([&]{in.read(s,0,full,1,2,&x);},"stride overflow");
    }
}
inline void uniform(Engine &e) {
    constexpr U first=tape::anchors, limit=7582758;
    auto store=std::make_shared<Fixture>([](Stage s,U id,U pos)->U {
        require(s==Stage::Setup && id==7,"RNS stage");
        U i=(pos-first)/128;
        if(!i) return pos==first+127 ? limit : limit-1;
        if(i==1) return 0x0123456789abcdefULL;
        return full-i;
    });
    Input in(store,7);
    Block x(2);
    e.publicDraw(in,x.p,1,first,4,0,true,true);
    auto raw=readback(x.p,2*P);
    for(U i=0;i<2*P;++i) {
        U word=i==0 ? limit : i==1 ? 0x0123456789abcdefULL : full-i;
        require(raw[i]==word%e.r->q[i/N],"RNS coefficient order");
    }
    e.publicDraw(in,x.p,1,first,4,0,true);
    ntt(e.r,x.p,1,true,true);
    require(readback(x.p,2*P)==raw,"wide NTT conversion");
    auto fail=std::make_shared<Fixture>([](Stage s,U,U pos) {
        require(s==Stage::Setup,"setup stage");
        return U(pos<tape::anchors+2*A*tape::narrow+128 ? 0 : full);
    });
    Public pk;
    std::vector<I> ms;
    expect<tape::Abort>([&]{e.setup(Input(fail,0),pk,ms);},"deferred A1 abort");
    require(pk.anchor.empty() && ms.empty(),"partial Setup");
    require(!e.runIndexed(fail,0,2,29,false).has_value(),"stage abort propagation");
    struct Short final : tape::Store {
        size_t read(Stage,U,U,U,U,U,unsigned char *) const override { return 0; }
    };
    bool shortRead=false;
    try {
        e.runIndexed(std::make_shared<Short>(),0,2,29,false);
    } catch(const std::runtime_error &err) {
        shortRead=std::string(err.what())=="short calendar tape read";
    }
    require(shortRead,"short store read");
}
inline void cdt(Engine &e) {
    // First bin, within-block offset 7. The previous 127 triples
    // reject using the largest offset and acceptance word.
    auto store=std::make_shared<Fixture>([](Stage s,U id,U pos)->U {
        require(s==Stage::KeyGen,"extension stage");
        if(pos/384==1) return pos%384==1 ? id : 0;
        if(pos%384>=381 && id!=9) return pos%384==382 ? 7 : 0;
        return pos%3 ? full : 0;
    });
    Block x(1);
    Tile<I> a(3);
    auto draw=[&](U id) {
        spectral::indexed<3>(Input(store,id),Stage::KeyGen,0,3,
            IndexedDraw{&e.t->key,e.t->weights,a.p,cutoff});
    };
    draw(8);
    require(readback(a.p,3)==std::vector<I>{-7,-8,-7},"triple retry isolation");
    draw(1);
    require(readback(a.p,3)==std::vector<I>{-7,-1,-7},"fresh invocation");
    expect<tape::Abort>([&]{draw(9);},"CDT exhaustion");
    // Locate a rank in the negative block containing the inclusive cutoff.
    const auto &table=e.t->key;
    U bin=2*(U(cutoff)/table.step),lo=0,hi=full;
    while(lo<hi) {
        U mid=lo+(hi-lo)/2;
        if(table.lookup(mid)<bin) lo=mid+1;
        else hi=mid;
    }
    require(table.lookup(lo)==bin,"cutoff rank");
    auto edge=std::make_shared<Fixture>([lo,step=table.step](Stage s,U id,U pos)->U {
        require(s==Stage::KeyGen && pos>=tape::output,"terminal extension address");
        if(pos==tape::output) return lo;
        if(pos==tape::output+1) return U(cutoff)%step+id;
        return 0; // a mistaken retry would yield an accepted zero
    });
    e.noiseAt(Input(edge,0),x.p,1,tape::output,33,0,false,true);
    ntt(e.r,x.p,1,true);
    auto v=readback(x.p,P);
    for(U i=0;i<L;++i)
        require(v[i*N]==e.r->q[i]-U(cutoff)%e.r->q[i],"inclusive key cutoff");
    Public pk{Input(edge,2),{}};
    expect<tape::Abort>([&]{e.keyGen(pk,{},Input(edge,1));},"accepted key over cutoff");
}
inline void enc(Engine &e) {
    auto store=std::make_shared<Fixture>([](Stage s,U id,U pos)->U {
        if(s==Stage::Setup) {
            require(id==10,"PK replay");
            return 0x8000000000000000ULL+pos;
        }
        require(s==Stage::Enc,"Enc stage");
        if(pos<tape::errors) return pos<127 || id==1 ? 0 : pos/128+1;
        if(id==2) throw std::range_error("missing deferred Enc errors");
        return 0;
    });
    Public pk{Input(store,10),{}};
    Key key{Input(store,4),{}};
    expect<std::runtime_error>([&]{e.decrypt(pk,key,Cipher{});},"mixed Dec modes");
    expect<std::runtime_error>([&]{e.enc(pk,100,2,29,false);},"mixed Enc modes");
    expect<tape::Abort>([&]{e.enc(pk,Input(store,1),2,29,false);},"secret exhaustion");
    expect<std::range_error>([&]{e.enc(pk,Input(store,2),2,29,false);},"deferred Enc scan");
    Input in(store,3);
    Tile<I> a(N);
    spectral::indexed<1>(in,Stage::Enc,0,N,IndexedSecret{a.p});
    auto secret=readback(a.p,N);
    for(U i=0;i<N;++i) require(secret[i]==I((i+1)%3)-1,"bounded ternary");
    auto zero=std::make_shared<Block>(2);
    zero->clear();
    auto ct=e.producers(pk,in,2,29,false,zero);
    Block b(1);
    for(int repeat=0;repeat<2;++repeat) {
        ct.message(b.p);
        ntt(e.r,b.p,1,true);
        auto msg=readback(b.p,P);
        for(U i=0;i<P;++i)
            require(msg[i]==(0x8000000000000000ULL+tape::message+tape::narrow+i*128)
                             %e.r->q[i/N],"message replay");
    }
    Block h(J);
    e.helper(pk,h.p,1,241);
    ntt(e.r,h.p,J,true);
    for(U j:{U(0),J-1}) {
        U word=0x8000000000000000ULL+tape::publicHelper(30,1)+j*tape::narrow;
        require(readback(h[j],1)[0]==word%e.r->q[0],"sorted helper production");
    }
    Block wide(2*J);
    e.compact(pk,wide.p,1,31,59);
    ntt(e.r,wide.p,J,true,true);
    for(U j=0;j<J;++j) {
        U word=0x8000000000000000ULL+tape::setupWords-(2*(J-j-1)*J+2)*tape::narrow;
        require(readback(wide[2*j],1)[0]==word%e.r->q[0],"compact slice");
    }
}
inline void columns(Engine &e) {
    namespace sp=spectral;
    sp::Engine engine(e.t->weights,e.sigma,e.trap,e.gadget);
    constexpr U start=tape::column(255);
    auto store=std::make_shared<Fixture>([](Stage s,U id,U pos)->U {
        require(s==Stage::KeyGen && id==4 && pos>=start,"column stage");
        if(pos<start+A*tape::noise) return pos%384==1 ? (pos-start)/384+1 : 0;
        return 0;
    });
    Input in(store,4);
    sp::Stage<pre::C> values(4);
    sp::Stage<I> rounded(4);
    sp::indexed<3>(in,Stage::KeyGen,start,4,
        sp::IndexedWhite{engine.grid.data,engine.weights.data,values.data});
    pre::C x[4];
    values.download(x,4);
    for(U i=0;i<4;++i)
        require(x[i].re.neg && !x[i].re.mag.hi && x[i].re.mag.lo==((i+1)<<16),"white grid");
    sp::indexed<3>(in,Stage::KeyGen,start+A*tape::noise,4,
        sp::IndexedRound{engine.r,engine.weights.data,values.data,rounded.data});
    I y[4];
    rounded.download(y,4);
    for(I v:y) require(v==-1,"negative round base");
    std::array<U,L> primes;
    std::copy_n(e.r->q,L,primes.data());
    std::vector<U> v(P,4097);
    std::vector<I> z(T*N);
    engine.gadget(0,primes.data(),v.data(),z.data(),in,255);
    for(U i=0;i<P;++i) {
        U l=i/N,j=l*N+i;
        // floor(-4097/q)=-1. Both conditional bin ranks are zero.
        I lift=4097-I(primes[l]);
        I hi=-((-lift*4096+16777216)/16777217);
        require(z[j+N]==hi && z[j]==lift-4096*hi,"GPV conditional order");
    }
    // A wider diagnostic width makes both GPV slots rejectable. Only
    // retry the conditional digit. The accepted lift must remain -2.
    constexpr U base=start+2*A*tape::noise;
    auto retry=std::make_shared<Fixture>([](Stage s,U,U pos)->U {
        U offset=pos-base;
        require(s==Stage::KeyGen && (offset<3 || (offset>=384 && offset<390)),
                "GPV retried an accepted lift");
        if(offset==1) return 1;
        if(offset==385 || offset==386) return full;
        return offset==388 ? 2 : 0;
    });
    sp::Stage<U> q(1),target(1);
    sp::Stage<I> digits(2*N);
    q.upload(primes.data(),1);
    target.upload(v.data(),1);
    sp::indexed<3,2>(Input(retry,4),Stage::KeyGen,base,1,
        sp::IndexedGadget{Q::raw(65536),engine.weights.data,q.data,target.data,digits.data});
    digits.download(z.data(),2*N);
    I lift=4097-2*I(primes[0]);
    I hi=-((-lift*4096+16777216)/16777217)-2;
    require(z[N]==hi && z[0]==lift-4096*hi,"GPV digit retry isolation");
}
inline void check(Engine &e) {
    layout();
    uniform(e);
    cdt(e);
    enc(e);
    columns(e);
    std::puts("Calendar indexed tape layout, rejection, cutoff, NTT, replay and GPV passed");
}
} // namespace explut::calendar::probe
