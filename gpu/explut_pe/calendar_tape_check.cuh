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
struct InvalidDraw {
    PRE_HD int operator()(U,const U *) const { return 2; }
};
inline void five(Engine &e) {
    using namespace tape;
    static_assert(keyWords==10795081531392ULL && columns==8797921738752ULL &&
                  keyWordsFive==45986768486400ULL && size(Stage::KeyGen)==keyWords);
    static_assert(candidateStart(0)==0 && candidateStart(1)==keyWords &&
                  candidateStart(4)+columns==keyWordsFive && column(0)==columns &&
                  column(W-1)+columnWords==keyWords);
    const auto &table=e.t->key;
    // Choose a rank for each sign. Positive bins start at base+1.
    auto rank=[&](U positive) {
        U bin=2*((U(cutoff)-positive)/table.step)+positive,lo=0,hi=full;
        while(lo<hi) {
            U mid=lo+(hi-lo)/2;
            if(table.lookup(mid)<bin) lo=mid+1;
            else hi=mid;
        }
        require(table.lookup(lo)==bin,"signed boundary rank");
        return lo;
    };
    const U ranks[]={rank(0),rank(1)};
    auto boundary=[&](U sign,bool outside,U word) {
        if(word==0) return ranks[sign];
        if(word==1) return (U(cutoff)-sign)%table.step+U(outside);
        return U(0);
    };
    // First and last slots of the reservation, both sides of the
    // cutoff, divergent retries and untouched successful neighbors.
    constexpr U count=8,base=columns-count*db;
    unsigned reads[count][5]{};
    auto slots=std::make_shared<Fixture>([&](Stage s,U id,U pos)->U {
        require(s==Stage::KeyGen && id==73,"five-candidate invocation");
        U c=pos<keyWords ? 0 : 1+(pos-keyWords)/columns;
        U local=pos-(c ? keyWords+(c-1)*columns : 0);
        require(c<5 && local>=base && local<columns,"candidate interval");
        U i=(local-base)/db,t=local%db/3,w=local%3;
        if(!w) require(reads[i][c]++==t,"repeated or shifted trial");
        if(i<2) return boundary(i,false,w);                  // exactly +/- cutoff
        if(i==2 || i==3) return boundary(i%2,c<i-1,w);     // fail 1 or 2 candidates
        if(i==4 && !c) return w ? full : 0;                // 128 rejections
        if(i==5 && !c) return t<3 ? (w ? full : 0) : boundary(1,true,w);
        if(i==7 && c<4) return boundary(c%2,true,w);       // fifth candidate only
        if(i==7 && t<127) return w ? full : 0;             // last triple of tape
        return w==1 ? i+1 : 0;
    });
    auto input=Input::fiveCandidates(slots,73);
    Tile<I> a(count);
    IndexedDraw job{&e.t->key,e.t->weights,a.p,cutoff};
    spectral::indexed<3,1,true>(input,Stage::KeyGen,base,count,job);
    require(readback(a.p,count)==std::vector<I>{-cutoff,cutoff,-cutoff,cutoff,-5,-6,-7,-8},
            "signed retry results");
    constexpr unsigned expected[count][5]={
        {1},{1},{1,1},{1,1,1},{128,1},{4,1},{1},{1,1,1,1,128}
    };
    for(U i=0;i<count;++i) for(U c=0;c<5;++c)
        require(reads[i][c]==expected[i][c],"independent retry counts");
    U x;
    expect<std::out_of_range>([&]{input.read(Stage::KeyGen,keyWordsFive,1,1,1,&x);},"extra word");
    expect<std::out_of_range>([&]{input.read(Stage::Enc,encWords,1,1,1,&x);},"Enc length");
    expect<std::out_of_range>([&]{input.read(Stage::Setup,setupWords,1,1,1,&x);},"Setup length");
    expect<std::invalid_argument>([&]{
        spectral::indexed<3,1,true>(input,Stage::KeyGen,columns-db,2,job);
    },"extension overlaps anchor");
    expect<std::invalid_argument>([&]{
        spectral::indexed<3,1,true>(input,Stage::Enc,0,1,job);
    },"retry outside KeyGen");

    // The actual KeyGen terminal prefetch must exhaust all five candidates
    // before evaluating the public program. The baseline still stops at one.
    unsigned failures=0;
    auto fail=std::make_shared<Fixture>([&](Stage s,U id,U pos)->U {
        require(s==Stage::KeyGen && id==17,"terminal stage");
        U c=pos<keyWords ? 0 : 1+(pos-keyWords)/columns;
        U local=pos-(c ? keyWords+(c-1)*columns : 0);
        require(local>=output && local<columns && local%db<3,"terminal candidate address");
        if(local>=output+3) return 0;
        if(local==output) require(failures++==c,"terminal candidate order");
        return boundary(c%2,true,local-output);
    });
    Public pk{Input(fail,0),{}};
    expect<tape::Abort>([&]{e.keyGen(pk,{},Input(fail,17));},"default terminal abort");
    require(failures==1,"default changed");
    failures=0;
    expect<tape::Abort>([&]{e.keyGen(pk,{},Input::fiveCandidates(fail,17));},"terminal exhaustion");
    require(failures==5,"terminal retry count");
    unsigned rejected=0;
    auto capped=std::make_shared<Fixture>([&](Stage s,U id,U pos)->U {
        require(s==Stage::KeyGen && id==11,"cap invocation");
        U expectedPos=rejected<128 ? 0 : keyWords+(rejected/128-1)*columns;
        require(pos==expectedPos+3*(rejected%128)+pos%3,"candidate restart offset");
        if(pos%3==2) ++rejected;
        return pos%3 ? full : 0;
    });
    expect<tape::Abort>([&]{
        spectral::indexed<3,1,true>(Input::fiveCandidates(capped,11),Stage::KeyGen,0,1,job);
    },"all candidates exhausted at cap");
    require(rejected==640,"incomplete candidate reservations");
    auto setupFail=std::make_shared<Fixture>([](Stage s,U id,U pos) {
        require(s==Stage::Setup && id==12,"five-candidate entry point");
        return pos<anchors+2*A*narrow+128 ? U(0) : full;
    });
    require(!e.runIndexedFive(setupFail,12,2,29,false).has_value(),"Setup abort propagation");

    // Exercise the same encoded extension draws used by KeyGen and Dec.
    // Force a retry in a later tile too. The identity block is offline only.
    Block block(5);
    for(int tag=30;tag<=33;++tag) {
        U first=tag==30 ? tape::extension(255,44) : tag==31 ? dc+255*T*noise :
                tag==32 ? identity+255*noise : output;
        int polys=tag==32 ? 1 : 5;
        U last=first+polys*noise-db;
        auto source=std::make_shared<Fixture>([&](Stage s,U id,U pos)->U {
            require(s==Stage::KeyGen && id==99,"production stage");
            if(pos>=keyWords) {
                require(pos>=keyWords+last && pos<keyWords+last+3,"neighbor redrawn");
                return pos==keyWords+last+1 ? U(tag) : 0;
            }
            require(pos>=first && pos<=last+2 && pos%db<3,"production offset");
            return pos<last ? 0 : boundary(1,true,pos-last);
        });
        auto coins=Input::fiveCandidates(source,99);
        Key key{coins,{}};
        for(int replay=0;replay<(tag==32 ? 1 : 2);++replay) {
            e.noiseAt(replay?key.coins:coins,block.p,polys,first,tag,0,false,true);
            ntt(e.r,block.p,polys,true);
            auto poly=readback(block[polys-1],P);
            for(U l=0;l<L;++l)
                require(poly[l*N+N-1]==e.r->q[l]-tag && !poly[l*N+N-2],"extension replay");
        }
    }
    // Invalid arithmetic and failed external reads must escape immediately.
    unsigned calls=0;
    auto broken=std::make_shared<Fixture>([&](Stage,U,U pos)->U {
        if(pos%3==0) ++calls;
        if(pos>=keyWords) throw std::range_error("unavailable candidate");
        return boundary(0,true,pos%3);
    });
    auto bad=Input::fiveCandidates(broken,99);
    expect<std::range_error>([&]{
        spectral::indexed<3,1,true>(bad,Stage::KeyGen,0,1,job);
    },"candidate I/O");
    require(calls==2,"retried failed I/O");
    calls=0;
    bool invalid=false;
    try {
        spectral::indexed<3,1,true>(bad,Stage::KeyGen,0,1,InvalidDraw{});
    } catch(const std::runtime_error &err) {
        invalid=std::string(err.what())=="invalid extension arithmetic";
    }
    require(invalid && calls==1,"retried or suppressed arithmetic failure");
    calls=0;
    expect<tape::Abort>([&]{spectral::indexed<3>(bad,Stage::KeyGen,columns,1,job);},
                        "anchor cutoff");
    require(calls==1,"retried anchor");
    std::puts("Calendar five-candidate extension boundaries, exhaustion, isolation and replay passed");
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
// Force the first candidate to fail without changing any stored word.
// The next candidate must read the precise appended reservation.
struct NextCandidate {
    U first;
    U *out;
    PRE_HD int operator()(U,const U *words) const {
        if(words[0]==first) return -1;
        for(int j=0;j<3;++j) out[j]=words[j];
        return 0;
    }
};
// Check the exact integer expressions on each backend and the byte order
// of the public callback. The constants are emitted by RegressionCheck.lean.
struct CounterVector {
    U attempts;
    Stage stage;
    U id,address,index,value;
};
struct CheckCounter {
    const CounterVector *rows;
    PRE_HD bool operator()(U i) const {
        const auto &x=rows[i];
        const U domain=(U(x.stage)<<62)|(x.id<<46);
        return tape::RegressionStore::counter(domain,x.address,x.attempts)==x.index &&
               tape::RegressionStore::word(domain,x.address,x.attempts)==x.value;
    }
};
inline void checkCounters() {
    static constexpr CounterVector rows[]={
#include "calendar_vectors.inc"
    };
    constexpr U count=sizeof(rows)/sizeof(*rows);
    static_assert(count==16);
    for(const auto &x:rows) {
        tape::RegressionStore store(x.attempts);
        unsigned char buffer[8];
        require(store.read(x.stage,x.id,x.address,1,1,1,buffer)==sizeof(buffer),
                "short calendar counter read");
        U word=0;
        for(auto byte:buffer) word=(word<<8)|byte;
        require(word==x.value,"calendar counter callback mismatch");
    }
    spectral::Stage<CounterVector> table(count);
    table.upload(rows,count);
    spectral::launch(count,CheckCounter{table.data});
    std::printf("Checked %llu Lean counter and word vectors\n",
                static_cast<unsigned long long>(count));
}
inline void regression(Engine &e) {
    require(std::getenv("CALENDAR_SPLIT"),"test requires split scratch");
    checkCounters();
    Store<I> scratch;
    scratch.init(9,4);
    I raw[]={-cutoff,0,1,-2,cutoff,-3,4,-5,6},copy[9]{};
    scratch.append(raw,2);
    expect<std::runtime_error>([&]{scratch.rewind();},"partial scratch");
    scratch.append(raw+2,5);
    scratch.append(raw+7,2);
    for(int repeat=0;repeat<2;++repeat) {
        scratch.rewind();
        scratch.read(copy,3);
        scratch.read(copy+3,6);
        require(std::equal(raw,raw+9,copy),"split scratch mismatch");
        expect<std::length_error>([&]{scratch.read(copy,1);},"scratch underflow");
    }
    auto store=std::make_shared<tape::RegressionStore>();
    auto key=Input::fiveCandidates(store,1591);
    // Host MSB reference built from the original scalar regression mixer.
    auto reference=std::make_shared<Fixture>([](Stage s,U id,U pos) {
        return mix((U(s)<<62)+(id<<46)+pos);
    });
    auto ref=Input::fiveCandidates(reference,1591);
    const U base=tape::columns-384;
    U original[3],expected[3];
    ref.read(Stage::KeyGen,base,384,3,1,original);
    ref.read(Stage::KeyGen,tape::keyWords+base,384,3,1,expected);
    Tile<U> next(3);
    spectral::indexed<3,1,true>(key,Stage::KeyGen,base,1,NextCandidate{original[0],next.p});
    require(readback(next.p,3)==std::vector<U>(expected,expected+3),"generated candidate");
    for(U c=0;c<5;++c) {
        U got[3],pos=tape::candidateStart(c)+base+381;
        key.read(Stage::KeyGen,pos,384,3,1,got);
        ref.read(Stage::KeyGen,pos,384,3,1,expected);
        require(std::equal(expected,expected+3,got),"MSB test store");
    }
    // Compare every generated sample to a scalar host draw. Include
    // nonzero trial indices and the positive and negative halves.
    Tile<I> values(N);
    spectral::indexed<3,1,true>(key,Stage::KeyGen,tape::output,N,
        IndexedDraw{&e.t->key,e.t->weights,values.p,cutoff});
    auto samples=readback(values.p,N);
    U rejects=0;
    for(U i=0;i<N;++i) {
        bool ok=false;
        for(U c=0;c<5 && !ok;++c) for(U t=0;t<128;++t) {
            U words[3];
            ref.read(Stage::KeyGen,tape::candidateStart(c)+tape::output+i*384+3*t,384,3,1,words);
            pre::Tape triple{words,3,0};
            I z;
            if(!e.t->key.draw(triple,e.t->weights,z)) { ++rejects; continue; }
            if(z < -cutoff || z > cutoff) break;
            require(z==samples[i],"generated CDT mismatch");
            ok=true;
            break;
        }
        require(ok,"reference CDT exhaustion");
    }
    require(rejects>0,"missing CDT rejection");
    // Exercise the two-slot path against the original sparse reader.
    Tile<U> prime(1),target(N);
    Tile<I> a(2*N),b(2*N);
    U q=e.r->q[0];
    prime.clear();
    upload(prime.p,&q,1);
    std::vector<U> v(N);
    for(U i=0;i<N;++i) v[i]=q-i-1;
    upload(target.p,v.data(),N);
    U gadgetBase=tape::column(255)+2*A*tape::noise;
    auto draw=[&](const Input &in,I *z) {
        spectral::indexed<3,2>(in,Stage::KeyGen,gadgetBase,N,
            spectral::IndexedGadget{Q{e.gadget,false,false},e.t->weights,prime.p,target.p,z});
    };
    draw(key,a.p);
    draw(ref,b.p);
    require(readback(a.p,2*N)==readback(b.p,2*N),"generated GPV mismatch");
    // Check every coefficient in a strided wide public tile after an
    // actual forward/inverse packed NTT, and every matching Enc error.
    Public pk{Input(store,1584),{}};
    Block wide(2*J);
    e.compact(pk,wide.p,1,31,59);
    ntt(e.r,wide.p,J,true,true);
    Tile<I> error(J*N);
    spectral::generated<3,1,false,N>(Input(store,1603),Stage::Enc,
        tape::encCompact+tape::companion(31,0,59)*tape::noise,J*N,
        IndexedDraw{&e.t->chi,e.t->weights,error.p,31});
    auto chi=readback(error.p,J*N);
    for(U j=0;j<J;++j) {
        auto poly=readback(wide[2*j],2*P);
        U pos=(31*J+j)*J+59;
        for(U i=0;i<2*P;++i) {
            U offset=tape::compact+((tape::companions+pos)*2*P+i)*128;
            U m=e.r->q[i/N],trial=0,x;
            do {
                require(trial<128,"reference uniform exhaustion");
                x=mix((1584ULL<<46)+offset+trial++);
            } while(x < ~U(0)%m+1);
            require(poly[i]==x%m,"generated wide slice or packed NTT mismatch");
        }
        for(U i=0;i<N;++i) {
            U offset=tape::encCompact+(pos*N+i)*384;
            U x=mix((U(2)<<62)+(1603ULL<<46)+offset);
            U bin=e.t->chi.lookup(x);
            I z=bin%2 ? 1+I(bin/2) : -I(bin/2);
            require(chi[j*N+i]==z,"generated Enc slice");
        }
    }
    std::printf("Deterministic regression store verified NTT=%zu chi=%zu GPV=%zu extension=%zu "
                "rejected triples=%zu\n",2*P*J,J*N,N,N,size_t(rejects));
}
inline void columnRetries(Engine &e) {
    using namespace tape;
    using tape::columns;
    namespace sp=spectral;
    auto probe=std::make_shared<Fixture>([](Stage,U,U pos){return pos;});
    for(U invalid:{0,1,22,24,63,65})
        expect<std::invalid_argument>([&]{Input::columnCandidates(probe,0,invalid);},"invalid attempts");
    sp::Engine engine(e.t->weights,e.sigma,e.trap,e.gadget);
    for(U r:{23,64}) {
        const U end=r==23?54732596969472ULL:136616148467712ULL;
        auto src=std::make_shared<RegressionStore>(r);
        auto in=Input::columnCandidates(src,1591,r);
        auto external=Input::columnCandidates(probe,1591,r);
        require(in.limit(Stage::KeyGen)==end+4*columns && in.limit(Stage::Setup)==setupWords &&
                in.limit(Stage::Enc)==encWords,"column size");
        expect<std::out_of_range>([&]{Input::columnCandidates(src,16384,r);},"test ID overflow");
        expect<std::out_of_range>([&]{in.columnBase(W,0);},"row overflow");
        expect<std::out_of_range>([&]{in.columnBase(0,r);},"attempt overflow");
        U domain=(U(1)<<62)|(1591ULL<<46);
        // Independent inverse for the regression permutation. The original
        // extension slots and all first columns reproduce invocation 1591.
        auto verify=[&](U logical,U physical) {
            U value;
            external.read(Stage::KeyGen,logical,1,1,1,&value);
            require(value==logical,"external address was permuted");
            U counter=RegressionStore::counter(domain,logical,r);
            require(counter>>62==1 && ((counter>>46)&16383)==1591 &&
                    (((counter>>60&3)<<46)|(counter% (U(1)<<46)))==physical,"counter inverse");
            in.read(Stage::KeyGen,logical,1,1,1,&value);
            require(value==mix(counter),"host word");
        };
        verify(0,0);
        verify(columns-1,columns-1);
        U cursor=columns;
        for(U i=0;i<W;++i) for(U t=0;t<r;++t) {
            require(in.columnBase(i,t)==cursor,"row-major column address");
            U physical=t ? keyWordsFive+((t-1)*W+i)*columnWords : column(i);
            for(U offset:{U(0),A*noise,2*A*noise,columnWords-1}) verify(cursor+offset,physical+offset);
            cursor+=columnWords;
        }
        require(cursor==end,"column end");
        for(U c=1;c<5;++c) {
            require(candidateStart(c,r)==cursor,"appended extension offset");
            verify(cursor,keyWords+(c-1)*columns);
            verify(cursor+columns-1,keyWords+c*columns-1);
            cursor+=columns;
        }
        U x;
        expect<std::out_of_range>([&]{in.read(Stage::KeyGen,cursor,1,1,1,&x);},"word overflow");
        // Target the very last logical column on device and compare
        // device and host words, including both high bits of the index.
        Tile<U> next(3);
        for(U offset:{end-384,columns-384}) {
            U first[3],expected[3];
            in.read(Stage::KeyGen,offset,384,3,1,first);
            if(offset<columns) {
                in.read(Stage::KeyGen,end+offset,384,3,1,expected);
                sp::indexed<3,1,true>(in,Stage::KeyGen,offset,1,NextCandidate{first[0],next.p});
            } else {
                std::copy_n(first,3,expected);
                sp::indexed<3>(in,Stage::KeyGen,offset,1,NextCandidate{first[0]^1,next.p});
            }
            require(readback(next.p,3)==std::vector<U>(expected,expected+3),"device column layout");
        }
        // Use an actual cutoff to force a sparse-reader extension retry.
        // Only the appended interval can return the in-range zero.
        auto extensionStore=std::make_shared<Fixture>([&](Stage s,U id,U pos)->U {
            require(s==Stage::KeyGen && id==1591 && (pos<3 || (pos>=end && pos<end+3)),
                    "sparse fallback address");
            return pos==0 ? full : 0;
        });
        auto ext=Input::columnCandidates(extensionStore,1591,r);
        Tile<I> out(1);
        sp::indexed<3,1,true>(ext,Stage::KeyGen,0,1,IndexedDraw{&e.t->key,e.t->weights,out.p,cutoff});
        require(readback(out.p,1)[0]==0,"extension candidate mismatch");

        // Three lanes, one failed white draw. A later GPV exhaustion and
        // signed cutoff each force a complete redraw of just the middle lane.
        auto replay=[&] {
            U reads[3][4]{};
            auto source=std::make_shared<Fixture>([&](Stage s,U id,U pos)->U {
                U relative=pos-columns,block=relative/columnWords;
                U lane=block/r-240,t=block%r,offset=relative%columnWords;
                require(s==Stage::KeyGen && id==1591 && lane<3 && t<4,"lane isolation");
                if(!(pos%3)) ++reads[lane][t];
                bool reject=lane==1 && (t==0 || (t==1 && offset>=2*A*noise+db));
                if(reject) return pos%3 ? full : 0;
                return pos%db==1 && offset<A*noise ? 1+lane+4*t : 0;
            });
            auto coins=Input::columnCandidates(source,1591,r);
            sp::Stage<pre::C> white(3);
            sp::Stage<I> rounded(3),digits(2*N);
            sp::Stage<U> prime(1),target(1);
            U q=e.r->q[0],v=4097;
            prime.upload(&q,1);
            target.upload(&v,1);
            bool active[]={true,true,true};
            auto perturb=[&](U lane,U t) {
                U start=coins.columnBase(240+lane,t);
                sp::indexed<3>(coins,Stage::KeyGen,start,1,
                    sp::IndexedWhite{engine.grid.data,engine.weights.data,white.data+lane});
                sp::indexed<3>(coins,Stage::KeyGen,start+A*noise,1,
                    sp::IndexedRound{engine.r,engine.weights.data,white.data+lane,rounded.data+lane});
            };
            for(U lane=0;lane<3;++lane)
                sp::prepareLane(active,lane,[&]{perturb(lane,0);});
            require(active[0] && !active[1] && active[2],"batched exhaustion mask");
            for(U lane=0;lane<3;++lane) {
                U accepted=completeColumn(coins,240+lane,active[lane],[&](U t){perturb(lane,t);},
                    [&](U t) {
                        sp::indexed<3,2>(coins,Stage::KeyGen,coins.columnBase(240+lane,t)+2*A*noise,
                            1,sp::IndexedGadget{Q::raw(65536),engine.weights.data,prime.data,
                                                target.data,digits.data});
                        I z=t==2 ? -cutoff-1 : cutoff;
                        checkAnchor(&z,1);
                    });
                require(accepted==(lane==1?3:0),"wrong successful attempt");
            }
            require(reads[0][0]==4 && reads[2][0]==4 && reads[1][0]==128 &&
                    reads[1][1]==131 && reads[1][2]==4 && reads[1][3]==4,"column redraw counts");
            auto values=readback(white.data,3);
            for(U i=0;i<3;++i)
                require(values[i].re.neg && values[i].re.mag.lo==((i==1?14:1+i)<<16),
                        "neighbor or replay mismatch");
            return readback(digits.data,1)[0];
        };
        I initial=replay();
        require(replay()==initial,"column replay");
        unsigned tried=0;
        expect<tape::Abort>([&]{
            completeColumn(external,1,true,[](U){},[&](U t){
                require(t==tried++,"attempt order");
                I z=cutoff+1;
                checkAnchor(&z,1);
            });
        },"column exhaustion");
        require(tried==r,"wrong retry limit");
        tried=0;
        expect<std::domain_error>([&]{
            completeColumn(external,0,true,[](U){},[&](U){
                ++tried;
                throw std::domain_error("arithmetic failure");
            });
        },"arithmetic swallowed");
        require(tried==1,"retried arithmetic");
        tried=0;
        auto broken=std::make_shared<Fixture>([&](Stage,U,U)->U {
            ++tried;
            throw tape::Exhausted("store failure");
        });
        auto bad=Input::columnCandidates(broken,1,r);
        expect<std::runtime_error>([&]{
            completeColumn(bad,0,true,[](U){},[&](U t){
                bad.read(Stage::KeyGen,bad.columnBase(0,t),1,1,1,&x);
            });
        },"I/O swallowed");
        require(tried==1,"retried I/O");
        std::printf("Calendar r=%zu words=%zu column layout, isolation, replay and exhaustion passed\n",
                    size_t(r),size_t(cursor));
    }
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
