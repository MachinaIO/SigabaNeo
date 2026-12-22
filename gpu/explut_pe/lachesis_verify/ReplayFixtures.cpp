// Test vectors for the pinned PTX. Within each plan the CPU and PTX start
// with the same input image. No CPU post-state is copied between launches.
#pragma GCC diagnostic push
#pragma GCC diagnostic ignored "-Wreturn-type"
#define main preimage_reference_main
#include "preimage_check.cu"
#undef main
#pragma GCC diagnostic pop
#include "explut_pe_core.cuh"
#include <fstream>
#include <string>

static std::string directory;

struct Fixture {
    std::string stem;
    std::ofstream spec;
    unsigned serial = 0;
    explicit Fixture(std::string name) : stem(directory + "/" + name),
        spec(stem + ".plan") { spec.exceptions(std::ios::badbit | std::ios::failbit); }
    std::string image(const void *p, size_t n) {
        auto name = stem + "-" + std::to_string(serial++) + ".bin";
        std::ofstream out(name, std::ios::binary);
        out.exceptions(std::ios::badbit | std::ios::failbit);
        out.write(static_cast<const char *>(p), n);
        return name;
    }
    template<class T> void input(const T *p, size_t count = 1, bool initialized = true) {
        size_t n = sizeof(T) * count;
        size_t end = n;
        const auto bytes = reinterpret_cast<const unsigned char *>(p);
        while (end && !bytes[end-1]) --end;
        spec << "alloc " << uintptr_t(p) << " " << n << " "
             << (initialized ? image(p,end) : "-") << "\n";
    }
    template<class T> void check(const T *p, size_t count = 1) {
        spec << "check " << uintptr_t(p) << " " << image(p,sizeof(T)*count) << "\n";
    }
    void complex(const C *p, size_t count, size_t stride = 1) {
        // Only the two magnitude words, sign and error are numeric fields.
        static_assert(sizeof(C)==48 && offsetof(C,im)==24 && offsetof(Q,bad)==17);
        std::vector<C> expected(count);
        for (size_t i=0; i<count; ++i) expected[i]=p[i*stride];
        spec << "complex " << uintptr_t(p) << " " << sizeof(C)*stride << " "
             << image(expected.data(),count*sizeof(C)) << "\n";
    }
    template<class Job> void run(std::string name, const Job &job, int n, int lanes = 1,
                                  int *flag = nullptr) {
        static_assert(std::is_trivially_copyable_v<Job>);
        spec << "run " << name << " " << n << " " << lanes << " " << uintptr_t(flag)
             << " " << image(&job,sizeof job) << "\n";
        for (int i=0;i<lanes;++i) {
            if constexpr (std::is_same_v<decltype(job(i)),bool>) {
                if (!job(i)) *flag=1;
            } else job(i);
        }
        if (flag) spec << "flag " << uintptr_t(flag) << " " << *flag << "\n";
    }
};

static void rounding() {
    Fixture f("round");
    C a[3]{};
    a[0].re = Q::raw(3,1ULL<<63,true);
    a[1].re.bad = a[2].re.bad = true;
    int flag = 0;
    I out[3]{};
    U tape[] = {randomWord(),randomWord(),randomWord()};
    f.input(a,3); f.input(out,3,false); f.input(tape,3); f.input(weights,70); f.input(&flag);
    f.run("RoundTile",RoundTile{a,tape,weights,{small_r,false,false},out},3,3,&flag);
    CHECK(flag==1);
    f.check(out);
}

template<U N,U M,int D,int B,size_t P>
static void tile(std::string id, const U (&primes)[P], Pair s, Pair r, Pair g) {
    using S = Sampler<N,M,1,P,D,B>;
    constexpr U K = S::K;
    int flag = 0;
    auto label = std::to_string(N);
    {
        Fixture f("gadget"+id);
        U v = primes[0]-1, tape[D];
        std::generate_n(tape,D,randomWord);
        std::vector<I> out(N*D);
        f.input(&v); f.input(tape,D); f.input(weights,70); f.input(&flag);
        f.input(out.data(),out.size(),false);
        f.run("GadgetTileILm"+label,GadgetTile<N,D,B>{&v,tape,weights,{g,false,false},
              primes[0],out.data()},1,1,&flag);
        CHECK(!flag);
        for (int j=0;j<D;++j) f.check(out.data()+N*j);
    }
    {
        Fixture f("transform"+id);
        std::vector<C> a(N), roots(2*N);
        makeRoots<N>(roots.data());
        for (U i=0;i<N;++i) a[i].re=Q::integer(I(i%7)-3);
        U tape[16];
        std::generate_n(tape,16,randomWord);
        I out[16]{};
        f.input(a.data(),N); f.input(roots.data(),2*N); f.input(&flag);
        f.input(tape,16); f.input(weights,70); f.input(out,16,false);
        for (bool inv : {false,true}) {
            f.run("TransformRowsILm"+label,TransformRows<N>{a.data(),roots.data(),inv},1,1,&flag);
            CHECK(!flag);
            f.complex(a.data(),N);
        }
        f.run("RoundTile",RoundTile{a.data(),tape,weights,{r,false,false},out},16,16,&flag);
        CHECK(!flag);
        f.check(out,16);
    }
    typename S::Scale scale{};
    CHECK(scale.init({s,false,false},{r,false,false},{g,false,false}));
    std::vector<C> trap(M*K), lower(M*M);
    for (U i=0;i<K;++i) trap[i*K+i].re = Q::raw(1);
    auto apply = [&](bool factor) {
        Fixture f((factor ? "factor" : "apply")+id);
        std::vector<C> a(S::W*N);
        a[N-1].re=Q::raw(1);
        f.input(trap.data(),trap.size()); f.input(lower.data(),lower.size());
        f.input(a.data(),a.size()); f.input(&flag);
        if (factor) {
            f.run("FactorTile",typename S::FactorTile{scale,trap.data(),lower.data()},1,1,&flag);
            CHECK(!flag);
            f.complex(lower.data(),M*M);
        }
        f.run("ApplyTile",typename S::ApplyTile{scale,trap.data(),lower.data(),a.data(),N-1,false},1,1,&flag);
        CHECK(!flag);
        f.complex(&a[N-1],S::W,N);
    };
    apply(true);
    // A shorter check when the large factorization is deselected.
    if constexpr (N==32768) apply(false);
}

template<int L,int M> static void dense() {
    using T = explut::pe::PE<L,M>;
    using P = typename T::P;
    using namespace explut::pe;
    auto c=buffer<typename T::Config>();
    auto pk=buffer<typename T::Public>();
    auto ct=buffer<typename T::Cipher>();
    auto key=buffer<typename T::Key>();
    auto w=buffer<typename T::Sampling>();
    auto scratch=buffer<typename T::Scratch>();
    auto phase=buffer<typename T::Phase>();
    auto online=buffer<typename T::Online>();
    auto master=buffer<typename T::Master>();
    const auto id = std::to_string(L);
    constexpr int J=T::J;
    explut::pe::U q[L], p[L];
    std::copy_n(small_q,L,q);
    std::copy_n(small_p,L,p);
    if constexpr (L==4) {
        std::copy_n(small_q+4,3,p);
        p[3]=small_p[0];
    }
    c->init(q,p,weights,small_s,small_r,small_g);
    key->program={1,{0,0},{{1,1,0,0},{0,0,0,0}}};
    P secret=c->unit;
    secret.a[0][2]=5;
    std::vector<P> left(M,c->unit);
    auto &gate=key->steps[0].branch[0];
    gate.input.row[0][0]=secret;
    gate.input.row[0][T::T]=c->unit;
    pk->message[0]=c->unit;
    pk->message[1]=c->invW;
    pk->compact[0][0]=c->p;
    pk->top[0].v[0]=c->unit;
    for (auto &row : key->anchor) row[0]=c->unit;
    CHECK(w->scale.init(c->sigma,c->trapWidth,c->gadgetWidth));
    makeRoots<16>(w->offline.roots);
    {
        Fixture f("dense"+id);
        f.input(c.get()); f.input(pk.get()); f.input(ct.get()); f.input(key.get());
        f.input(w.get()); f.input(scratch.get()); f.input(online.get());
        f.input(master.get()); f.input(&secret); f.input(left.data(),M);
        f.input(phase.get(),1,false);
        f.run("peSetup",typename T::peSetup{c.get(),pk.get(),master.get(),left.data()},T::A);
        f.check(&pk->anchor[0][0]);
        auto projected=c->ring.down(pk->anchor[0][0]);
        f.spec<<"down "<<f.image(&projected,128*L)<<"\n";
        f.run("peSwitch",typename T::peSwitch{&c->ring,gate.input.row[0],online->routed.v,9},J);
        f.check(&online->routed.v[0]);
        f.run("peDigits",typename T::peDigits{c.get(),&gate.input,scratch.get()},J*T::T);
        f.check(&scratch->digits[0][0]);
        f.run("peMul",typename T::peMul{c.get(),pk.get(),nullptr,scratch.get(),0},2*J*T::T);
        f.check(&scratch->partial[0][0][0]);
        f.run("peProduct",typename T::peProduct{c.get(),pk.get(),nullptr,scratch.get(),
              online->routed.v,gate.product.row[0],0},2*J);
        f.check(&gate.product.row[0][0]);
        f.run("peHelper",typename T::peHelper{&c->ring,gate.input.row[0],&gate.product,
              online->branch[0].v,true},J);
        f.check(&online->branch[0].v[0]);
        f.run("peLut",typename T::peLut{c.get(),&key->program,0,nullptr,online->branch,online->state.v},J);
        f.check(&online->state.v[0]);
        f.run("peKeyGen",typename T::peKeyGen{c.get(),pk.get(),key.get(),w.get()},4);
        f.check(&w->input[0].target);
        // An empty tape must reject before a draw can be published.
        f.run("peSample",typename T::peSample{c.get(),w.get(),key.get()},4);
        CHECK(!w->drawOK[0]);
        f.check(&w->drawOK[0]);
        f.run("peEnc",typename T::peEnc{c.get(),pk.get(),ct.get(),&secret,1,0,true},T::A);
        f.check(&ct->message);
        f.run("peCompanion",typename T::peCompanion{c.get(),pk.get(),ct.get(),&secret},T::slots);
        f.check(&ct->compact[0]);
        f.run("peDec",typename T::peDec{c.get(),pk.get(),key.get(),ct.get(),&online->state,phase.get()},4,4);
        f.check(phase->row,4);
        f.run("peDecode",typename T::peDecode{&c->ring,pk.get(),ct.get(),phase.get()},1);
        f.check(&phase->phase); f.check(&phase->bit);
    }
    {
        Fixture f("pefactor"+id);
        f.input(w.get());
        f.run("peFactor",typename T::peFactor{w.get()},16);
        CHECK(w->factorOK[0]);
        f.check(&w->factorOK[0]);
        f.complex(w->offline.trap,M*T::T); f.complex(w->offline.lower,M*M);
    }
}

int main(int argc,char **argv) {
    CHECK(argc==2);
    directory=argv[1];
    rounding();
    tile<16,126,3,1024>("16",small_q,small_s,small_r,small_g);
    tile<32768,265,2,4096>("32768",calendar_q,calendar_s,calendar_r,calendar_g);
    dense<4,24>();
    dense<7,126>();
}
