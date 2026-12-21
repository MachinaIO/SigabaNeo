// Exercise the ABI used by Dense.packet without executing the GPU jobs.
// All addresses below come from the real C++ fields on this host.
#include "explut_pe_core.cuh"
#include <fstream>
#include <vector>
#include <string>

using namespace explut::pe;

template<int L, int M>
static void emit(int steps) {
    using T=PE<L,M>;
    using P=typename T::P;
    constexpr int J=T::J, D=T::T;
    auto cfg=buffer<typename T::Config>();
    auto pk=buffer<typename T::Public>();
    auto ct=buffer<typename T::Cipher>();
    auto key=buffer<typename T::Key>();
    auto master=buffer<typename T::Master>();
    auto phase=buffer<typename T::Phase>();
    auto online=buffer<typename T::Online>();
    auto w=buffer<typename T::Sampling>();
    auto scratch=buffer<typename T::Scratch>();
    auto secret=buffer<P>();
    std::vector<P> left(M);
    std::vector<typename T::Matrix> branches(4);
    key->program.read[0]=0;
    key->program.read[1]=1;
    std::ofstream out("generated/replay-checks/abi"+std::to_string(L)+"-"+std::to_string(steps));
    out.exceptions(std::ios::badbit|std::ios::failbit);
    out<<L<<" "<<M<<" "<<steps;
    auto field=[&](auto x){ out<<" "<<uintptr_t(x); };
    field(cfg.get()); field(pk.get()); field(ct.get()); field(key.get());
    field(master.get()); field(left.data()); field(secret.get()); field(w.get());
    field(scratch.get()); field(branches.data()); field(online.get()); field(phase.get());
    field(&w->factorOK[0]); field(&w->drawOK[0]); out<<"\n";
    auto launch=[&](const char *name,int n,auto... args) {
        out<<name<<" "<<n;
        (field(args),...);
        out<<"\n";
    };
    auto id=[](int x){ return uintptr_t(x); };
    launch("peSetup",T::A,cfg.get(),pk.get(),master.get(),left.data());
    for (bool on : {false,true}) {
        const int n=on?J:2*J;
        for (int t=0;t<steps;++t) {
            auto &s=key->steps[t];
            for (int e=0;e<4;++e) {
                int shift=e==3?2:e;
                int pkg=e?shift+1:key->program.read[t];
                auto &g=s.branch[e];
                P *src=on?(e?online->branch[e-shift].v:online->state.v):
                    (e?branches[e-shift]:t?key->steps[t-1].output:pk->init).row[0];
                P *routed=on?online->routed.v:g.input.row[0];
                P *result=on?online->branch[e].v:g.product.row[0];
                launch("peSwitch",n,&cfg->ring,src,routed,id(cfg->group(shift)));
                launch("peDigits",D*J,cfg.get(),&g.input,scratch.get());
                launch("peMul",n*D,cfg.get(),pk.get(),on?ct.get():nullptr,scratch.get(),id(pkg));
                launch("peProduct",n,cfg.get(),pk.get(),on?ct.get():nullptr,scratch.get(),
                       routed,result,id(pkg));
                if (e) launch("peHelper",n,&cfg->ring,
                    on?ct->helper[shift-1].v:pk->helper[shift-1].row[0],&g.product,
                    on?result:branches[e].row[0],id(on));
            }
            launch("peLut",n,cfg.get(),&key->program,id(t),on?nullptr:branches.data(),
                   on?online->branch:nullptr,on?online->state.v:s.output.row[0]);
        }
        if (!on) {
            launch("peFactor",16,w.get());
            launch("peKeyGen",4,cfg.get(),pk.get(),key.get(),w.get());
            launch("peSample",4,cfg.get(),w.get(),key.get());
            launch("peEnc",T::A,cfg.get(),pk.get(),ct.get(),secret.get(),id(1),id(1));
            launch("peCompanion",T::slots,cfg.get(),pk.get(),ct.get(),secret.get());
        }
    }
    launch("peDec",4,cfg.get(),pk.get(),key.get(),ct.get(),&online->state,phase.get());
    launch("peDecode",1,&cfg->ring,pk.get(),ct.get(),phase.get());
}

int main() {
    for (int steps : {1,2}) {
        emit<4,24>(steps);
        emit<7,126>(steps);
    }
}
