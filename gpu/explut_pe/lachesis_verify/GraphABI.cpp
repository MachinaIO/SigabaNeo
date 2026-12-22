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
    auto stem="generated/replay-checks/abi"+std::to_string(L)+"-"+std::to_string(steps);
    std::ofstream out(stem), fields(stem+".fields");
    fields.exceptions(std::ios::badbit|std::ios::failbit);
    auto dest=[&](const void *base,int count,size_t width=sizeof(P),size_t stride=0) {
        fields<<uintptr_t(base)<<" "<<(stride?stride:width)<<" "<<width<<" "<<count<<"\n";
    };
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
    dest(pk->anchor[0],T::A);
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
                dest(routed,n);
                launch("peDigits",D*J,cfg.get(),&g.input,scratch.get());
                dest(scratch->digits,D*J);
                launch("peMul",n*D,cfg.get(),pk.get(),on?ct.get():nullptr,scratch.get(),id(pkg));
                dest(scratch->partial,n*D);
                launch("peProduct",n,cfg.get(),pk.get(),on?ct.get():nullptr,scratch.get(),
                       routed,result,id(pkg));
                dest(result,n);
                if (e) launch("peHelper",n,&cfg->ring,
                    on?ct->helper[shift-1].v:pk->helper[shift-1].row[0],&g.product,
                    on?result:branches[e].row[0],id(on));
                if (e) dest(on?result:branches[e].row[0],n);
            }
            launch("peLut",n,cfg.get(),&key->program,id(t),on?nullptr:branches.data(),
                   on?online->branch:nullptr,on?online->state.v:s.output.row[0]);
            dest(on?online->state.v:s.output.row[0],n);
        }
        if (!on) {
            launch("peFactor",16,w.get());
            dest(w->offline.trap,16,sizeof(w->offline.trap)/16);
            dest(w->offline.lower,16,sizeof(w->offline.lower)/16);
            dest(w->factorOK,16,sizeof(w->factorOK[0]));
            launch("peKeyGen",4,cfg.get(),pk.get(),key.get(),w.get());
            dest(w->input[0].target,4,sizeof(w->input[0].target),sizeof(w->input[0]));
            launch("peSample",4,cfg.get(),w.get(),key.get());
            dest(w->draw,4,sizeof(w->draw[0]));
            dest(w->drawOK,4,sizeof(w->drawOK[0]));
            dest(key->anchor,4,sizeof(key->anchor[0]));
            launch("peEnc",T::A,cfg.get(),pk.get(),ct.get(),secret.get(),id(1),id(1));
            dest(ct->anchor,T::A);
            dest(&ct->message,1);
            dest(ct->init.v,J);
            for (auto &x : ct->helper) dest(x.v,J);
            for (auto &x : ct->bottom) dest(x.v,J);
            launch("peCompanion",T::slots,cfg.get(),pk.get(),ct.get(),secret.get());
            dest(ct->compact,T::slots);
        }
    }
    launch("peDec",4,cfg.get(),pk.get(),key.get(),ct.get(),&online->state,phase.get());
    dest(phase->row,T::W);
    launch("peDecode",1,&cfg->ring,pk.get(),ct.get(),phase.get());
    dest(&phase->phase,1);
    dest(&phase->bit,1,sizeof(phase->bit));
}

int main() {
    for (int steps : {1,2}) {
        emit<4,24>(steps);
        emit<7,126>(steps);
    }
}
