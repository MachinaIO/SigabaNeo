// Host differential test for the exact inputs of the preimage sampler.
#include "preimage.cuh"
#include <iostream>
#include <stdexcept>

using namespace explut::pre;
struct Vector { Pair a,b,m,d,r; bool overflowMul,overflowDiv; };
#include "preimage_tables.h"

static void emit(Q center, Q sigma) {
    CDT table{};
    if (!table.init(center, sigma, weights) || table.inv.bad)
        throw std::runtime_error("invalid table");
    std::cout << center.neg << ' ' << center.mag.hi << ' ' << center.mag.lo
              << ' ' << sigma.mag.hi << ' ' << sigma.mag.lo << ' ' << table.inv.mag.lo
              << ' ' << table.base << ' ' << table.step;
    for (U i = 0; i < table.count; ++i)
        std::cout << ' ' << table.cumulative[i].hi << ' ' << table.cumulative[i].lo;
    std::cout << '\n';
}

// ADL supplies deterministic draws while sampleG itself computes all parameters.
struct Trace { I next; };
bool gaussian(Trace &trace, const U *, Q center, Q sigma, I &z) {
    emit(center, sigma);
    z = trace.next;
    trace.next = -trace.next;
    return true;
}

template<int D, int B, size_t L>
void profile(const U (&primes)[L], Pair rounding, Pair gadget) {
    emit({}, Q::raw(U(1)<<48));
    for (Q center : {Q{}, Q::raw(0,1,true), Q::raw(0,~U(0)), Q::integer(-1),
                     Q::raw(1,U(1)<<63,true), Q::raw((U(1)<<60)-1,~U(0),true)})
        emit(center, {rounding,false,false});
    for (U q : primes)
        for (U v : {U(0), q/2, q-1})
            for (I lift : {-1, 1}) {
                Trace trace{lift};
                I z[D]{};
                if (!sampleG<D,B,1>(v,q,{gadget,false,false},trace,weights,z))
                    throw std::runtime_error("sampleG failed");
            }
}

int main() {
    profile<3,1024>(small_q,small_r,small_g);
    profile<3,1024>(smallNoisy_q,smallNoisy_r,smallNoisy_g);
    profile<2,4096>(calendar_q,calendar_r,calendar_g);
}
