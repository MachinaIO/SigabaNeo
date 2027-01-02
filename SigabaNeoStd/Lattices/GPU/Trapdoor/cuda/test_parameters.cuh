#pragma once
#include "mp12.cuh"
#include <cstring>
#include <ostream>

namespace sigaba::mp12 {
// Dump the actual argument bytes, including member alignment. CUDA PTX
// and the host in this test are both little endian.
template<class T> static void record(std::ostream &out, const T &value) {
    static_assert(sizeof(T)%8 == 0);
    uint64_t words[sizeof(T)/8];
    std::memcpy(words,&value,sizeof(value));
    for (uint64_t w : words) out << ' ' << w;
}

static inline void write_parameters(std::ostream &out, const Parameters &c) {
    out << c.base << ' ' << c.N << ' ' << c.digits << ' ' << c.P << ' '
              << c.scratch[0].psi << ' ' << c.scratch[1].psi;
    const auto &o = c.sampling;
    for (auto k : {o.columns,o.radius,o.public_trials,o.secret_trials,o.proposals,o.refinements,
                   o.white_rounds,o.white_ties,o.gadget_trials,o.gadget_ties})
        out << ' ' << k;
    for (const Tower &t : c.towers) out << ' ' << t.mod.p << ' ' << t.mod.psi;
    record(out, static_cast<const Shape &>(c));
    record(out, c.scratch[0]);
    record(out, c.scratch[1]);
    for (const Tower &t : c.towers) record(out, t);
    out << ' ' << c.key_bytes() << ' ' << c.proposal_bytes() << ' ' << c.work_bytes()
              << ' ' << c.output_bytes() << ' ' << c.target_bytes() << '\n';
}
} // namespace sigaba::mp12
