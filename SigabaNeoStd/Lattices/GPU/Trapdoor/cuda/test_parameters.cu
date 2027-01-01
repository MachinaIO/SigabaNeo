// Host-only validation of the same parameter record passed by value to CUDA.
#include "mp12.cuh"
#include <cassert>
#include <iostream>
#include <initializer_list>
#include <set>

using namespace sigaba::mp12;

static_assert(!std::is_constructible_v<Parameters, double, unsigned, unsigned, std::vector<uint64_t>>);
static_assert(!std::is_constructible_v<Parameters, unsigned, double, unsigned, std::vector<uint64_t>>);

static void reject(uint64_t b, uint64_t w, uint64_t n = 1024,
                   const std::vector<uint64_t> &basis = {q}) {
    try {
        Parameters cfg(b,w,n,basis);
        (void)cfg;
        assert(false);
    } catch (const std::invalid_argument &) {}
}

// Exercise large moduli without allocating a full key. The host DIT test
// checks the corresponding device twiddles through the public equation.
static void check_basis(const Parameters &cfg) {
    for (const Tower &t : cfg.towers) {
        uint64_t power = t.mod.psi;
        for (unsigned n = cfg.N; n > 1; n /= 2)
            power = UInt128(power)*power%t.mod.p;
        assert(power == t.mod.p-1);
        assert(UInt128(cfg.N)*t.mod.inv%t.mod.p == 1);
        assert(t.lift_power < t.mod.p && UInt128(t.lift_power)*cfg.base >= t.mod.p);
        std::cout << "tower " << cfg.base << ' ' << cfg.N << ' ' << cfg.P << ' '
                  << cfg.digits << ' ' << t.mod.p << ' ' << t.K << ' ' << t.lift_power << ' '
                  << uint64_t(t.lift_norm>>64) << ' ' << uint64_t(t.lift_norm) << ' '
                  << cfg.G << ' ' << t.lift_bucket << ' ' << cfg.gap << ' ' << cfg.S << ' '
                  << cfg.tiles << ' ' << cfg.key_words << ' ' << cfg.perturb_words << ' '
                  << cfg.online_words << '\n';
    }
}

int main() {
    const std::vector<uint64_t> wide{1152921504606584833ULL,576460752301785089ULL,
                                     1125899904679937ULL,1099510054913ULL};
    for (unsigned n = 1; n <= 32768; n *= 2) {
        check_basis(Parameters(2,64,n,wide));
        check_basis(Parameters(1u<<30,2,n,wide));
        check_basis(Parameters(257,8,n,wide));
    }
    check_basis(Parameters(3,5,2,{17,97}));
    reject(2,31,0);
    reject(2,31,1000);
    reject(2,31,1024,{});
    reject(2,31,1024,{q,q});
    reject(2,31,1024,{q,17});
    reject(2,31,1024,{q,2049});
    reject(2,60,1024,{1ULL<<60});
    reject(2,59,1024,{q,1152921504606584833ULL});
    reject(2,31,1024,std::vector<uint64_t>(65,q));
    reject(0, 1);
    reject(1, 60);
    reject(2, 65);
    reject(2, (1ULL << 32)+31);
    reject((1ULL << 32)+2, 31);
    std::set<uint64_t> bases{q-1, q, q+1};
    for (unsigned bit = 1; bit <= 32; ++bit) {
        uint64_t power = 1ULL << bit;
        bases.insert({power-1, power, power+1});
    }
    for (uint64_t b : bases) {
        if (b < 2 || b > UINT32_MAX) continue;
        unsigned k = 1;
        for (uint64_t power = b; power < q; power *= b) ++k;
        reject(b, k-1);
        for (unsigned w = k; w <= 60; ++w) {
            Parameters c(b,w,1024,{q});
            const auto &t = c.towers[0];
            for (uint64_t value : std::initializer_list<uint64_t>{
                    c.base, c.W, t.K, c.D, c.scale, c.G, c.S, c.components, c.corrections,
                    c.proposal_words, c.digit_half, uint64_t(t.lift_norm), t.lift_power, t.lift_bucket,
                    c.gadget_words, c.stride, c.tiles, c.key_words, c.white_words,
                    c.perturb_words, c.online_words, c.key_bytes(), c.proposal_bytes(), c.work_bytes()})
                std::cout << value << ' ';
            std::cout << c.output_bytes() << '\n';
        }
    }
}
