// Host-only validation of the same parameter record passed by value to CUDA.
#include "test_parameters.cuh"
#include <cassert>
#include <cstring>
#include <iostream>
#include <initializer_list>
#include <random>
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
        uint64_t p = t.mod.p;
        std::mt19937_64 random(p);
        auto check = [&](UInt128 x) {
            assert(t.mod.mu.reduce(x,p) == x%p);
            uint64_t a = x%p;
            assert(t.mod.shoup(a) == (UInt128(a)<<64)/p);
        };
        check(0);
        check(p-1);
        check(p);
        check(~UInt128(0));
        check(~UInt128(0)/p*p);
        for (int i = 0; i < 128; ++i) {
            UInt128 hi = random();
            check((hi<<64) | random());
        }
        uint64_t power = t.mod.psi;
        for (unsigned n = cfg.N; n > 1; n /= 2)
            power = UInt128(power)*power%t.mod.p;
        assert(power == t.mod.p-1);
        assert(UInt128(cfg.N)*t.mod.inv%t.mod.p == 1);
        assert(t.lift_power < t.mod.p && UInt128(t.lift_power)*cfg.base >= t.mod.p);
    }
    write_parameters(std::cout, cfg);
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
    check_basis(Parameters(2,3,1,{3,5,7}));
    // A legal shape whose last warp and last gadget word both lie beyond
    // the 32-bit word range. Check offsets without allocating the tapes.
    const Parameters big(1u<<15,3,1u<<23,{q});
    check_basis(big);
    unsigned last = (big.coords()-1)/white_per_warp;
    assert(big.white_offset(last) > UINT32_MAX);
    assert(big.white_offset(last)+1608 == big.white_words);
    assert(big.gadget_offset(big.gadget_words-1) > UINT32_MAX);
    assert(big.gadget_offset(big.gadget_words-1)+big.N == big.online_words);
    // Exercise the first coordinates after both the 32-bit index and grid
    // boundaries without allocating the corresponding multi-terabyte array.
    static_assert(linear_index(1u<<24,0,0,INT32_MAX,65535,256,0) == (1ULL<<32));
    static_assert(linear_index(0,1,0,INT32_MAX,65535,256,0) == 256ULL*INT32_MAX);
    static_assert(linear_index(0,0,1,INT32_MAX,65535,256,0) == 256ULL*INT32_MAX*65535);
    const uint64_t gold = 18446744069414584321ULL;
    check_basis(Parameters(2,64,131072,{gold,1152921504606584833ULL}));
    check_basis(Parameters(UINT32_MAX,3,256,{gold},{11,8,17,9,19,23,37,1,1024,48}));
    check_basis(Parameters(257,8,128,{gold},{4096,65535,20,5}));
    check_basis(Parameters(2,64,131072,{gold},{1u<<17,3,2,1}));
    check_basis(Parameters(3,4,2,{17},{9,0,1,1,1,1,1,0,1,0}));
    auto invalid = [](Sampling o) {
        try { Parameters cfg(2,31,1024,{q},o); assert(false); }
        catch (const std::invalid_argument &) {}
    };
    invalid({0});
    invalid({UINT32_MAX});
    invalid({1,1u<<16});
    invalid({1,2,0});
    invalid({1,2,1,0});
    invalid({1,2,1,1,0});
    invalid({1,2,1,1,1,0});
    try {
        Parameters cfg(2,64,131072,{gold},{UINT32_MAX-64,3,UINT32_MAX,UINT32_MAX});
        assert(false);
    } catch (const std::overflow_error &) {}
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
        for (unsigned w = k; w <= max_digits; ++w)
            write_parameters(std::cout, Parameters(b,w,1024,{q}));
    }
}
