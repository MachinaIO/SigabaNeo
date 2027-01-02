// Exercise the same integer helpers as the device build on a host with
// unsigned __int128 support. The test driver checks the results in Lean.
#define __host__
#define __device__
#define __noinline__
#include "fixed.cuh"

#include <iomanip>
#include <iostream>

using namespace sigaba::mp12;

template<int L> static void write_hex(const Wide<L> &v) {
    for (int i = L; i--;) std::cout << std::setw(8) << v.x[i];
}

int main() {
    uint64_t high, hi, lo, ah, al, bh, bl, width;
    unsigned bucket;
    std::cout << std::hex << std::setfill('0');
    while (std::cin >> high >> hi >> lo >> ah >> al >> bh >> bl >> width >> bucket) {
        u128 a = (u128(ah)<<64)+al, b = (u128(bh)<<64)+bl;
        if (!a || !b || !width || bucket >= 16) return 2;
        Triple d{(u128(hi) << 64) | lo, high};
        Fixed r = exponent(d,a,b,width);
        write_hex(r);
        std::cout << ' ';
        write_hex(cutoff(r, bucket));
        std::cout << '\n';
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
