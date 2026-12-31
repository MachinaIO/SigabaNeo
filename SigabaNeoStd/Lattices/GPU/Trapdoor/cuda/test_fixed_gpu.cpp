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
    uint64_t hi, lo, a, b, width;
    unsigned bucket;
    std::cout << std::hex << std::setfill('0');
    while (std::cin >> hi >> lo >> a >> b >> width >> bucket) {
        if (!a || !b || !width || bucket >= 16) return 2;
        auto d = from128((u128(hi) << 64) | lo);
        auto m = product(from128(u128(a)*b), from128(u128(width)*width));
        Fixed r = quotient(product(d, d), m);
        write_hex(r);
        std::cout << ' ';
        write_hex(cutoff(r, bucket));
        std::cout << '\n';
    }
    return std::cin.eof() && std::cout ? 0 : 1;
}
