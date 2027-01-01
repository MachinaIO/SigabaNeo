#pragma once
#include "mp12.cuh"
#include <charconv>
#include <cstring>

namespace sigaba::mp12 {
template<class T = unsigned> inline T argument(const char *text) {
    T value;
    auto end = text + std::strlen(text);
    auto result = std::from_chars(text, end, value);
    if (result.ec != std::errc{} || result.ptr != end || !value)
        throw std::invalid_argument("expected a positive unsigned integer");
    return value;
}
inline Parameters parameters(int argc, char **argv) {
    if (argc < 6) throw std::invalid_argument("expected COUNT BASE DIGITS DEGREE PRIME...");
    std::vector<uint64_t> basis;
    for (int i = 5; i < argc; ++i) basis.push_back(argument<uint64_t>(argv[i]));
    return Parameters(argument(argv[2]),argument(argv[3]),argument(argv[4]),basis);
}
} // namespace sigaba::mp12
