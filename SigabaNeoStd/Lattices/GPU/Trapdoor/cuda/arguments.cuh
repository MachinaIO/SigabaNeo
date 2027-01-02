#pragma once
#include "mp12.cuh"
#include <charconv>
#include <cstring>

namespace sigaba::mp12 {
template<class T = unsigned> inline T argument(const char *text, bool nonzero = true) {
    T value;
    auto end = text + std::strlen(text);
    auto result = std::from_chars(text, end, value);
    if (result.ec != std::errc{} || result.ptr != end || (nonzero && !value))
        throw std::invalid_argument("invalid unsigned integer");
    return value;
}
inline Parameters parameters(int argc, char **argv) {
    if (argc < 6) throw std::invalid_argument("expected COUNT BASE DIGITS DEGREE PRIME...");
    std::vector<uint64_t> basis;
    Sampling o;
    for (int i = 5; i < argc; ++i) {
        auto flag = argv[i];
        if (std::strncmp(flag,"--",2)) {
            basis.push_back(argument<uint64_t>(flag));
            continue;
        }
        if (++i == argc) throw std::invalid_argument("missing sampling option value");
        unsigned value = argument(argv[i],false);
        if (!std::strcmp(flag,"--columns")) o.columns = value;
        else if (!std::strcmp(flag,"--radius")) o.radius = value;
        else if (!std::strcmp(flag,"--public-trials")) o.public_trials = value;
        else if (!std::strcmp(flag,"--secret-trials")) o.secret_trials = value;
        else if (!std::strcmp(flag,"--proposals")) o.proposals = value;
        else if (!std::strcmp(flag,"--refinements")) o.refinements = value;
        else if (!std::strcmp(flag,"--white-rounds")) o.white_rounds = value;
        else if (!std::strcmp(flag,"--white-ties")) o.white_ties = value;
        else if (!std::strcmp(flag,"--gadget-trials")) o.gadget_trials = value;
        else if (!std::strcmp(flag,"--gadget-ties")) o.gadget_ties = value;
        else throw std::invalid_argument("unknown sampling option");
    }
    return Parameters(argument(argv[2]),argument(argv[3]),argument(argv[4]),basis,o);
}
} // namespace sigaba::mp12
