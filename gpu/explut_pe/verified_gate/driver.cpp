// One fresh device word, one thread, one synchronized load per request.
// The exact Lean-embedded PTX bytes precede any runtime input.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <stdexcept>
#include <string>
#ifdef GATE_CUDA
#include <cuda.h>
#endif

namespace {
using Byte = std::uint8_t;
using Word = std::uint64_t;
constexpr unsigned char source[] = {
#include "source.inc"
    0
};

void require(bool ok, const char* message) {
    if (!ok) throw std::runtime_error(message);
}

void read_full(Byte* p, std::size_t n) {
    require(std::fread(p, 1, n, stdin) == n, "incomplete request");
}

void write_full(const Byte* p, std::size_t n) {
    require(std::fwrite(p, 1, n, stdout) == n && std::fflush(stdout) == 0,
            "incomplete response");
}

Word little(const Byte* p, unsigned n) {
    Word x = 0;
    for (unsigned i = 0; i < n; ++i) x |= Word(p[i]) << (8 * i);
    return x;
}

struct Packet {
    std::uint32_t acc, sym, cell;
    Word low, high;

    explicit Packet(const Byte* b)
        : acc(little(b, 4)), sym(little(b + 4, 4)), cell(little(b + 8, 4)),
          low(little(b + 12, 8)), high(little(b + 20, 8)) {
        require(acc < 2 && sym < 3 && cell < 3 && low < (Word{1} << 54) &&
                high < (Word{1} << 54), "invalid gate packet");
    }
};

#ifdef GATE_CUDA
void check(CUresult status, const char* call) {
    if (status != CUDA_SUCCESS) {
        const char* name = nullptr;
        cuGetErrorName(status, &name);
        throw std::runtime_error(std::string(call) + " failed with " +
                                 (name ? name : std::to_string(int(status))));
    }
}
#define CHECK(call) check((call), #call)

struct Driver {
    CUdevice dev{};
    CUcontext context{};
    CUmodule mod{};
    CUfunction function{};
    CUdeviceptr out{};
    bool retained = false;

    Driver() = default;
    Driver(const Driver&) = delete;
    Driver& operator=(const Driver&) = delete;
    ~Driver() {
        if (out) cuMemFree(out);
        if (mod) cuModuleUnload(mod);
        if (retained) cuDevicePrimaryCtxRelease(dev);
    }

    void init() {
        CHECK(cuInit(0));
        CHECK(cuDeviceGet(&dev, 0));
        CHECK(cuDevicePrimaryCtxRetain(&context, dev));
        retained = true;
        CHECK(cuCtxSetCurrent(context));
        CHECK(cuModuleLoadData(&mod, source));
        CHECK(cuModuleGetFunction(&function, mod, "explut_gate"));
        CHECK(cuMemAlloc(&out, 8));
        static_assert(sizeof(CUdeviceptr) == 8);
        require(out % 8 == 0 && out <= UINT64_MAX - 7, "bad result address");
        char name[256]{};
        CHECK(cuDeviceGetName(name, sizeof(name), dev));
        std::fprintf(stderr, "CUDA device %s\n", name);
    }

    Word operator()(Packet p) const {
        CUdeviceptr address = out;
        void* args[] = {&address, &p.acc, &p.sym, &p.cell, &p.low, &p.high};
        CHECK(cuMemsetD8(out, 0, 8));
        CHECK(cuLaunchKernel(function, 1, 1, 1, 1, 1, 1, 0, nullptr, args, nullptr));
        CHECK(cuCtxSynchronize());
        Byte bytes[8]{};
        CHECK(cuMemcpyDtoH(bytes, out, 8));
        return little(bytes, 8);
    }

    void close() {
        CHECK(cuMemFree(out));
        out = 0;
        CHECK(cuModuleUnload(mod));
        mod = nullptr;
        CHECK(cuDevicePrimaryCtxRelease(dev));
        retained = false;
    }
};
#else
struct Driver {
    void init() {}
    Word operator()(Packet p) const {
        return ((p.acc ? p.high : p.low) >> (6 * (3 * p.sym + p.cell))) & 63;
    }
    void close() {}
};
#endif
} // namespace

int main() try {
    std::array<Byte, sizeof(source) - 1> received{};
    read_full(received.data(), received.size());
    require(std::equal(received.begin(), received.end(), source), "PTX mismatch");
    Driver driver;
    driver.init();
    const Byte ready = 1;
    write_full(&ready, 1);
    for (;;) {
        const int tag = std::getc(stdin);
        if (tag == 0) break;
        require(tag == 1, "unknown command or missing stop");
        Byte input[28];
        read_full(input, sizeof(input));
        Word result = driver(Packet(input));
        require(result < 64, "invalid reply");
        Byte output[8];
        for (int i = 0; i < 8; ++i) output[i] = Byte(result >> (8 * i));
        write_full(output, sizeof(output));
    }
    driver.close();
    return 0;
} catch (const std::exception& e) {
    std::fprintf(stderr, "verified_gate error: %s\n", e.what());
    return 1;
}
