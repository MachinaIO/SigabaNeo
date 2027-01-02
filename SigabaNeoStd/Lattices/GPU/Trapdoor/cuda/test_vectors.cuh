#pragma once
#include "test_parameters.cuh"
#include <cstdlib>
#include <fstream>

// One argument record and the actual device buffers, in consumption order.
// No change to the sampler or the module under test is needed.
class DeviceVectors {
    const sigaba::mp12::Parameters &cfg;
    std::ofstream data;
public:
    explicit DeviceVectors(const sigaba::mp12::Parameters &cfg) : cfg(cfg) {
        if (const char *path = std::getenv("SIGABA_MP12_VECTORS")) {
            data.exceptions(std::ios::failbit | std::ios::badbit);
            data.open(path, std::ios::binary);
            std::ofstream meta;
            meta.exceptions(std::ios::failbit | std::ios::badbit);
            meta.open(std::string(path)+".parameters");
            write_parameters(meta,cfg);
            meta.close();
        }
    }
    void key(const uint64_t *a) {
        if (data.is_open())
            data.write(reinterpret_cast<const char *>(a), 8ULL*cfg.P*cfg.coords());
    }
    void reply(const uint64_t *u, const int64_t *x) {
        if (data.is_open()) {
            data.write(reinterpret_cast<const char *>(u), cfg.target_bytes());
            data.write(reinterpret_cast<const char *>(x), 8*cfg.coords());
        }
    }
};
