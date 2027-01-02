// Timing harness only. Philox generates repeatable benchmark inputs on the
// device. Real callers must supply their own cryptographic entropy source.
#include "mp12.cu"
#include "arguments.cuh"
#include "sampler.cuh"
#include <cuda_profiler_api.h>
#include <curand_kernel.h>

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <string>

using namespace sigaba::mp12;
using Clock = std::chrono::steady_clock;

static void check(cudaError_t e) {
    if (e != cudaSuccess) {
        std::fprintf(stderr, "%s\n", cudaGetErrorString(e));
        std::exit(1);
    }
}

static void check(Result r) {
    check(r.error);
    if (!r) {
        std::fprintf(stderr, "sampling failed, status %u\n", r.status);
        std::exit(1);
    }
}

__global__ void fill_tape(uint64_t *dst, unsigned n, uint64_t call) {
    unsigned i = blockIdx.x*blockDim.x + threadIdx.x;
    unsigned half = (n+1)/2;
    if (i >= half) return;
    curandStatePhilox4_32_10_t rng;
    curand_init(795271, i, 4*call, &rng);
    auto u = curand4(&rng);
    dst[i] = (uint64_t(u.x) << 32) | u.y;
    if (half+i < n) dst[half+i] = (uint64_t(u.z) << 32) | u.w;
}

struct Source {
    uint64_t *data;
    uint64_t calls = 0;
    static uint64_t *get(void *ctx, size_t words, cudaStream_t s) {
        auto &src = *static_cast<Source *>(ctx);
        fill_tape<<<blocks((words+1)/2), threads, 0, s>>>(src.data, words, src.calls++);
        check(cudaGetLastError());
        return src.data;
    }
};

static double elapsed(Clock::time_point start, Clock::time_point stop) {
    return std::chrono::duration<double, std::milli>(stop-start).count();
}

int main(int argc, char **argv) {
    auto cfg = parameters(argc,argv);
    unsigned count = argument(argv[1]);
    cudaStream_t s;
    check(cudaStreamCreateWithFlags(&s, cudaStreamNonBlocking));
    Source src;
    Sampler sampler(cfg);
    Key *key;
    uint64_t *u;
    Output *out;
    const size_t bytes = 8 * std::max({cfg.key_words, cfg.perturb_words, cfg.online_words});
    check(cudaMallocAsync(&src.data, bytes, s));
    check(cudaMallocAsync(&key, cfg.key_bytes(), s));
    check(cudaMallocAsync(&u, cfg.target_bytes(), s));
    check(cudaMallocAsync(&out, cfg.output_bytes(), s));
    check(cudaMemsetAsync(u, 0, cfg.target_bytes(), s));
    check(sampler.create(s, Source::get, &src));
    check(sampler.trap_gen(key));
    check(sampler.sample_pre(key, u, out));

    // Capture only the endpoint with warm buffers and a resident target.
    unsigned long long proposals = 0, refinements = 0;
    check(cudaProfilerStart());
    auto start = Clock::now();
    check(sampler.trap_gen(key));
    auto prepared = Clock::now();
    for (unsigned i = 0; i < count; ++i) {
        auto r = sampler.sample_pre(key, u, out);
        check(r);
        proposals += r.proposals;
        refinements += r.refinements;
    }
    auto stop = Clock::now();
    check(cudaProfilerStop());

    cudaMemPool_t pool;
    int device;
    uint64_t used, reserved;
    check(cudaGetDevice(&device));
    check(cudaDeviceGetDefaultMemPool(&pool, device));
    check(cudaMemPoolGetAttribute(pool, cudaMemPoolAttrUsedMemHigh, &used));
    check(cudaMemPoolGetAttribute(pool, cudaMemPoolAttrReservedMemHigh, &reserved));
    std::printf("base=%u digits=%u count=%u proposals=%llu refinements=%llu "
                "trap_gen_ms=%.4f sample_pre_mean_ms=%.4f "
                "pool_peak_bytes=%llu pool_reserved_peak_bytes=%llu tape_bytes=%zu\n",
                cfg.base, cfg.W, count, proposals, refinements, elapsed(start,prepared),
                elapsed(prepared,stop)/count, (unsigned long long)used,
                (unsigned long long)reserved, bytes);

    sampler.destroy();
    check(cudaMemsetAsync(key, 0, cfg.key_bytes(), s));
    check(cudaFreeAsync(src.data, s));
    check(cudaFreeAsync(key, s));
    check(cudaFreeAsync(u, s));
    check(cudaFreeAsync(out, s));
    check(cudaStreamDestroy(s));
}
