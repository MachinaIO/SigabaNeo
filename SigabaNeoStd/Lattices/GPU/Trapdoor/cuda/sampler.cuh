#pragma once

#include "mp12.cuh"

// Host control for TrapGen and SamplePre over the kernels of mp12.cu. It owns
// the proposal loop, so no caller handles rejection or a Proposal. Arithmetic
// and every predicate stay on the device. The host reads one status word per
// decision through a reusable pinned word and an event on its own stream.
namespace sigaba::mp12 {

// Return a device tape of `words` fresh uniform words, or nullptr when none is
// available. Every call must supply new randomness. Fill the buffer on
// `stream` or complete the fill before returning. After a failed call,
// order any refill after outstanding work on `stream`.
using Tape = uint64_t *(*)(void *context, size_t words, cudaStream_t stream);

// Host-side results in addition to Status.
constexpr uint32_t no_tape = 1u << 16;     // the source returned nullptr
constexpr uint32_t unread = UINT32_MAX;    // no device status was obtained

struct Result {
    cudaError_t error = cudaSuccess;
    uint32_t status = unread;
    unsigned proposals = 0;
    uint64_t refinements = 0;
    explicit operator bool() const { return error == cudaSuccess && status == ok; }
};

// One Sampler per stream and host thread. A prepared Key is read-only and may
// be shared by Samplers on other streams. Successful calls read their device
// status before returning. An invalidation on any failed call is stream
// ordered. Never use an output or key from a failed call.
//
// After its last use each tape is overwritten with all ones. The key
// sampler rejects this as an incomplete residue block. For the Gaussian
// readers the largest prefix rejects the far end of the first bucket.
// This catches stale tapes. It cannot validate the caller's randomness.
// `exhausted` is never retried, since doing so conditions the result on
// an earlier tape. Only `retry` takes a new tape, at most cfg.sampling.proposals
// times. `refine` continues with the same comparison coin and proposal.
class Sampler {
    const Parameters cfg;
    size_t scratch_bytes() const { return cfg.proposal_bytes()+cfg.work_bytes(); }
    cudaStream_t stream = nullptr;
    Tape tape = nullptr;
    void *context = nullptr;
    cudaEvent_t event = nullptr;
    uint32_t *status = nullptr;                // pinned
    unsigned char *scratch = nullptr;

public:
    explicit Sampler(const Parameters &params) : cfg(params) {}
    Sampler(const Sampler &) = delete;
    Sampler &operator=(const Sampler &) = delete;
    ~Sampler() { destroy(); }

    cudaError_t create(cudaStream_t s, Tape source, void *source_context) {
        if (!source || status) return cudaErrorInvalidValue;
        stream = s;
        tape = source;
        context = source_context;
        auto e = cudaEventCreateWithFlags(&event, cudaEventDisableTiming);
        if (e == cudaSuccess) e = cudaMallocHost(&status, sizeof(uint32_t));
        if (e == cudaSuccess) e = cudaMallocAsync(&scratch, scratch_bytes(), stream);
        if (e != cudaSuccess) destroy();
        return e;
    }

    // Stream-ordered release. The stream must outlive the submitted frees.
    void destroy() {
        if (scratch) {
            cudaMemsetAsync(scratch, 0, scratch_bytes(), stream);
            cudaFreeAsync(scratch, stream);
        }
        if (status) cudaFreeHost(status);
        if (event) cudaEventDestroy(event);
        scratch = nullptr;
        status = nullptr;
        event = nullptr;
    }

    // Sample a key into `key` from one tape of key_words words.
    Result trap_gen(Key *key) {
        Result r;
        if (!key || !status) return r.error = cudaErrorInvalidValue, r;
        uint64_t *coins = tape(context, cfg.key_words, stream);
        if (!coins) {
            r.status = no_tape;
        } else {
            r.error = prepare(cfg, key, coins, stream);
            keep(r.error, burn(coins, cfg.key_words));
            if (r.error == cudaSuccess) r.error = read(cfg.key_status(key), r.status);
        }
        if (r.error != cudaSuccess || r.status == no_tape) {
            // prepare clears the status before its launches. Neither a partial
            // submission nor an earlier key may be left looking valid.
            if (r.error != cudaSuccess) r.status = unread;
            keep(r.error, cudaMemsetAsync(cfg.key_status(key), 0xff, sizeof(uint32_t), stream));
        }
        return r;
    }

    // Sample x with A x = target (mod q) into `out`. `target` holds P*N residues
    // below their respective primes on the device. Takes one tape of perturb_words words per proposal
    // and one of online_words words. Sampling failures return a nonzero status
    // and zero x. The caller decides whether and when to download cfg.x(out).
    Result sample_pre(const Key *key, const uint64_t *target, Output *out) {
        Result r;
        if (!key || !target || !out || !status) return r.error = cudaErrorInvalidValue, r;
        Proposal *draw = reinterpret_cast<Proposal *>(scratch);
        Work *work = reinterpret_cast<Work *>(scratch+cfg.proposal_bytes());
        bool reported = false;
        while (r.proposals < cfg.sampling.proposals) {
            uint64_t *coins = tape(context, cfg.perturb_words, stream);
            if (!coins) {
                r.status = no_tape;
                break;
            }
            ++r.proposals;
            r.error = propose(cfg, key, draw, work, coins, stream);
            keep(r.error, burn(coins, cfg.perturb_words));
            if (r.error == cudaSuccess) r.error = read(cfg.draw_status(draw), r.status);
            for (unsigned round = 0; r.error == cudaSuccess && r.status == refine &&
                 round < cfg.sampling.refinements; ++round) {
                ++r.refinements;
                r.error = refine_once(cfg, key, draw, work, round+1, stream);
                if (r.error == cudaSuccess) r.error = read(cfg.draw_status(draw), r.status);
            }
            if (r.error != cudaSuccess || r.status != retry) break;
        }
        if (r) {
            r.status = unread;
            uint64_t *coins = tape(context, cfg.online_words, stream);
            if (!coins) {
                r.status = no_tape;
            } else {
                r.error = finish(cfg, key, draw, work, target, coins, out, stream);
                keep(r.error, burn(coins, cfg.online_words));
                if (r.error == cudaSuccess) r.error = read(cfg.out_status(out), r.status);
                reported = r.error == cudaSuccess;
            }
        }
        if (!reported) {
            // finish did not run to its own status. Leave no stale preimage.
            if (r.error != cudaSuccess) r.status = unread;
            keep(r.error, cudaMemsetAsync(cfg.x(out), 0, 8*cfg.coords(), stream));
            keep(r.error, cudaMemsetAsync(cfg.out_status(out), 0xff,
                                          8, stream));
        }
        return r;
    }

private:
    static void keep(cudaError_t &first, cudaError_t next) {
        if (first == cudaSuccess) first = next;
    }

    cudaError_t burn(uint64_t *coins, size_t words) {
        return cudaMemsetAsync(coins, 0xff, words*sizeof(uint64_t), stream);
    }

    // The explicit device-to-host boundary: four bytes and one event.
    cudaError_t read(const uint32_t *source, uint32_t &value) {
        *status = unread;
        auto e = cudaMemcpyAsync(status, source, sizeof(uint32_t), cudaMemcpyDeviceToHost, stream);
        if (e == cudaSuccess) e = cudaEventRecord(event, stream);
        if (e == cudaSuccess) e = cudaEventSynchronize(event);
        value = e == cudaSuccess ? *status : unread;
        return e;
    }
};

} // namespace sigaba::mp12
