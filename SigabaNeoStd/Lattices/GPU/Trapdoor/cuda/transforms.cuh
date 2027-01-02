#pragma once
// upstream, commit 474fd52a4a488f9ada5a2190889ebfa5bafbd3fb (MIT).
// See SigabaNeoStd/GPU/CUDA-LICENSE. Extracted from MatrixNTT.cu.
// Keep the upstream transform and product grids, including full-width
// moduli. The sampler supplies integer reciprocals for the reductions
// and the full-width Shoup path keeps the extra bit of the remainder.
#include "../../cuda/native/matrix.cuh"
#include "mp12.cuh"

namespace sigaba::mp12 {
__device__ __forceinline__ uint64_t add_mod_u64(uint64_t a, uint64_t b, uint64_t mod)
{
    // For a, b < mod, a wrapped sum still exceeds mod, and s - mod wraps back.
    const uint64_t sum = a + b;
    return sum < a || sum >= mod ? sum - mod : sum;
}

    __device__ __forceinline__ uint64_t sub_mod_u64(uint64_t a, uint64_t b, uint64_t mod)
    {
        if (a >= b)
        {
            return a - b;
        }
        return mod - (b - a);
    }

    __device__ __forceinline__ uint64_t mul_mod_shoup_u64(
        uint64_t value,
        uint64_t multiplier,
        uint64_t multiplier_shoup,
        uint64_t modulus)
    {
        if (modulus > (UINT64_MAX >> 1U))
        {
            const uint64_t quotient = __umul64hi(value, multiplier_shoup);
            const UInt128 r = UInt128(value) * multiplier - UInt128(quotient) * modulus;
            return uint64_t(r >= modulus ? r - modulus : r);
        }
        if (modulus < (uint64_t(1) << 31) && value <= UINT32_MAX)
        {
            // floor(w 2^32 / q) is the high word of floor(w 2^64 / q), and a
            // 32-bit Shoup product needs no 64-bit multiplies.
            const uint32_t q = static_cast<uint32_t>(modulus);
            const uint32_t quotient = __umulhi(static_cast<uint32_t>(value),
                                               static_cast<uint32_t>(multiplier_shoup >> 32));
            uint32_t reduced = static_cast<uint32_t>(value) * static_cast<uint32_t>(multiplier) -
                               quotient * q;
            if (reduced >= q)
                reduced -= q;
            return reduced;
        }
        const uint64_t quotient = __umul64hi(value, multiplier_shoup);
        uint64_t reduced = value * multiplier - quotient * modulus;
        if (reduced >= modulus)
            reduced -= modulus;
        return reduced;
    }

    // One fused transform launch covers up to this many CRT limbs; each limb
    // carries its own views and NTT tables through the kernel arguments.
    constexpr size_t kRawNttLimbs = 16;
    constexpr uint32_t kFusedNttCoefficients = 1024;

    // The views of one operand for every limb of a launch; blockIdx.z picks
    // the limb, so one kernel covers all limbs of up to kRawNttLimbs.
    struct RawLimbSet
    {
        RawMatrixLimb limb[kRawNttLimbs];
    };

    struct RawNttBatch
    {
        RawMatrixLimb source[kRawNttLimbs];
        RawMatrixLimb destination[kRawNttLimbs];
        const uint64_t *twiddles[kRawNttLimbs];
        const uint64_t *shoup[kRawNttLimbs];
        const uint64_t *n_inv[kRawNttLimbs];
        const uint64_t *n_inv_shoup[kRawNttLimbs];
    };
    static_assert(sizeof(RawNttBatch) < 4096, "bounded raw NTT kernel arguments");

    // The register-blocked NTT: every thread holds R coefficients of one
    // tile and runs log2(R) butterfly stages in registers, so values cross
    // threads only between passes. A tile is the whole polynomial when it
    // fits one block; a larger ring splits into 1024-coefficient tiles whose
    // stages above a tile run in raw_ntt_fused_top_kernel.
    constexpr uint32_t kMaxNttRadix = 32;
    constexpr uint32_t kDefaultNttRadix = 4;
    constexpr uint32_t kBlockedNttMaxCoefficients = 4096;
    constexpr uint32_t kBlockedNttMaxThreads = 1024;

    __host__ __device__ constexpr uint32_t raw_ntt_log2(uint32_t value)
    {
        return value <= 1 ? 0 : 1 + raw_ntt_log2(value / 2);
    }

    // `warp_local` says every warp reads only what it wrote itself; one warp
    // also owns the whole tile when the block has at most 32 threads.
    __device__ __forceinline__ void raw_ntt_blocked_sync(bool warp_local)
    {
#if defined(SIGABA_GPU_BACKEND_HIP)
        // Shared-memory passes are uniform across the block. A full block
        // barrier also orders both logical 32-lane tiles of a wave64 GPU.
        (void)warp_local;
        __syncthreads();
#else
        if (warp_local || blockDim.x <= 32)
            __syncwarp();
        else
            __syncthreads();
#endif
    }

    // Blocked-NTT arithmetic on one Word per coefficient. The 32-bit word
    // serves moduli below 2^31, where sums stay below 2^32 and the Shoup
    // constant of w is the high word floor(w 2^32 / q) of its 64-bit one.
    __device__ __forceinline__ uint32_t raw_ntt_add(uint32_t a, uint32_t b, uint32_t modulus)
    {
        const uint32_t sum = a + b;
        return sum >= modulus ? sum - modulus : sum;
    }

    __device__ __forceinline__ uint64_t raw_ntt_add(uint64_t a, uint64_t b, uint64_t modulus)
    {
        return add_mod_u64(a, b, modulus);
    }

    __device__ __forceinline__ uint32_t raw_ntt_sub(uint32_t a, uint32_t b, uint32_t modulus)
    {
        return a >= b ? a - b : a + modulus - b;
    }

    __device__ __forceinline__ uint64_t raw_ntt_sub(uint64_t a, uint64_t b, uint64_t modulus)
    {
        return sub_mod_u64(a, b, modulus);
    }

    __device__ __forceinline__ uint32_t raw_ntt_mul(
        uint32_t value, uint32_t multiplier, uint32_t multiplier_shoup, uint32_t modulus)
    {
        const uint32_t reduced =
            value * multiplier - __umulhi(value, multiplier_shoup) * modulus;
        return reduced >= modulus ? reduced - modulus : reduced;
    }

    __device__ __forceinline__ uint64_t raw_ntt_mul(
        uint64_t value, uint64_t multiplier, uint64_t multiplier_shoup, uint64_t modulus)
    {
        return mul_mod_shoup_u64(value, multiplier, multiplier_shoup, modulus);
    }

    template <typename Word>
    __device__ __forceinline__ Word raw_ntt_shoup(uint64_t shoup)
    {
        return static_cast<Word>(sizeof(Word) == 4 ? shoup >> 32 : shoup);
    }

    // One pass of RP-point groups. A forward pass runs the
    // decimation-in-frequency stages of lengths L, L/2, ..., 2L/RP for
    // span L = 2^log_span; an inverse pass runs the decimation-in-time stages
    // of lengths 2l, 4l, ..., RP l for span l = 2^log_span. A group holds the
    // positions base + k stride, which pair with each other at every stage
    // of the pass. Stage length `len` uses twiddle 2 j (n / len) for the
    // butterfly at offset j of its block; a tile starts at a multiple of
    // every stage length, so offsets within the tile give the same j. Every
    // extent is a power of two, so the index math is shifts and masks. The
    // twiddles 2 j (n / len) of every stage in the tile are the multiples of
    // 2 n / tile; `stage_twiddles[k]` and `stage_shoup[k]` hold the k-th.
    template <bool Forward, uint32_t RP, typename Word>
    __device__ __forceinline__ void raw_ntt_blocked_pass(Word *values, uint32_t tile,
                                                         uint32_t log_tile, uint32_t log_span, const Word *stage_twiddles,
                                                         const Word *stage_shoup, Word modulus)
    {
        constexpr uint32_t log_rp = raw_ntt_log2(RP);
        const uint32_t log_stride = Forward ? log_span - log_rp : log_span;
        const uint32_t stride = 1U << log_stride;
        for (uint32_t group = threadIdx.x; group < tile / RP; group += blockDim.x)
        {
            const uint32_t base = ((group >> log_stride) << (log_stride + log_rp)) |
                                  (group & (stride - 1));
            Word x[RP];
#pragma unroll
            for (uint32_t k = 0; k < RP; ++k)
                x[k] = values[base + k * stride];
#pragma unroll
            for (uint32_t level = 0; level < log_rp; ++level)
            {
                const uint32_t log_half = Forward ? log_rp - level - 1 : level;
                const uint32_t half = 1U << log_half;
                const uint32_t log_length = log_half + 1 + log_stride;
#pragma unroll
                for (uint32_t k = 0; k < RP; ++k)
                {
                    if (k & half)
                        continue;
                    const uint32_t offset = (base + k * stride) & ((1U << log_length) - 1);
                    const uint32_t twiddle = offset << (log_tile - log_length);
                    const Word lower = x[k];
                    const Word upper = x[k + half];
                    if constexpr (Forward)
                    {
                        x[k] = raw_ntt_add(lower, upper, modulus);
                        x[k + half] = raw_ntt_mul(raw_ntt_sub(lower, upper, modulus),
                                                  stage_twiddles[twiddle], stage_shoup[twiddle], modulus);
                    }
                    else
                    {
                        const Word product = raw_ntt_mul(upper, stage_twiddles[twiddle],
                                                         stage_shoup[twiddle], modulus);
                        x[k] = raw_ntt_add(lower, product, modulus);
                        x[k + half] = raw_ntt_sub(lower, product, modulus);
                    }
                }
            }
#pragma unroll
            for (uint32_t k = 0; k < RP; ++k)
                values[base + k * stride] = x[k];
        }
    }

    // The stages within one tile per block of tile / R threads, in passes
    // of log2(R) stages. A tile holding the whole transform also applies the
    // twist (forward) or the scaling and untwist (inverse). blockIdx.x picks
    // the tile, blockIdx.y the polynomial, and blockIdx.z the batch limb.
    // Shared memory holds the tile, then its tile / 2 stage twiddles and
    // their Shoup constants, staged with the tile so no stage waits on a
    // global twiddle load. Word is uint32_t when every limb modulus is
    // below 2^31 and uint64_t otherwise. `source` reads the input
    // coefficients; the default reads the batch source views, and another
    // source (a compact operand) decodes them while loading the tile.
    struct RawNttMatrixSource
    {
        // The view limb of the launch's first batch limb.
        uint64_t first_limb;

        __device__ __forceinline__ uint64_t load(const RawNttBatch &batch, uint32_t limb,
                                                 size_t poly, size_t coefficient, size_t columns) const
        {
            return raw_matrix_load(batch.source[limb], poly, coefficient, columns);
        }
    };

    template <bool Forward, uint32_t R, typename Word, typename Source>
    __global__ void raw_ntt_blocked_kernel(RawNttBatch batch, size_t columns, uint32_t n,
                                           uint32_t tile, size_t poly_offset, Source source)
    {
        extern __shared__ uint64_t shared_words[];
        Word *values = reinterpret_cast<Word *>(shared_words);
        const uint32_t limb = blockIdx.z;
        const RawMatrixLimb &destination = batch.destination[limb];
        const uint64_t *twiddles = batch.twiddles[limb];
        const uint64_t *shoup = batch.shoup[limb];
        const Word modulus = static_cast<Word>(destination.modulus);
        const size_t poly = poly_offset + blockIdx.y;
        const uint32_t first = blockIdx.x * tile;
        const uint32_t log_n = static_cast<uint32_t>(__ffs(n) - 1);
        uint32_t remaining = static_cast<uint32_t>(__ffs(tile) - 1);
        const uint32_t log_tile = remaining;
        Word *stage_twiddles = values + tile;
        Word *stage_shoup = stage_twiddles + tile / 2;
        // The block has tile / R threads, so every thread stages R / 2
        // twiddles and loads and stores R coefficients; the unrolled loops
        // keep all of a thread's global reads in flight at once.
#pragma unroll
        for (uint32_t k = 0; k < (R + 1) / 2; ++k)
        {
            const uint32_t index = threadIdx.x + k * blockDim.x;
            if (index >= tile / 2)
                break;
            const uint32_t twiddle = index << (log_n - log_tile + 1);
            stage_twiddles[index] = static_cast<Word>(twiddles[twiddle]);
            stage_shoup[index] = raw_ntt_shoup<Word>(shoup[twiddle]);
        }
#pragma unroll
        for (uint32_t k = 0; k < R; ++k)
        {
            const uint32_t index = threadIdx.x + k * blockDim.x;
            Word value =
                static_cast<Word>(source.load(batch, limb, poly, first + index, columns));
            if constexpr (Forward)
            {
                if (tile == n)
                    value = raw_ntt_mul(value, static_cast<Word>(twiddles[index]),
                                        raw_ntt_shoup<Word>(shoup[index]), modulus);
            }
            values[index] = value;
        }
        uint32_t log_span = Forward ? remaining : 0;
        // A full-radix pass whose stride is at most 32 gives warp w the
        // groups 32w..32w+31, which cover positions [32 R w, 32 R (w + 1)).
        // Consecutive such passes stay inside one warp and need no block
        // barrier, so a shorter pass runs first in the forward transform
        // (largest stride) and last in the inverse one.
        constexpr uint32_t log_r = raw_ntt_log2(R);
        bool previous_local = false;
        while (remaining != 0)
        {
            const uint32_t bits = Forward && remaining % log_r != 0 ? remaining % log_r : (remaining < log_r ? remaining : log_r);
            const uint32_t log_stride = Forward ? log_span - bits : log_span;
            const bool local = bits == log_r && log_stride <= 5;
            raw_ntt_blocked_sync(previous_local && local);
            previous_local = local;
            switch (bits)
            {
            case 1:
                raw_ntt_blocked_pass<Forward, 2, Word>(values, tile, log_tile, log_span, stage_twiddles, stage_shoup, modulus);
                break;
            case 2:
                if constexpr (R >= 4)
                    raw_ntt_blocked_pass<Forward, 4, Word>(values, tile, log_tile, log_span, stage_twiddles, stage_shoup, modulus);
                break;
            case 3:
                if constexpr (R >= 8)
                    raw_ntt_blocked_pass<Forward, 8, Word>(values, tile, log_tile, log_span, stage_twiddles, stage_shoup, modulus);
                break;
            case 4:
                if constexpr (R >= 16)
                    raw_ntt_blocked_pass<Forward, 16, Word>(values, tile, log_tile, log_span, stage_twiddles, stage_shoup, modulus);
                break;
            default:
                if constexpr (R >= 32)
                    raw_ntt_blocked_pass<Forward, 32, Word>(values, tile, log_tile, log_span, stage_twiddles, stage_shoup, modulus);
                break;
            }
            log_span = Forward ? log_span - bits : log_span + bits;
            remaining -= bits;
        }
        raw_ntt_blocked_sync(false);
#pragma unroll
        for (uint32_t k = 0; k < R; ++k)
        {
            const uint32_t index = threadIdx.x + k * blockDim.x;
            Word value = values[index];
            if constexpr (!Forward)
            {
                if (tile == n)
                {
                    value = raw_ntt_mul(value, static_cast<Word>(*batch.n_inv[limb]),
                                        raw_ntt_shoup<Word>(*batch.n_inv_shoup[limb]), modulus);
                    value = raw_ntt_mul(value, static_cast<Word>(twiddles[index]),
                                        raw_ntt_shoup<Word>(shoup[index]), modulus);
                }
            }
            raw_matrix_store(destination, poly, first + index, columns,
                             static_cast<uint64_t>(value));
        }
    }

    constexpr unsigned kMulCoefficients = 64;
    constexpr unsigned kMulSlices = 4;

    // The MP12 caller supplies the same precomputed integer reciprocal as
    // the twiddle and gadget kernels for each active limb.
    struct RawReciprocals { Reciprocal limb[kRawNttLimbs]; };

    // Each block covers `kMulCoefficients` coefficients of one output poly;
    // its `kMulSlices` thread rows split the inner dimension. Products are
    // summed in 128 bits and reduced once per batch that cannot overflow.
    // A 128-bit value modulo `modulus`, with a 64-bit division when the high
    // word is zero (small moduli keep a whole dot product in one word).
    __device__ __forceinline__ unsigned __int128 raw_wide_mod(
        unsigned __int128 value, uint64_t modulus, Reciprocal mu)
    {
        const uint64_t low = static_cast<uint64_t>(value);
        if (static_cast<uint64_t>(value >> 64) == 0)
            return low < modulus ? low : low % modulus;
        return mu.reduce(value, modulus);
    }

    // With `accumulate`, the product is added to `addends` (the destination
    // itself for an in-place accumulation) before the store.
    __global__ void raw_matrix_mul_kernel(
        RawLimbSet lefts, RawLimbSet rights,
        RawLimbSet destinations, RawLimbSet addends, size_t left_columns,
        size_t right_columns, size_t output_columns, size_t output_rows,
        size_t degree, size_t poly_offset, bool accumulate,
        bool transpose_rhs, RawReciprocals reciprocals)
    {
        __shared__ uint64_t partial[kMulSlices][kMulCoefficients];
        const RawMatrixLimb &left = lefts.limb[blockIdx.z];
        const RawMatrixLimb &right = rights.limb[blockIdx.z];
        const RawMatrixLimb &destination = destinations.limb[blockIdx.z];
        const size_t coefficient = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
        const size_t output_poly = poly_offset + blockIdx.y;
        const size_t row = output_poly / output_columns;
        const size_t column = output_poly - row * output_columns;
        const bool active = coefficient < degree && row < output_rows;
        const uint64_t modulus = destination.modulus;
        const unsigned bits = 64 - __clzll(modulus);
        const unsigned headroom = bits <= 63 ? 128 - 2 * bits : 0;
        const size_t batch = headroom >= 6 ? 63 : headroom ? (size_t(1) << headroom) - 1
                                                           : 0;
        uint64_t sum = 0;
        if (active)
        {
            unsigned __int128 wide = 0;
            size_t pending = 0;
            for (size_t inner = threadIdx.y; inner < left_columns; inner += kMulSlices)
            {
                const uint64_t lhs = raw_matrix_load(
                    left, row * left_columns + inner, coefficient, left_columns);
                const size_t rhs_poly = transpose_rhs ? column * left_columns + inner : inner * right_columns + column;
                const uint64_t rhs = raw_matrix_load(right, rhs_poly, coefficient,
                                                     transpose_rhs ? left_columns : right_columns);
                if (!batch)
                {
                    sum = add_mod_u64(sum, reciprocals.limb[blockIdx.z].reduce(UInt128(lhs) * rhs, modulus), modulus);
                    continue;
                }
                wide += static_cast<unsigned __int128>(lhs) * rhs;
                if (++pending == batch)
                {
                    wide = raw_wide_mod(wide, modulus, reciprocals.limb[blockIdx.z]);
                    pending = 0;
                }
            }
            if (batch)
                sum = static_cast<uint64_t>(raw_wide_mod(wide, modulus, reciprocals.limb[blockIdx.z]));
        }
        partial[threadIdx.y][threadIdx.x] = sum;
        __syncthreads();
        if (threadIdx.y != 0 || !active)
            return;
        for (unsigned slice = 1; slice < kMulSlices; ++slice)
            sum = add_mod_u64(sum, partial[slice][threadIdx.x], modulus);
        if (accumulate)
            sum = add_mod_u64(sum, raw_matrix_load(addends.limb[blockIdx.z], output_poly, coefficient, output_columns), modulus);
        raw_matrix_store(destination, output_poly, coefficient, output_columns, sum);
    }

} // namespace sigaba::mp12
