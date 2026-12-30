#include "matrix.cuh"

__device__ __forceinline__ uint64_t mul_mod_u64(uint64_t a, uint64_t b, uint64_t mod)
{
    unsigned __int128 prod = static_cast<unsigned __int128>(a) * static_cast<unsigned __int128>(b);
    return static_cast<uint64_t>(prod % mod);
}

__device__ __forceinline__ uint64_t add_mod_u64(uint64_t a, uint64_t b, uint64_t mod)
{
    // For a, b < mod, a wrapped sum still exceeds mod, and s - mod wraps back.
    const uint64_t sum = a + b;
    return sum < a || sum >= mod ? sum - mod : sum;
}

    constexpr int kCrtMaxLimbs = 64;
    struct ModulusConversionMetadata
    {
        size_t source_count;
        size_t target_count;
        size_t discarded_count;
        size_t gadget_digits;
        // Targets are a source subset, so checking the source basis covers both.
        bool use_u32;
        size_t retained[kCrtMaxLimbs];
        size_t discarded[kCrtMaxLimbs];
        uint64_t source_moduli[kCrtMaxLimbs];
        uint64_t target_moduli[kCrtMaxLimbs];
        uint64_t division_inverses[kCrtMaxLimbs];
        uint64_t divisor_residues[kCrtMaxLimbs];
        uint64_t garner[kCrtMaxLimbs * kCrtMaxLimbs];
        // Discarded modulus `digit` modulo target modulus `target`, at
        // `target * kCrtMaxLimbs + digit`.
        uint64_t discarded_residues[kCrtMaxLimbs * kCrtMaxLimbs];
        // Shoup companions `floor(w 2^64 / q)` of the constant multipliers
        // above, and `floor((2^word_bits - 1) / q)` per modulus for reductions.
        // The 32-bit kernel uses the high word of each Shoup companion.
        uint64_t garner_shoup[kCrtMaxLimbs * kCrtMaxLimbs];
        uint64_t discarded_residues_shoup[kCrtMaxLimbs * kCrtMaxLimbs];
        uint64_t division_inverses_shoup[kCrtMaxLimbs];
        uint64_t source_reciprocals[kCrtMaxLimbs];
        uint64_t target_reciprocals[kCrtMaxLimbs];
    };
    // `value * multiplier mod modulus` for `value, multiplier < modulus < 2^63`.
    __device__ __forceinline__ uint64_t crt_mul_shoup(
        uint64_t value, uint64_t multiplier, uint64_t multiplier_shoup, uint64_t modulus)
    {
        if (modulus > (UINT64_MAX >> 1U)) return mul_mod_u64(value, multiplier, modulus);
        const uint64_t quotient = __umul64hi(value, multiplier_shoup);
        const uint64_t remainder = value * multiplier - quotient * modulus;
        return remainder >= modulus ? remainder - modulus : remainder;
    }

    // `value mod modulus` for any 64-bit `value`, `reciprocal` being
    // `floor((2^64 - 1) / modulus)`: the quotient estimate is short by at most one.
    __device__ __forceinline__ uint64_t crt_reduce(
        uint64_t value, uint64_t modulus, uint64_t reciprocal)
    {
        const uint64_t remainder = value - __umul64hi(value, reciprocal) * modulus;
        return remainder >= modulus ? remainder - modulus : remainder;
    }

    // Full-width 32-bit Shoup: retain the carry of the remainder for q >= 2^31.
    __device__ __forceinline__ uint32_t crt_mul_shoup(
        uint32_t value, uint32_t multiplier, uint64_t companion, uint32_t modulus)
    {
        const uint32_t quotient = __umulhi(value, static_cast<uint32_t>(companion >> 32));
        const uint32_t product = value * multiplier;
        const uint32_t subtracted = quotient * modulus;
        const uint32_t remainder = product - subtracted;
        const uint32_t high = __umulhi(value, multiplier) - __umulhi(quotient, modulus) -
            static_cast<uint32_t>(product < subtracted);
        return high || remainder >= modulus ? remainder - modulus : remainder;
    }

    __device__ __forceinline__ uint32_t crt_reduce(
        uint32_t value, uint32_t modulus, uint32_t reciprocal)
    {
        const uint32_t remainder = value - __umulhi(value, reciprocal) * modulus;
        return remainder >= modulus ? remainder - modulus : remainder;
    }

    __device__ __forceinline__ uint32_t crt_add(uint32_t a, uint32_t b, uint32_t modulus)
    {
        const uint32_t sum = a + b;
        return sum < a || sum >= modulus ? sum - modulus : sum;
    }

    __device__ __forceinline__ uint64_t crt_add(uint64_t a, uint64_t b, uint64_t modulus)
    {
        return add_mod_u64(a, b, modulus);
    }
    struct RawCrtSources
    {
        MxxRawMatrixLimb limbs[kCrtMaxLimbs];
    };
    static_assert(sizeof(RawCrtSources) < 4096, "raw CRT source arguments exceed CUDA limit");

    // Every target limb of one coefficient: the mixed-radix digits of the
    // discarded limbs, shared by all target limbs, are computed once, and every
    // product has a constant multiplier with a precomputed Shoup companion.
    template <typename Word>
    __global__ void raw_modulus_conversion_rows_kernel(
        RawCrtSources sources, RawCrtSources destinations,
        const ModulusConversionMetadata *metadata,
        size_t columns, size_t degree, size_t coefficient_count,
        size_t coefficient_offset, bool round_scale)
    {
        const size_t local = static_cast<size_t>(blockIdx.x) * blockDim.x + threadIdx.x;
        const size_t index = coefficient_offset + local;
        if (index >= coefficient_count) return;
        const size_t poly = index / degree;
        const size_t coefficient = index - poly * degree;
        Word input[kCrtMaxLimbs];
        for (size_t limb = 0; limb < metadata->source_count; ++limb)
            input[limb] = crt_reduce(static_cast<Word>(raw_matrix_load(sources.limbs[limb],
                poly, coefficient, columns)), static_cast<Word>(metadata->source_moduli[limb]),
                static_cast<Word>(metadata->source_reciprocals[limb]));
        const auto *scales = reinterpret_cast<const uint64_t *>(metadata + 1);
        const size_t gadget_digits = metadata->gadget_digits ? metadata->gadget_digits : 1;
        for (size_t gadget_digit = 0; gadget_digit < gadget_digits; ++gadget_digit)
        {
            Word scaled[kCrtMaxLimbs];
            for (size_t limb = 0; limb < metadata->source_count; ++limb)
            {
                const size_t scale = 2 * (gadget_digit * metadata->source_count + limb);
                scaled[limb] = metadata->gadget_digits ? crt_mul_shoup(input[limb],
                    static_cast<Word>(scales[scale]), scales[scale + 1],
                    static_cast<Word>(metadata->source_moduli[limb])) : input[limb];
            }
            Word digits[kCrtMaxLimbs];
            bool negative = false;
            const size_t discarded_count = round_scale ? metadata->discarded_count : 0;
            for (size_t digit_index = 0; digit_index < discarded_count; ++digit_index)
            {
                const size_t source_index = metadata->discarded[digit_index];
                const Word source_modulus = metadata->source_moduli[source_index];
                const Word reciprocal = metadata->source_reciprocals[source_index];
                Word digit = scaled[source_index];
                for (size_t previous = 0; previous < digit_index; ++previous)
                {
                    const Word residue = crt_reduce(digits[previous], source_modulus, reciprocal);
                    const Word difference = digit >= residue ? digit - residue :
                        source_modulus - (residue - digit);
                    const size_t garner = previous * kCrtMaxLimbs + digit_index;
                    digit = crt_mul_shoup(difference, static_cast<Word>(metadata->garner[garner]),
                        metadata->garner_shoup[garner], source_modulus);
                }
                digits[digit_index] = digit;
            }
            for (size_t digit_index = discarded_count; digit_index-- > 0;)
            {
                const Word half =
                    metadata->source_moduli[metadata->discarded[digit_index]] / 2;
                if (digits[digit_index] != half)
                {
                    negative = digits[digit_index] > half;
                    break;
                }
            }
            for (size_t target = 0; target < metadata->target_count; ++target)
            {
                const Word modulus = metadata->target_moduli[target];
                const Word reciprocal = metadata->target_reciprocals[target];
                Word value = scaled[metadata->retained[target]];
                if (round_scale)
                {
                    const size_t row = target * kCrtMaxLimbs;
                    Word residual = 0;
                    for (size_t digit_index = discarded_count; digit_index-- > 0;)
                    {
                        residual = crt_add(crt_mul_shoup(residual,
                            static_cast<Word>(metadata->discarded_residues[row + digit_index]),
                            metadata->discarded_residues_shoup[row + digit_index], modulus),
                            crt_reduce(digits[digit_index], modulus, reciprocal), modulus);
                    }
                    if (negative)
                    {
                        const Word divisor = metadata->divisor_residues[target];
                        residual = residual >= divisor ? residual - divisor :
                            modulus - (divisor - residual);
                    }
                    value = value >= residual ? value - residual : modulus - (residual - value);
                    value = crt_mul_shoup(value, static_cast<Word>(metadata->division_inverses[target]),
                        metadata->division_inverses_shoup[target], modulus);
                }
                raw_matrix_store(destinations.limbs[target], poly * gadget_digits + gadget_digit,
                    coefficient, columns * gadget_digits, value);
            }
        }
    }
