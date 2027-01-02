#pragma once
#include "words.cuh"

namespace lattice {

// A lane can consume only its own little-endian tape. An incomplete draw
// invalidates the sample, even when a partially read word would pass a test.
struct Tape {
    const Word *p;
    Word left, buffer = 0;
    unsigned available = 0;
    bool ok = true;

    __device__ Word take(unsigned n) {
        if (!n) return 0;
        Word value = buffer;
        if (available < n) {
            if (!left) { ok = false; return 0; }
            Word next = *p++;
            --left;
            value |= next << available;
            unsigned used = n - available;
            buffer = used == 64 ? 0 : next >> used;
            available = 64 - used;
        } else {
            buffer >>= n; // available is at most 63 between calls
            available -= n;
        }
        return value & (~Word(0) >> (64 - n));
    }

    __device__ Word below(Word limit) {
        if (limit == 1) return 0;
        if (!limit) return take(64);
        unsigned n = 64 - __clzll(limit - 1);
        Word r;
        do r = take(n); while (ok && r >= limit);
        return r;
    }

    // Compare fresh uniform bits to the binary expansion of a/b.
    __device__ bool probability(Wide a, Wide b) {
        if (a == b) return true;
        while (ok && a) {
            a *= 2;
            bool bit = a >= b;
            if (bit) a -= b;
            if (take(1) != bit) return bit;
        }
        return false;
    }

    // At step i continue with probability (a/b)/i. The probability of
    // reaching i+1 is (a/b)^i/i!. Even run length has mass exp(-a/b).
    __device__ bool exponential(Wide a, Wide b) {
        for (Word i = 1; ok; ++i)
            if (below(i) || !probability(a, b)) return i & 1;
        return false;
    }

    __device__ bool unit() { return exponential(1, 1); }

    // sigma = numerator / 2^precision, exactly as specified by the caller.
    // Accept with probability exp(-x^2/(2 sigma^2) + k - 1).
    __device__ bool accept(Word x, Word k, Word numerator, unsigned precision, Reciprocal inv) {
        Wide a = Wide(x) * x, b = 2 * Wide(numerator) * numerator;
        unsigned shift = 2 * precision;
        // Scale the magnitude before squaring when it still fits in one word.
        if (precision < 64 && x <= (~Word(0) >> precision)) {
            Word y = x << precision;
            a = Wide(y) * y;
            shift = 0;
        }
        Wide whole = inv.estimate(a), r = a - whole * b;
        if (r >= b) {
            r -= b;
            ++whole;
        }
        // Beyond this many unit trials success would require more than
        // the remaining tape. Still execute the trials until a rejection
        // or an actual read failure, so no extra probability is discarded.
        Wide cap = Wide(left) * 64 + available + k + 1;
        while (shift && whole < cap) {
            --shift;
            r *= 2;
            whole = whole * 2 + (r >= b);
            if (r >= b) r -= b;
        }
        if (whole > cap) whole = cap;
        for (Wide i = k; i < whole + 1; ++i)
            if (!ok || !unit()) return false;
        return ok && exponential(r, b);
    }
};

// Uniform CRT draws are independent across limbs. Use one complete word per
// trial, including for powers of two. A zero modulus word encodes 2^64.
KERNEL(uniform_residue_sample) {
    Matrix a(params);
    Word trials = a.arg[0];
    FOR_EACH(i, a.size()) {
        Divider q = a.mod(i);
        Word low = (Word(0) - q) % q;
        Word v = 0;
        bool found = false;
        #pragma unroll 1
        for (Word j = 0; j < trials; ++j) {
            Word x = coins[i * trials + j];
            if (x >= low) {
                v = norm(x, q);
                found = true;
                break;
            }
        }
        if (!found) atomicMax(status, 1u);
        a.put(out[0], i, v);
    }
}

__device__ inline void emit(const Matrix &a, View output, Word i, int64_t x, bool compact) {
    if (compact) {
        output.store(i, Word(x));
    } else {
        #pragma unroll 1
        for (Word l = 0; l < a.limbs; ++l)
            a.put(output, (i / a.n * a.limbs + l) * a.n + i % a.n, residue(x, a.field(l)));
    }
}

KERNEL(uniform_interval_sample) {
    Matrix a(params);
    Word trials = a.arg[0], first = a.arg[1];
    Divider span{a.arg[2], a.arg[4]};
    FOR_EACH(i, a.polys() * a.n) {
        Word low = (Word(0) - span) % span;
        Word v = 0;
        bool found = false;
        #pragma unroll 1
        for (Word j = 0; j < trials; ++j) {
            Word x = coins[i * trials + j];
            if (x >= low) {
                v = first + norm(x, span);
                found = true;
                break;
            }
        }
        if (!found) atomicMax(status, 1u);
        emit(a, out[0], i, int64_t(v), a.arg[3]);
    }
}

KERNEL(cbd_sample) {
    Matrix a(params);
    Word eta = a.arg[0], words = a.arg[1];
    FOR_EACH(i, a.polys() * a.n) {
        Tape rng{coins + i * words, words};
        Word pos = 0, neg = 0;
        #pragma unroll 1
        for (Word j = 0; j < eta; j += 64)
            pos += __popcll(rng.take(eta - j < 64 ? eta - j : 64));
        #pragma unroll 1
        for (Word j = 0; j < eta; j += 64)
            neg += __popcll(rng.take(eta - j < 64 ? eta - j : 64));
        emit(a, out[0], i, int64_t(pos - neg), a.arg[2]);
    }
}

// Propose |x| = k*t + j, where t is the least power of two >= sigma,
// P(k) = (1-exp(-1))*exp(-k), j is uniform below t, and the sign is fair.
// Reject negative zero. Since x^2/(2 sigma^2) >= k^2/2 >= k-1, the
// exponential test is valid. For a short ordinary interval, use a uniform
// box instead (k=1 in the acceptance test). No floating-point approximation,
// lookup table, rounded normal or alternative distribution on exhaustion.
KERNEL(gaussian_sample) {
    Matrix a(params);
    Word numerator = a.arg[0], precision = a.arg[1], bits = a.arg[2];
    Word bound = a.arg[3], center_mod = a.arg[4], words = a.arg[5];
    Word attempts = a.arg[6], compact = a.arg[7];
    bool box = !center_mod && bound < (Word(1) << bits);
    FOR_EACH(i, a.polys() * a.n) {
        Tape rng{coins + i * words, words};
        Word value = 0;
        bool found = false;
        for (Word trial = 0; trial < attempts && rng.ok; ++trial) {
            Word k = box ? 1 : 0;
            if (!box) {
                while (rng.ok && rng.unit()) ++k;
                if (k > (Word(1) << (63 - bits))) continue;
            }
            Word x = box ? rng.below(bound + 1) : (k << bits) + rng.take(bits);
            bool negative = rng.take(1);
            if ((!x && negative) || x > (Word(1) << 63) - !negative) continue;
            Word r = x % Divider{center_mod, a.arg[10]};
            if (r > bound && (!center_mod || center_mod - r > bound)) continue;
            if (rng.ok && rng.accept(x, k, numerator, precision, {a.arg[8],a.arg[9]}) && rng.ok) {
                value = negative ? Word(0) - x : x;
                found = true;
                break;
            }
        }
        if (!found) atomicMax(status, 1u);
        emit(a, out[0], i, int64_t(value), compact);
    }
}
} // namespace lattice
