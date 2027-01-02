#pragma once
#include "words.cuh"

namespace lattice {

// One block owns each polynomial and limb. The output is also the work
// array, so the degree is independent of the block and shared-memory sizes.
// Forward slots are evaluations at odd powers in bit-reversed order.
KERNEL(ntt) {
    Matrix a(params);
    bool inverse = a.arg[0];
    #pragma unroll 1
    for (Word poly = blockIdx.x; poly < a.polys() * a.limbs; poly += gridDim.x) {
        Word l = poly % a.limbs, q = a.q[l], offset = poly * a.n;
        Divisor field = a.divisor(l);
        Word psi = a.arg[1 + l], inv_n = a.arg[1 + a.limbs + l];
        #pragma unroll 1
        for (Word j = threadIdx.x; j < a.n; j += blockDim.x)
            a.put(out[0], offset + j, norm(a.at(in[0], offset + j), a.field(l)));
        __syncthreads();
        #pragma unroll 1
        for (Word m = inverse ? a.n / 2 : 1; m && m < a.n; m = inverse ? m / 2 : 2 * m) {
            Word half = a.n / (2 * m);
            #pragma unroll 1
            for (Word j = threadIdx.x; j < a.n / 2; j += blockDim.x) {
                Word group = j / half;
                Word left = offset + j + group * half, right = left + half;
                Word w = power(psi, reverse(m + group, a.n), field);
                Word u = a.at(out[0], left), v = a.at(out[0], right);
                if (!inverse) v = field.mul(v, w);
                Word d = sub(u, v, q);
                a.put(out[0], left, add(u, v, q));
                a.put(out[0], right, inverse ? field.mul(d, w) : d);
            }
            __syncthreads();
        }
        if (inverse) {
            #pragma unroll 1
            for (Word j = threadIdx.x; j < a.n; j += blockDim.x) {
                Word i = offset + j;
                a.put(out[0], i, field.mul(a.at(out[0], i), inv_n));
            }
        }
    }
}

KERNEL(project) {
    Matrix a(params);
    Divider limbs{a.arg[0], a.arg[2]};
    Word width = a.arg[1];
    FOR_EACH(i, a.polys() * limbs * a.n) {
        Word poly = i / a.n / limbs, j = a.arg[3 + i / a.n % limbs];
        Word x = a.at(in[0], (poly * a.limbs + j) * a.n + i % a.n);
        out[0].store(i, norm(x, a.field(j)), width);
    }
}

// Group parameters contain (source index, normalization, inverse prefix)
// for each mixed-radix digit. Distinct groups can have different lengths.
// The final carry of doubling the digits detects the centered half exactly.
struct Digits {
    const Matrix &a;
    const Word *table;
    Word *digits;
    Word step;

    __device__ Word q(Word i) const { return a.q[table[3*i]]; }
    __device__ Divisor field(Word i) const { return a.divisor(table[3*i]); }
    __device__ Word eval(Word count, Divisor m, bool negative = false) const {
        Word dest = m.q;
        Word v = negative ? dest - 1 : 0;
        #pragma unroll 1
        for (Word k = count; k; --k) {
            Word i = k - 1;
            // The sum fits even when the radix denotes 2^64.
            v = m.reduce(Wide(v) * modulus(q(i)) + digits[i * step]);
        }
        return v;
    }

    __device__ bool convert(View in, Word offset, Word count) {
        Word carry = 0;
        #pragma unroll 1
        for (Word i = 0; i < count; ++i) {
            Word p = q(i);
            Divisor m = field(i);
            Word r = m.mul(a.at(in, offset + table[3*i] * a.n), table[3*i + 1]);
            Word digit = m.mul(sub(r, eval(i, m), p), table[3*i + 2]);
            digits[i * step] = digit;
            carry = (Wide(digit) * 2 + carry >= modulus(p));
        }
        return carry;
    }

    // Compute floor(x*t/Q + 1/2) mod t without materializing x, Q or their
    // product. Carry propagates from the least significant mixed-radix digit.
    __device__ Word round(Word count, Word t) const {
        Word quotient = 0, half = 0;
        #pragma unroll 1
        for (Word i = 0; i < count; ++i) {
            Wide v = Wide(digits[i * step]) * modulus(t) + quotient;
            Word p = q(i);
            Word r;
            quotient = field(i).divide(v, r);
            half = (Wide(r) * 2 + half >= modulus(p));
        }
        return add(quotient, half, t);
    }

    // Horner conversion to little-endian radix 2^64. The caller supplies
    // enough words for the complete product of the CRT basis.
    __device__ void reconstruct(Word count, Word *value, Word n) const {
        #pragma unroll 1
        for (Word i = count; i; --i) {
            Word carry = digits[(i - 1) * step];
            #pragma unroll 1
            for (Word j = 0; j < n; ++j) {
                Wide z = Wide(value[j]) * modulus(q(i - 1)) + carry;
                value[j] = Word(z);
                carry = Word(z >> 64);
            }
        }
    }

    // As in round(), with a multiword multiplier t. At each step divide
    // digit*t + carry by the current radix. The quotient remains below t.
    __device__ void decode(Word count, Word *v, Word n, const Word *t, bool boolean) const {
        Word half = 0;
        #pragma unroll 1
        for (Word i = 0; i < count; ++i) {
            Word r = 0;
            #pragma unroll 1
            for (Word j = 0; j < n; ++j) {
                Wide z = Wide(digits[i * step]) * t[j] + v[j] + r;
                v[j] = Word(z);
                r = Word(z >> 64);
            }
            #pragma unroll 1
            for (Word j = n; j; --j) {
                Wide z = (Wide(r) << 64) | v[j-1];
                v[j-1] = field(i).divide(z, r);
            }
            half = Wide(r) * 2 + half >= modulus(q(i));
        }
        bool equal = true, nonzero = false;
        #pragma unroll 1
        for (Word j = 0; j < n; ++j) {
            v[j] += half;
            half = half && !v[j];
            equal &= v[j] == t[j];
            nonzero |= v[j] != 0;
        }
        if (equal || boolean) {
            #pragma unroll 1
            for (Word j = 0; j < n; ++j) v[j] = 0;
            v[0] = boolean && !equal && nonzero;
        }
    }
};

// Every integer has a zero sign word and a canonical unsigned magnitude.
// An explicit position vector permits arbitrary gathers, including repeats.
KERNEL(integers) {
    Matrix a(params);
    Word start = a.arg[0], n = a.arg[5];
    Divider length{a.arg[1], a.arg[6]};
    const Word *src = a.arg + 7;
    FOR_EACH(i, a.polys() * length) {
        Word *value = reinterpret_cast<Word *>(out[0].ptr) + i * (n + 1);
        #pragma unroll 1
        for (Word j = 0; j <= n; ++j) value[j] = 0;
        Word pos = a.arg[2] ? in[1].load(i % length) : start + i % length;
        if (pos >= a.n) continue;
        Digits d{a, src, scratch + i * a.limbs, 1};
        d.convert(in[0], i / length * a.stride() + pos, a.limbs);
        if (a.arg[3]) d.decode(a.limbs, value+1, n, src + 3*a.limbs, a.arg[4]);
        else d.reconstruct(a.limbs, value+1, n);
    }
}

enum BasisMode : Word { Unsigned, Centered, Drop, Round };

// One thread per polynomial, source group and requested coefficient.
// Scratch is linear in the source size, with no fixed limb window.
KERNEL(basis) {
    Matrix a(params);
    Word mode = a.arg[0], limbs = a.arg[1], width = a.arg[2];
    Word chunk = a.arg[3], count = a.arg[4], begin = a.arg[5], groups = a.arg[9];
    Divider length{a.arg[6], a.arg[10]}, polys{a.polys(), a.arg[11]};
    bool weighted = a.arg[7];
    const Word *src = a.arg + 12, *dst = src + 3 * count;
    const Word *weights = dst + 6 * limbs;
    FOR_EACH(i, a.polys() * groups * length) {
        Word poly = i / length % polys, start = i / length / polys * chunk;
        Word size = count - start < chunk ? count - start : chunk;
        Word j = i % length, offset = poly * a.stride() + begin + j;
        Word *buf = weighted ? nullptr : scratch + (poly * count + start) * length + j;
        Digits d{a, src + 3 * start, buf, length};
        bool negative = !weighted && d.convert(in[0], offset, size);
        #pragma unroll 1
        for (Word k = 0; k < limbs; ++k) {
            const Word *target = dst + 6*k;
            Divisor m{target[0], {target[4], target[5]}};
            Word q = target[0], value;
            if (mode == Round) {
                value = d.round(size, q);
                if (a.arg[8]) value = value != 0;
            } else {
                Word x = 0;
                if (weighted) {
                    // Center each normalized CRT summand independently.
                    // This differs from centering their joint representative.
                    #pragma unroll 1
                    for (Word l = start; l < start + size; ++l) {
                        Word index = src[3*l], p = a.q[index];
                        Word r = a.divisor(index).mul(a.at(in[0], offset + index * a.n), src[3*l+1]);
                        bool negated = Wide(r) * 2 > modulus(p);
                        Word term = m.mul(negated ? p - r : r, weights[l * limbs + k]);
                        x = negated ? sub(x, term, q) : add(x, term, q);
                    }
                } else {
                    x = d.eval(size, m, mode != Unsigned && negative);
                }
                value = m.mul(x, target[1]);
                if (mode == Drop) {
                    Word y = norm(a.at(in[0], offset + target[2] * a.n), {q, m.inv.hi});
                    value = m.mul(sub(y, value, q), target[3]);
                }
            }
            out[0].store((i / length * limbs + k) * length + j, value, width);
        }
    }
}

// Balanced radix expansion uses the even quotient on ties, including
// negative values. Unsigned expansion can first round away low bits.
// Each retained source tower contributes its own consecutive digit rows.
KERNEL(gadget_decompose) {
    Matrix a(params);
    Divider base{a.arg[0], a.arg[9]};
    Word digits = a.arg[1], balanced = a.arg[2], shift = a.arg[3];
    Divider retained{a.arg[4], a.arg[10]};
    Word limbs = a.arg[5], width = a.arg[6], compact = a.arg[7];
    bool small = a.arg[8];
    const Word *keep = a.arg + 11, *dest = keep + retained;
    FOR_EACH(i, a.polys() * retained * a.n) {
        Word poly = i / a.n / retained, r = i / a.n % retained, j = i % a.n;
        Word l = keep[r], q = a.q[l], x = norm(a.at(in[0], (poly * a.limbs + l) * a.n + j), a.field(l));
        // Balanced ties are symmetric, so divide the magnitude only.
        // The optional initial rounding breaks ties towards positive infinity.
        bool negative = balanced && x > (q ? q >> 1 : Word(1) << 63);
        Word z = negative ? q - x : x;
        if (shift) {
            Word a = z - Word(negative);
            z = (shift < 64 ? a >> shift : 0)
              + (shift <= 64 ? (a >> (shift-1)) & 1 : 0);
        }
        #pragma unroll 1
        for (Word d = 0; d < digits; ++d) {
            Word quotient = base ? z / base : 0;
            Word rem = z - quotient * base, complement = base - rem;
            bool up = balanced && rem && (rem > complement || (rem == complement && (quotient & 1)));
            Word mag = up ? complement : rem;
            bool minus = up != negative;
            z = quotient + up;
            Word row = (small ? poly / a.cols : poly / a.cols * retained + r) * digits + d;
            Word index = ((row * a.cols + poly % a.cols) * limbs) * a.n + j;
            #pragma unroll 1
            for (Word k = small ? r : 0; k < (small ? r + 1 : limbs); ++k) {
                Divider p = compact ? Divider{0, 0} : Divider{dest[2*k], dest[2*k+1]};
                Word value = norm(mag, p);
                Word v = minus ? neg(value, p) : value;
                out[0].store(index + k * a.n, v, width);
            }
        }
    }
}
} // namespace lattice
