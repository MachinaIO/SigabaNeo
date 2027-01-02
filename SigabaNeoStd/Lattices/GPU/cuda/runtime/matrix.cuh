#pragma once
#include "words.cuh"

namespace lattice {
enum class Arithmetic { Add, Sub, Neg, Scale };

template<Arithmetic op>
__device__ void arithmetic(const Matrix &a, const View *in, View out) {
    FOR_EACH(i, a.size()) {
        Divider q = a.mod(i);
        if constexpr (op == Arithmetic::Scale) {
            Divisor m = a.divisor(i / a.n % a.limbs);
            Word scalar = a.arg[0] ? integer(in[0], 0, a.arg[0], m)
                                   : in[0].load(i / a.n % a.limbs);
            a.put(out, i, m.mul(a.at(in[1], i), scalar));
        } else {
            Word x = norm(a.at(in[0], i), q);
            if constexpr (op == Arithmetic::Neg) {
                a.put(out, i, neg(x, q));
            } else {
                Word y = norm(a.at(in[1], i), q);
                a.put(out, i, op == Arithmetic::Add ? add(x, y, q) : sub(x, y, q));
            }
        }
    }
}

KERNEL(matrix_add) { arithmetic<Arithmetic::Add>(Matrix(params), in, out[0]); }
KERNEL(matrix_sub) { arithmetic<Arithmetic::Sub>(Matrix(params), in, out[0]); }
KERNEL(matrix_neg) { arithmetic<Arithmetic::Neg>(Matrix(params), in, out[0]); }
KERNEL(matrix_scale) { arithmetic<Arithmetic::Scale>(Matrix(params), in, out[0]); }

KERNEL(select) {
    Word rows = params[0], cols = params[1], n = params[2], limbs = params[3], width = params[4];
    const Word *arg = params + 5 + limbs;
    FOR_EACH(i, rows * cols * (limbs * n)) {
        Word flag = in[0].byte(i / arg[0]);
        View result = out[0], input = in[flag ? 1 : 2];
        result.store(i, input.load(i, width), width);
    }
}

KERNEL(expand_signed) {
    Matrix a(params);
    FOR_EACH(i, a.size()) {
        Word j = a.arg[0] ? i : (i / a.stride()) * a.n + i % a.n;
        a.put(out[0], i, residue(int64_t(in[0].load(j)), a.mod(i)));
    }
}

// Output rows and columns are independent of the contraction length.
// A compact signed operand can share coefficients or keep one per limb.
KERNEL(matrix_mul) {
    Matrix a(params);
    Word inner = a.arg[0], mode = a.arg[1];
    if (mode == 2) {
        FOR_EACH(i, a.size()) {
            Word row = i / a.stride(), j = i % a.n, q = a.mod(i);
            Divisor m = a.divisor(i / a.n % a.limbs);
            Word left = row * a.arg[2] + i % a.stride() - j;
            Word right = row * a.arg[3] + j * a.arg[4], sum = 0;
            #pragma unroll 1
            for (Word t = 0; t < inner; ++t) {
                Word k = t % a.n;
                Word x = a.at(in[0], left + (j + a.n - k) % a.n);
                Word v = m.mul(x, in[1].load(right + t));
                sum = ((t / a.n) ^ (k > j)) & 1 ? sub(sum, v, q) : add(sum, v, q);
            }
            a.put(out[0], i, sum);
        }
        return;
    }
    if (mode == 3) {
        Word side = in[0].load(0) & 1;
        FOR_EACH(i, a.size()) {
            Word poly = i / a.stride(), row = poly / a.cols;
            Divider digits{inner, a.arg[2]};
            Word tower = row / digits, section = tower / a.limbs;
            Word bit = in[1].load(section / 2 * a.cols + poly % a.cols) & 1;
            Word limb = i / a.n % a.limbs;
            bool use = bit && (section % 2 != side) && (side || i % a.n == 0)
                && tower % a.limbs == limb;
            a.put(out[0], i, use ? power(a.arg[3 + limb], row % digits, a.divisor(limb)) : 0);
        }
        return;
    }
    bool convolution = mode == 1, compact = a.arg[2];
    FOR_EACH(i, a.size()) {
        Word poly = i / a.stride(), slot = i % a.stride(), j = i % a.n;
        Divisor m = a.divisor(i / a.n % a.limbs);
        Word q = m.q, acc = 0;
        #pragma unroll 1
        for (Word k = 0; k < inner; ++k) {
            Word left = (poly / a.cols * inner + k) * a.stride() + slot - j;
            Word right = k * a.cols + poly % a.cols;
            #pragma unroll 1
            for (Word t = 0; t < (convolution ? Word(a.n) : Word(1)); ++t) {
                Word ix = convolution ? t : j;
                Word iy = t > j ? a.n + j - t : j - t;
                Word x = a.at(in[0], left + ix);
                Word index = right * a.stride() + slot - j + iy;
                Word y = compact ? residue(int64_t(in[1].load(a.arg[3] ? index : right * a.n + iy)), {q, m.inv.hi})
                                 : a.at(in[1], index);
                Word v = m.mul(x, y);
                acc = t > j ? sub(acc, v, q) : add(acc, v, q);
            }
        }
        a.put(out[0], i, acc);
    }
}

// An ordinary dot uses [rows][columns][limbs][degree] weights. The second
// operand can be one scalar per column, shared by all slots.
KERNEL(dot) {
    Matrix a(params);
    FOR_EACH(i, a.rows * a.stride()) {
        Word slot = i % a.stride(), acc = 0;
        Divisor m = a.divisor(slot / a.n % a.limbs);
        Word q = m.q;
        #pragma unroll 1
        for (Word k = 0; k < a.cols; ++k) {
            Word x = a.at(in[0], (i / a.stride() * a.cols + k) * a.stride() + slot);
            Word y = a.arg[0] ? in[1].load(k) : a.at(in[1], k * a.stride() + slot);
            acc = add(acc, m.mul(x, y), q);
        }
        a.put(out[0], i, acc);
    }
}

KERNEL(multiply_monomial) {
    Matrix a(params);
    Word period = 2 * a.n;
    Divisor cycle{period, {a.arg[2], a.arg[3]}};
    Word k = a.arg[1] ? integer(in[0], 0, a.arg[1], cycle)
                      : residue(int64_t(in[0].load(0)), {period, cycle.inv.hi});
    FOR_EACH(i, a.size()) {
        Word j = i % a.n, y;
        Divider q = a.mod(i);
        if (a.arg[0]) {
            Word limb = i / a.n % a.limbs, root = a.arg[4 + limb];
            Divisor m = a.divisor(limb);
            Word e = cycle.mul(2 * reverse(j, a.n) + 1, k);
            y = m.mul(a.at(in[1], i), power(root, e, m));
        } else {
            Word src = (j + period - k) % Divider{period, cycle.inv.hi};
            y = norm(a.at(in[1], i - j + src % a.n), q);
            if (src >= a.n) y = neg(y, q);
        }
        a.put(out[0], i, y);
    }
}

KERNEL(ring_automorphism) {
    Matrix a(params);
    Word k = in[0].load(0);
    Word d = 2 * a.n, r = k;
    while (r) {
        Word next = d % r;
        d = r;
        r = next;
    }
    if (d != 1) {
        FOR_EACH(i, a.size()) a.put(out[0], i, 0);
        if (!threadIdx.x && !blockIdx.x) *status = 2;
        return;
    }
    Divisor cycle{2 * a.n, {a.arg[1], a.arg[2]}};
    FOR_EACH(i, a.size()) {
        Word j = i % a.n;
        if (a.arg[0]) {
            Word e = cycle.mul(2 * reverse(j, a.n) + 1, k);
            a.put(out[0], i, a.at(in[1], i - j + reverse(e / 2, a.n)));
        } else {
            Word e = cycle.mul(j, k);
            Divider q = a.mod(i);
            Word x = norm(a.at(in[1], i), q);
            a.put(out[0], i - j + e % a.n, e >= a.n ? neg(x, q) : x);
        }
    }
}

KERNEL(transpose) {
    Matrix a(params);
    FOR_EACH(i, a.size()) {
        Word poly = i / a.stride(), j = i % a.n;
        Word dst = (poly % a.cols * a.rows + poly / a.cols) * a.stride() + i % a.stride() - j;
        Word v = a.at(in[0], i);
        if (a.arg[0] && a.arg[1]) j = a.n - 1 - j;
        else if (a.arg[0] && j) {
            j = a.n - j;
            v = neg(norm(v, a.mod(i)), a.mod(i));
        }
        a.put(out[0], dst + j, v);
    }
}

KERNEL(slice) {
    Matrix a(params);
    Word r = a.arg[0], c = a.arg[1], h = a.arg[2], start = a.arg[4];
    Divider w{a.arg[3], a.arg[6]}, length{a.arg[5], a.arg[7]};
    FOR_EACH(i, h * w * a.limbs * length) {
        Word poly = i / length / a.limbs;
        Word base = ((r + poly / w) * a.cols + c + poly % w) * a.stride();
        Word src = base + (i / length % a.limbs) * a.n + start + i % length;
        a.put(out[0], i, a.at(in[0], src));
    }
}

KERNEL(concat) {
    Matrix a(params);
    Word h = a.arg[0], w = a.arg[1], axis = a.arg[2];
    Divider cols{axis == 0 ? Word(a.cols) : a.cols + w, a.arg[3]};
    Word rows = axis == 1 ? a.rows : a.rows + h;
    FOR_EACH(i, rows * cols * a.stride()) {
        Word poly = i / a.stride(), r = poly / cols, c = poly % cols;
        Word slot = i % a.stride(), v = 0;
        if (r < a.rows && c < a.cols)
            v = a.at(in[0], (r * a.cols + c) * a.stride() + slot);
        else if (r >= rows - h && c >= cols - w)
            v = a.at(in[1], ((r - (rows - h)) * w + c - (cols - w)) * a.stride() + slot);
        a.put(out[0], i, v);
    }
}

KERNEL(extract_coefficient) {
    Matrix a(params);
    Divider count{a.arg[0], a.arg[1]};
    FOR_EACH(i, a.polys() * a.limbs * count) {
        Word k = in[0].load(i % count);
        a.put(out[0], i, k < a.n ? a.at(in[1], i / count * a.n + k) : 0);
    }
}

KERNEL(lift_to_const_poly) {
    Matrix a(params);
    FOR_EACH(i, a.size()) {
        Divider q = a.mod(i);
        Word j = a.arg[0] ? i / a.stride() : 0;
        Word x = in[0].load(j);
        Word value = a.arg[3] ? integer(in[0], j, a.arg[3], a.divisor(i / a.n % a.limbs)) :
                     a.arg[1] ? residue(int64_t(x), q) : norm(x, q);
        a.put(out[0], i, (a.arg[2] || i % a.n == 0) ? value : 0);
    }
}

// Coefficient-major, little-endian bits. The optional two-codeword encoding
// accepts arbitrary representatives in each limb, including torus signs.
KERNEL(pack_poly_coeffs) {
    Matrix a(params);
    Word bits = a.arg[0], packed = a.arg[1], encoded = a.arg[2];
    FOR_EACH(i, a.size()) {
        Word at = (i / a.stride() * a.n + i % a.n) * bits;
        Word x = 0, q = a.mod(i);
        #pragma unroll 1
        for (Word b = bits; b; --b) {
            Word j = at + b - 1;
            Word bit = packed ? (in[0].byte(j >> 3) >> (j & 7)) & 1 : in[0].byte(j) & 1;
            x = add(add(x, x, q), bit, q);
        }
        if (encoded) x = a.arg[3 + 2 * (i / a.n % a.limbs) + x];
        a.put(out[0], i, x);
    }
}
} // namespace lattice
