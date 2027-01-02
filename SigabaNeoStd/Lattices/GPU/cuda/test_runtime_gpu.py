"""Runtime GPU regressions against independent integer and tape references."""

import argparse
import collections
import ctypes as ct
import math
import os
import random
import struct
import subprocess
import sys
import traceback

from check_gpu import ROOT, digest
from gpu_driver import Driver, KernelStatus, SIZE, U64 as DevicePtr, words
from gpu_runtime import KERNELS, MASK, U64, Ring, plan


def pack(values, width=8):
    if isinstance(values, bytes):
        return values
    values = list(values)
    return struct.pack("<" + ("I" if width == 4 else "Q") * len(values), *values)


def unpack(raw, width=8):
    return [x for x, in struct.iter_unpack("<I" if width == 4 else "<Q", raw)]


def check(gpu, op, ring, operands, expected, *, width=None, coins=b"", **options):
    call = plan(op, ring, **options)
    actual = gpu.execute(call, [pack(v, ring.width) for v in operands], coins=coins)
    want = pack(expected, width or ring.width)
    if actual != want:
        idx = next((i for i, (x, y) in enumerate(zip(actual, want)) if x != y), len(want))
        raise AssertionError(f"{op} byte {idx}, got {actual[idx:idx+8].hex()}, "
                             f"wanted {want[idx:idx+8].hex()}, {options}")


def rejects(fn, error=ValueError, status=None):
    try:
        fn()
    except error as exc:
        if status is not None:
            assert exc.status == status
        return
    raise AssertionError(f"expected {error.__name__}")


def crt(seq, r):
    return [x % q for start in range(0, len(seq), r.degree)
            for q in r.moduli for x in seq[start:start+r.degree]]


def integers(xs, n):
    return words([v for x in xs for v in [int(x < 0)] +
                  [(abs(x) >> (64*j)) & MASK for j in range(n)]])


def centered_sum(x, basis, scale):
    product = math.prod(basis)
    result = 0
    for q in basis:
        w = product // q
        z = x * pow(scale*w, -1, q) % q
        result += w * (z - q if z > q//2 else z)
    return result


def naive_ntt(xs, ring):
    n = ring.degree
    reverse = [int(f"{i:0{(n-1).bit_length()}b}"[::-1], 2) for i in range(n)]
    return [sum(x * pow(psi, k*(2*j+1), q) for k, x in enumerate(xs[b:b+n])) % q
            for b in range(0, len(xs), n)
            for q, psi in zip(ring.moduli, ring.ntt_roots()) for j in reverse]


def runtime_matrix(gpu, rng):
    for r in [Ring(3, (17, 2**32), 4), Ring(9, (257, 2**60-93, U64-59, U64)),
              Ring(1, tuple(range(2, 68)))]:
        p = 6
        qs = [q for q in r.moduli for _ in range(r.degree)]*p
        a = [rng.randrange(q) if i % 2 else q-1 for i, q in enumerate(qs)]
        b = [rng.randrange(q) if i % 3 else q-1 for i, q in enumerate(qs)]
        shape = dict(rows=2, cols=3)
        for op, f in [("matrix_add", int.__add__), ("matrix_sub", int.__sub__)]:
            check(gpu, op, r, [a,b], [f(x,y) % q for x,y,q in zip(a,b,qs)], **shape)
        check(gpu, "matrix_neg", r, [a], [-x % q for x,q in zip(a,qs)], **shape)
        scalar = -(1 << 102) + 13
        check(gpu, "matrix_scale", r, [integers([scalar], 2), a],
              [x*scalar % q for x,q in zip(a,qs)], integer_words=2, **shape)
        check(gpu, "lift_to_const_poly", r, [integers([scalar], 2)],
              crt([scalar] + [0]*(r.degree-1), r), integer_words=2)
        for name in ["matrix_scale", "rns_scale"]:
            check(gpu, name, r, [words(r.scalar(scalar)),a],
                  [x*scalar % q for x,q in zip(a,qs)], **shape)
        flags = bytes([0, 1, 255, 0, 0, 1])
        for name in ["select", "rns_select"]:
            check(gpu, name, r, [flags,a,b],
                  [x if flags[i//r.words] else y for i,(x,y) in enumerate(zip(a,b))],
                  flags=p, **shape)
        check(gpu, "transpose", r, [a],
              [a[(i*3+j)*r.words+k] for j in range(3) for i in range(2) for k in range(r.words)],
              **shape)
        adjoint = []
        for j in range(3):
            for i in range(2):
                for limb,q in enumerate(r.moduli):
                    s = (3*i+j)*r.words+limb*r.degree
                    adjoint += [a[s]] + [-x % q for x in reversed(a[s+1:s+r.degree])]
        check(gpu, "transpose", r, [a], adjoint, adjoint=True, **shape)
        keep = (r.moduli[-1], r.moduli[0])
        dst = Ring(r.degree, keep)
        check(gpu, "modulus_reduce", r, [a],
              [a[(i*r.limbs+j)*r.degree+k] for i in range(p)
               for j in [r.limbs-1,0] for k in range(r.degree)],
              destination=dst, width=8, **shape)
        check(gpu, "slice", r, [a],
              [a[i*r.words+j*r.degree+r.degree-1] for i in (4,5) for j in range(r.limbs)],
              row=1, column=1, start=r.degree-1, **shape)
        indices = [r.degree-1, 0, r.degree, MASK]
        check(gpu, "extract_coefficient", r, [words(indices),a],
              [a[i*r.degree+k] if k < r.degree else 0 for i in range(p*r.limbs) for k in indices],
              count=len(indices), **shape)
        for axis in ["rows", "columns", "diagonal"]:
            shape2 = (4 if axis != "columns" else 2, 6 if axis != "rows" else 3)
            h,w = shape2
            y = list(range(h*w*r.words))
            height = 2 if axis == "columns" else 2+h
            width = 3 if axis == "rows" else 3+w
            expected = []
            for i in range(height):
                for j in range(width):
                    if i < 2 and j < 3:
                        offset = (i*3+j)*r.words
                        expected += a[offset:offset+r.words]
                    elif i >= height-h and j >= width-w:
                        offset = ((i-height+h)*w+j-width+w)*r.words
                        expected += y[offset:offset+r.words]
                    else:
                        expected.extend([0]*r.words)
            check(gpu, "concat", r, [a,y], expected, other_rows=h, other_cols=w, axis=axis, **shape)

    r = Ring(1, (U64-59, 97, 2**32))
    for rows, cols in [(1,1), (1,631), (3,113)]:
        a = [rng.getrandbits(64) for _ in range(rows*cols*r.words)]
        b = [rng.getrandbits(64) for _ in range(cols*r.words)]
        for op in ["inner_product","batch_inner_product","row_dot_product","row_select_sum"]:
            if op == "inner_product" and rows > 1:
                continue
            scalar = op == "row_select_sum"
            v = b[:cols] if scalar else b
            result = [sum(a[(i*cols+k)*r.words+l] * v[k if scalar else k*r.words+l]
                          for k in range(cols)) % q for i in range(rows)
                      for l,q in enumerate(r.moduli)]
            check(gpu, op, r, [v,a] if op == "row_dot_product" else [a,v], result,
                  rows=rows, cols=cols, scalar_rhs=scalar)


def runtime_ring(gpu, rng):
    for n in (1, 8, 32):
        r = Ring(n, (193, 257, 1152921504606584833, U64 - (1 << 32) + 1))
        xs = [rng.randrange(-100, 100) for _ in range(6*n)]
        ys = [rng.randrange(-10, 10) for _ in range(12*n)]
        ev, coeff = naive_ntt(xs, r), crt(xs, r)
        check(gpu, "ntt", r, [coeff], ev, rows=2, cols=3)
        check(gpu, "ntt", r, [ev], coeff, rows=2, cols=3, inverse=True)
        for e in [0, 1, -3, 2*n+2, -(1 << 63)]:
            z = [xs[i*n+(j-e)%n]*(-1 if (j-e)//n % 2 else 1) for i in range(6) for j in range(n)]
            for form in [False, True]:
                check(gpu, "multiply_monomial", r, [words([e&MASK]), ev if form else coeff],
                      naive_ntt(z, r) if form else crt(z, r), rows=2, cols=3, evaluation=form)
        for k in (1,3,2*n-1):
            z = [0]*len(xs)
            for i,x in enumerate(xs):
                j = (i%n*k)%(2*n)
                z[i//n*n+j%n] = -x if j >= n else x
            for form in [False, True]:
                check(gpu, "ring_automorphism", r, [words([k]), ev if form else coeff],
                      naive_ntt(z,r) if form else crt(z,r), rows=2, cols=3, evaluation=form)
        product = [sum(xs[(i*3+k)*n+t] * ys[(k*4+j)*n+(s-t)%n] * (-1 if t>s else 1)
                       for k in range(3) for t in range(n))
                   for i in range(2) for j in range(4) for s in range(n)]
        for form in ("coefficient", "evaluation", "ntt"):
            encode = naive_ntt if form == "evaluation" else crt
            check(gpu, "matrix_mul", r, [encode(xs,r),encode(ys,r)], encode(product,r),
                  rows=2, cols=4, inner=3, form=form)
            for small in (True, False):
                rhs = crt(ys, Ring(n, (U64,)*(r.limbs if small else 1)))
                check(gpu, "matrix_mul", r, [encode(xs,r), words(rhs)], encode(product,r),
                      rows=2, cols=4, inner=3, form=form, compact=True, small=small)
    r = Ring(7, (17, 37), 4)
    a,b = list(range(7)), [3,1,0,1,-1,1,3]
    c = [sum(x*b[(i-k)%7]*(-1 if k>i else 1) for k,x in enumerate(a)) for i in range(7)]
    check(gpu, "rns_negacyclic_mul", r, [crt(a,r),crt(b,r)], crt(c,r))
    e = -(1 << 140) + 5
    check(gpu, "multiply_monomial", r, [integers([e], 3), crt(a,r)],
          crt([a[(j-e)%7]*(-1 if (j-e)//7 % 2 else 1) for j in range(7)],r), integer_words=3)
    check(gpu, "ring_automorphism", r, [words([3]),crt(a,r)], crt([0,5,-3,1,6,-4,2],r),
          evaluation=False)
    terms, row_stride, coefficient_stride = 16, 27, 2
    weights = [rng.randrange(11) for _ in range(row_stride + 6*coefficient_stride + terms)]
    expected = [sum(a[(j-t)%7] * weights[i*row_stride+j*coefficient_stride+t] *
                    (-1 if (j-t)//7 % 2 else 1) for t in range(terms))
                for i in range(2) for j in range(7)]
    check(gpu, "matrix_mul", r, [crt(a,r), words(weights)], crt(expected,r), rows=2,
          form="strided", matrix_stride=0, terms=terms, row_stride=row_stride,
          coefficient_stride=coefficient_stride)
    for side, base in ((0, 15), (1, 15), (0, U64), (1, 2**201+9)):
        digits, bits = 6, [1,0,1]
        expected = [pow(base, d, q) if bit and side != s and (side or j == 0) and i == l else 0
                    for bit in bits for s in range(2) for i in range(r.limbs) for d in range(digits)
                    for l,q in enumerate(r.moduli) for j in range(7)]
        check(gpu, "matrix_mul", r, [words([side]),words(bits)], expected, rows=3,
              form="gadget", base=base, digits=digits)
    # The previous 65,536 coefficient ceiling and the fixed transform sizes.
    r = Ring(131072, (2013265921,), 4)
    seq = [rng.randrange(r.moduli[0]) for _ in range(r.degree)]
    ev = gpu.execute(plan("ntt", r), [pack(seq,4)])
    check(gpu, "ntt", r, [ev], seq, inverse=True)
    check(gpu, "matrix_scale", r, [words([3]),seq], [3*x % r.moduli[0] for x in seq])


def runtime_conversion(gpu, rng):
    # X changes evaluation order when only the first tower's root changes.
    src = Ring(2, (5, 13), roots=(2, 5))
    slots = [2, 3, 5, 8]
    for dst, expected in [(Ring(2, (5, 13), roots=(3, 5)), [3, 2, 5, 8]),
                          (Ring(2, (13, 5), 4, roots=(5, 2)), [5, 8, 2, 3]),
                          (Ring(2, (13, 5), 4, roots=(5, 3)), [5, 8, 3, 2])]:
        check(gpu, "modulus_switch", src, [slots], expected, width=dst.width,
              destination=dst, evaluation=True)
    check(gpu, "modulus_reduce", src, [slots], [3, 2],
          destination=Ring(2, (5,), roots=(3,)), evaluation=True)

    for moduli in ((17, 97, 257, 193), (1152921504606584833, 576460752301785089, 65537)):
        r = Ring(8, moduli)
        n, p = r.degree, 5
        Q = math.prod(moduli)
        x = [0,1,Q//2,Q//2+1,Q-1] + [rng.randrange(Q) for _ in range(p*n-5)]
        size = ((Q-1).bit_length()+63)//64
        check(gpu, "polynomial_values", r, [crt(x,r)], integers(x,size), cols=p)
        positions = [1,6,1,0]
        extracted = [x[i*n+j] for i in range(p) for j in positions]
        check(gpu, "extract_coefficient", r, [words(positions),naive_ntt(x,r)],
              integers(extracted,size), count=len(positions), reconstruct=True, evaluation=True, cols=p)
        for t in (1, 2, 1 << 64, (1 << 180)-1, 1 << 261):
            for output_bool in [True, False]:
                want = [((v*t+Q//2)//Q)%t for v in x]
                if output_bool:
                    want = [int(v!=0) for v in want]
                check(gpu, "threshold_decode", r, [crt(x,r)], integers(want,(t.bit_length()+63)//64),
                      plaintext=t, cols=p, output_bool=output_bool)
        dst = Ring(n, (37, 43), 4)
        signed = [(v+Q//2)%Q-Q//2 for v in x]
        for op in ("rns_base_lift", "rns_centered_lift_mod","rns_decode_2limb","coefficient_basis"):
            scale = 137 if op == "rns_decode_2limb" else 1
            vals = signed if op in ("rns_centered_lift_mod","rns_decode_2limb") else x
            check(gpu,op,r,[crt(x,r)],crt([v*scale for v in vals],dst),cols=p,
                  destination=dst, scale=scale, width=4)
        for target in (2, 19, 2**32, U64-59, U64):
            dest = Ring(n, (target,))
            for op in ("threshold_decode", "word_slice","word_extract","modulus_switch"):
                length = 1 if op=="word_extract" else 6
                values = [((v*target+Q//2)//Q)%target for i,v in enumerate(x) if 1<=i%n<1+length]
                check(gpu,op,r,[crt(x,r)],values,cols=p,destination=dest,start=1,length=length)
        keep = Ring(n,(moduli[-1],moduli[0]))
        m = math.prod(moduli[1:-1])
        t = 7 + m*(1<<90)
        z = [(v-t*((v*pow(t,-1,m)+m//2)%m-m//2))//m for v in x]
        extra = [rng.randrange(1000) for _ in x]
        for op in ("rns_mod_down", "rns_mod_down_unary", "block_mod_switch", "rns_mod_down_limb"):
            ev = op != "rns_mod_down_limb"
            encode = naive_ntt if ev else crt
            add = op == "rns_mod_down"
            inputs = [encode(x,r)] + ([encode(extra,keep)] if add else [])
            result = z
            if op in ("rns_mod_down", "rns_mod_down_unary"):
                result = [(v - t*centered_sum(v,moduli[1:-1],t))//m for v in x]
            expected = [v+w for v,w in zip(result,extra)] if add else result
            check(gpu,op,r,inputs,encode(expected,keep),cols=p,destination=keep,plaintext=t,add=add)
        check(gpu, "rns_mod_down", r, [crt(x,r)], crt(z,keep), cols=p, destination=keep,
              plaintext=t, exact=True, evaluation=False)
        check(gpu, "modulus_switch", r, [crt(x,r)], crt([(v+m//2)//m for v in x],keep),
              cols=p, destination=keep)
        for chunk in [1, 2, r.limbs]:
            for exact,normalize in [(True,True), (False,True), (False,False)]:
                digits = []
                for start in range(0, r.limbs, chunk):
                    group = moduli[start:start+chunk]
                    d = math.prod(group)
                    scale = Q//d if normalize else 1
                    for v in x:
                        digits.append((v*pow(scale,-1,d)+d//2)%d-d//2 if exact
                                      else centered_sum(v,group,scale))
                for op,ev in [("rns_mod_up",True),("rns_mod_up_unary",False)]:
                    extended = Ring(n, moduli+(113,))
                    encode = naive_ntt if ev else crt
                    check(gpu,op,r,[encode(x,r)],encode(digits,extended),
                          cols=p, destination=extended, digit_size=chunk, evaluation=ev,
                          exact=exact, normalize=normalize)

    r = Ring(4, (U64,))
    x = [0, (1 << 63)-1, 1 << 63, MASK]
    check(gpu, "modulus_switch", r, [x], [0,3,3,0], destination=Ring(4,(6,)))
    check(gpu, "modulus_reduce", r, [x], [0,255,0,255], destination=Ring(4,(256,)))
    check(gpu, "threshold_decode", r, [x], [0,1,1,0], destination=Ring(4,(6,)), output_bool=True)
    many = tuple(j for j in range(3,400) if all(j % k for k in range(2,math.isqrt(j)+1)))[:64]
    r = Ring(1, many)
    Q = math.prod(many)
    check(gpu, "rns_centered_lift_mod", r, [crt([Q-1],r)], [1008], destination=Ring(1,(1009,)))
    check(gpu, "polynomial_values", r, [crt([Q-1],r)], integers([Q-1],(Q.bit_length()+63)//64))
    check(gpu, "modulus_switch", r, [crt([Q-1],r)], crt([Q-1],r), destination=r)


def runtime_digits(gpu, rng):
    r = Ring(5, (37, 101, 65537), 4)
    messages = [rng.getrandbits(100) for _ in range(10)]
    bits = [(x >> k)&1 for x in messages for k in range(100)]
    tape = sum(v << i for i,v in enumerate(bits)).to_bytes((len(bits)+7)//8, "little")
    for packed,data in [(False,bytes(bits)),(True,tape)]:
        check(gpu,"pack_poly_coeffs",r,[data],crt(messages,r),bits=100,packed=packed,rows=2)
    flags = [0,1,1,0,1]
    check(gpu,"pack_poly_coeffs",r,[bytes(flags)],crt([15 if v else -15 for v in flags],r),
          encoding=(-15,15))
    values = [-3, 11, -27, 0, 31, -12, 19, 23, -1, 17]
    check(gpu,"lift_to_const_poly",r,[words([MASK,3])],crt([-1,0,0,0,0,3,0,0,0,0],r),
          cols=2,per_polynomial=True)
    for base in (2, 3, 10, 1 << 40, U64, 2**177+3):
        digits = 17
        target = Ring(5, (103, U64-59))
        rows = []
        for limb in (2,0):
            q = r.moduli[limb]
            z = [(v+q//2)%q-q//2 for v in values]
            for _ in range(digits):
                for i,x in enumerate(z):
                    u,v = divmod(x,base)
                    if 2*v > base or (2*v == base and u%2):
                        u,v = u+1,v-base
                    z[i] = u
                    rows.append(v)
        check(gpu,"gadget_decompose",r,[crt(values,r)],crt(rows,target),cols=2,keep=(2,0),
              base=base,digits=digits,destination=target,width=8)
        check(gpu,"gadget_decompose",r,[crt(values,r)],[x&MASK for x in rows],cols=2,keep=(2,0),
              base=base,digits=digits,compact=True,width=8)
    # With no explicit digit count, even a non-power-of-two radix must
    # cover the largest retained modulus.
    q = max(r.moduli)
    digits = 1
    while 3**digits <= q:
        digits += 1
    ordinary = [((v % q) // (3**i)) % 3 for i in range(digits) for v in values]
    check(gpu, "gadget_decompose", r, [crt(values,r)], ordinary, cols=2, keep=(2,),
          base=3, compact=True, balanced=False, width=8)
    r = Ring(5,(2**32,))
    xs = [0,32767,32768,123456789,2**32-1]
    digits = [((x+32768)>>(16+2*j))&3 for j in range(8) for x in xs]
    check(gpu,"gadget_decompose",r,[xs],digits,base=4,digits=8,balanced=False,shift=16)
    r = Ring(4, (U64,))
    xs = [0, 1 << 63, MASK-1, MASK]
    for shift in (0, 63, 64, 65, 10**30):
        rounded = [x if not shift else (x + (1 << (shift-1))) >> shift if shift <= 65 else 0
                   for x in xs]
        check(gpu, "gadget_decompose", r, [xs], rounded + [0]*4,
              base=U64+1, digits=2, balanced=False, shift=shift)
    r = Ring(2, (17, 97))
    check(gpu, "gadget_decompose", r, [crt([14,9],r)],
          [(-3)&MASK,0,(-2)&MASK,1,0,MASK,2,1], base=8, digits=2, small=True, compact=True)

    # Exercise both halves of even ties after rounding a signed magnitude.
    # Include the exact torus midpoint, which is nonnegative.
    r = Ring(9, (U64,))
    centered = [0, -1, 1, -3, 3, -(1 << 63) + 1, (1 << 63), -13, 13]
    for base in (2, 6, (1 << 63) + 2, U64):
        for shift in (0, 1, 2, 62, 63, 64, 65):
            digits = []
            z = [(x + (1 << shift) // 2) >> shift for x in centered]
            for _ in range(3):
                for i, x in enumerate(z):
                    quotient, rem = divmod(x, base)
                    if rem * 2 > base or (rem * 2 == base and quotient % 2):
                        quotient, rem = quotient + 1, rem - base
                    digits.append(rem & MASK)
                    z[i] = quotient
            check(gpu, "gadget_decompose", r, [crt(centered, r)], digits,
                  base=base, digits=3, shift=shift, balanced=True, compact=True)


def gaussian_reference(data, sigma, bound, trials=256, modulus=0):
    """Independent unlimited-precision evaluation on a finite bit string."""
    tape, pos = int.from_bytes(data, "little"), 0

    def take(n):
        nonlocal pos
        pos += n
        if pos > 8*len(data):
            raise EOFError
        return (tape >> (pos-n)) & ((1 << n)-1)

    def uniform(n):
        while True:
            x = take((n-1).bit_length())
            if x < n:
                return x

    def bernoulli(a,b):
        if a==b:
            return True
        while a:
            expected,a = divmod(2*a,b)
            if take(1) != expected:
                return bool(expected)
        return False

    def exp(a=1,b=1):
        length = 0
        while not uniform(length+1) and bernoulli(a,b):
            length += 1
        return length%2 == 0

    num,den = sigma.as_integer_ratio()
    t = 1 << (math.ceil(sigma)-1).bit_length()
    try:
        for _ in range(trials):
            if bound < t and not modulus:
                k,mag = 1,uniform(bound+1)
            else:
                k = 0
                while exp():
                    k += 1
                if k*t > 1 << 63:
                    continue
                mag = k*t + uniform(t)
            sign = take(1)
            x = -mag if sign else mag
            if (sign and not mag) or not -(1 << 63) <= x < 1 << 63:
                continue
            if (min(x%modulus,(-x)%modulus) if modulus else mag) > bound:
                continue
            divisor = 2*num*num
            whole,part = divmod((x*den)**2,divisor)
            assert whole+1>=k
            if all(exp() for _ in range(whole-k+1)) and exp(part,divisor):
                return x
    except EOFError:
        pass
    return None


def runtime_sampling(gpu, rng):
    r = Ring(17, (97, 65537, 576460752301785089))
    for name in ["rns_uniform_sample", "uniform_residue_sample"]:
        qs = [q for q in r.moduli for _ in range(r.degree)]*2
        draws = [[U64%q-1, U64%q, MASK] for q in qs]
        check(gpu,name,r,[],[U64%q for q in qs],trials=3,rows=2,coins=words(sum(draws, [])))
    for lo,hi in [(-(1<<63),(1<<63)-1),(-15,99),(-17,-17)]:
        tape = [rng.getrandbits(64) for _ in range(17*2*4)]
        span = hi-lo+1
        x = [lo+next(v % span for v in tape[i:i+4] if v>=U64%span) for i in range(0,len(tape),4)]
        check(gpu,"uniform_interval_sample",r,[],crt(x,r),minimum=lo,maximum=hi,trials=4,
              cols=2,coins=words(tape))
    for eta in (1, 64, 129, 257, 769):
        size = (2*eta+63)//64*8
        tape = rng.randbytes(size*r.degree)
        x = [int.from_bytes(tape[i:i+size],"little") for i in range(0,len(tape),size)]
        population = lambda v: (v % (1<<eta)).bit_count()
        result = [population(v)-population(v>>eta) for v in x]
        for name in ["cbd_sample","rns_cbd_sample"]:
            check(gpu,name,r,[],crt(result,r),coins=tape,eta=eta)
    for sigma,bound in [(5e-324,1), (0.125,3), (0.8,5), (1,0), (2.5,1), (8.75,110),
                        (2**40+.5, 1 << 46), (1 << 58, 1 << 63),
                        ((1 << 63)-1, 1 << 63), (1 << 63, 1 << 63)]:
        size = 256*8
        tape = rng.randbytes(size*r.degree*2)
        z = [gaussian_reference(tape[i:i+size],sigma,bound) for i in range(0,len(tape),size)]
        assert None not in z
        check(gpu,"gaussian_sample",r,[],crt(z,r),rows=2,sigma=sigma,bound=bound,coins=tape)
        check(gpu,"gaussian_sample",r,[],[v&MASK for v in z],rows=2,sigma=sigma,
              bound=bound,compact=True,coins=tape)

    small = Ring(17,(7,))
    tape = rng.randbytes(2048*17)
    z = [gaussian_reference(tape[i:i+2048],30,2,modulus=7) for i in range(0,len(tape),2048)]
    check(gpu,"gaussian_sample",small,[],crt(z,small),sigma=30,bound=2,
          centered_bound=True,coins=tape)
    check(gpu,"gaussian_sample",r,[],crt(z,r),sigma=30,bound=2,coefficient_modulus=7,coins=tape)
    # Replaying the extended tape must preserve every original prefix, even
    # for lanes that completed on the first attempt.
    chunks = []
    def source(size):
        chunk = rng.randbytes(size)
        if not chunks:
            chunk = bytes(8) + chunk[8:]
        chunks.append(chunk)
        return chunk
    output = gpu.sample("gaussian_sample", r, sigma=2.25, bound=11,
                        coefficient_modulus=0, words=1, trials=1, random_bytes=source)
    assert len(chunks) > 1
    values = []
    for i in range(r.degree):
        data = b"".join(x[i*(len(x)//r.degree):(i+1)*(len(x)//r.degree)] for x in chunks)
        values.append(gaussian_reference(data, 2.25, 11, len(data)//8))
    assert output == pack(crt(values,r))
    # The second lane succeeds immediately. A fresh retry of the entire
    # batch would incorrectly change its answer from 7 to 13.
    q = (1 << 63) + 1
    for name, offset, options in [
        ("lattice.uniform_residue_sample", 0, {}),
        ("rns_uniform_sample", 0, {}),
        ("uniform_interval_sample", -4, dict(minimum=-4, maximum=q-5)),
    ]:
        chunks = iter((words([0, q+7]), words([q+11, q+13])))
        result = gpu.sample(name, Ring(2, (q,)), random_bytes=lambda n: next(chunks),
                            trials=1, **options)
        assert result == words([11+offset, 7+offset])
    assert gpu.sample("cbd_sample", r, eta=97, random_bytes=bytes) == bytes(r.bytes)
    # Compare the observed masses on the complete support, including the tails.
    count = 16384
    call = plan("gaussian_sample", Ring(count,(65537,)), sigma=1.5, bound=4, compact=True)
    output = gpu.execute(call, coins=rng.randbytes(call.coin_bytes))
    counts = collections.Counter(x for x, in struct.iter_unpack("<q", output))
    ws = {x: math.exp(-x*x/4.5) for x in range(-4,5)}
    assert counts.keys() <= ws.keys()
    for x,w in ws.items():
        p = w/sum(ws.values())
        assert abs(counts[x]-count*p) < 6*math.sqrt(count*p*(1-p)), (x,counts[x],p)
    for name,opts in [("gaussian_sample", dict(sigma=3, words=1)),
                      ("uniform_residue_sample",dict(trials=1)),
                      ("uniform_interval_sample",dict(minimum=0,maximum=6,trials=1))]:
        call = plan(name, r, **opts)
        rejects(lambda: gpu.execute(call, coins=bytes(call.coin_bytes)),KernelStatus,1)


def runtime_invalid(gpu, rng):
    r = Ring(8,(17,97))
    a = bytes(r.bytes)
    rejects(lambda: gpu.execute(plan("ring_automorphism",r), [words([2]),a]),KernelStatus,2)
    rejects(lambda: gpu.execute(plan("matrix_add",r), [a,a[:-1]]))
    rejects(lambda: gpu.sample("matrix_neg", r))
    rejects(lambda: gpu.sample("uniform_residue_sample", r, random_bytes=lambda n: b""))
    rejects(lambda: gpu.execute(plan("gaussian_sample",r,sigma=1), coins=b""))
    for fn in [
        lambda: Ring(0,(13,)), lambda: Ring(1,()), lambda: Ring(8,(U64,),4),
        lambda: plan("matrix_mul",r,rows=1<<63), lambda: plan("ntt",Ring(17,(97,))),
        lambda: plan("ntt",Ring(8,(33,))), lambda: plan("ntt",Ring(8,(17,),roots=(1,))),
        lambda: plan("slice",r,start=1,length=8), lambda: plan("slice",r,column=1),
        lambda: plan("gadget_decompose",r,base=1,digits=2),
        lambda: plan("gadget_decompose",r,base=8,digits=0),
        lambda: plan("gaussian_sample",r,sigma=0),
        lambda: plan("gaussian_sample",r,sigma=float('nan')),
        lambda: plan("gaussian_sample",r,sigma=(1<<63)+1),
        lambda: plan("gaussian_sample",r,sigma=True),
        lambda: plan("rns_base_lift",r,destination=r,centered=2),
        lambda: plan("gadget_decompose",r,base=3,compact=2),
        lambda: plan("threshold_decode",r,plaintext=0),
        lambda: plan("matrix_mul",r,small=True),
        lambda: plan("uniform_interval_sample",r,minimum=5,maximum=0),
        lambda: plan("rns_mod_down",r,destination=Ring(8,(17,)),plaintext=97),
        lambda: plan("modulus_reduce",r,destination=Ring(8,(19,))),
        lambda: plan("rns_mod_down",r,destination=r),
    ]:
        rejects(fn)
    assert KERNELS["gaussian_sample"] != KERNELS["cbd_sample"]


def runtime_wide(gpu, rng):
    """Compare the unreduced integer kernels with exact Python integers."""
    for windows, groups, length in [(1, 1, 1), (259, 3, 7), (127, 5, 64), (11, 2, 1025)]:
        r = Ring(length, (U64,))
        x = [rng.getrandbits(16) for _ in range(groups*length)]
        y = [rng.getrandbits(16) for _ in range(groups*(windows+length-1))]
        x[:length] = [65535]*length
        y[:length] = [65535]*length
        want = [sum(x[g*length+j] * y[g*(windows+length-1)+i+j] for j in range(length))
                for g in range(groups) for i in range(windows)]
        check(gpu, "window_dot", r, [struct.pack(f"<{len(z)}H", *z) for z in (x,y)],
              want, rows=windows, cols=groups)

    for n, limbs in [(1, 1), (256, 2), (279, 9), (5, 1031)]:
        r = Ring(limbs, (U64,))
        x = [rng.getrandbits(32) for _ in range(n*limbs)]
        y = [rng.getrandbits(32) for _ in range(n*limbs)]
        x[0] = y[0] = (1 << 32) - 1
        check(gpu, "widen_add", r, [pack(x,4),pack(y,4)],
              [a+b for a,b in zip(x,y)], rows=n)
        a = [rng.getrandbits(64) for _ in range(n*limbs)]
        b = a.copy()
        for j in range(1,n):
            b[j+n*(j%limbs)] ^= 1 << (j%64)
        check(gpu, "wide_lt", r, [a,b], [int(a[j::n] < b[j::n]) for j in range(n)], rows=n)
        a[0] = MASK
        check(gpu, "bit_count", r, [a], [v.bit_count() for v in a], rows=n)


def runtime_resident(gpu, rng):
    """Exercise the async path with one metadata upload and two submissions."""
    with gpu.context():
        _resident_calls(gpu)


def _resident_calls(gpu):
    r = Ring(8, (17, 97))
    a = [3]+[0]*7
    b = [5]+[0]*7
    x = pack(crt(a,r))
    y = pack(crt(b,r))
    cases = [
        (plan("matrix_mul", r, form="ntt"), [x,y], b"", pack(crt([15]+[0]*7,r)), 0),
        (plan("rns_centered_lift_mod", r, destination=Ring(8,(65537,))), [x], b"", pack(a), 0),
        (plan("gaussian_sample", r, sigma=1, words=1), [], bytes(64), None, 1),
    ]
    for draw, inputs, coins, expected, status in cases:
        size = sum(draw.input_bytes) + draw.coin_bytes + draw.output_bytes + draw.workspace_bytes
        gpu._reserve(size)
        ptr = DevicePtr()
        gpu.call("cuMemAllocAsync", ct.byref(ptr), SIZE(size), gpu.stream)
        try:
            base = ptr.value
            data = bytearray(b"".join(inputs) + coins)
            position = base
            views = []
            for chunk in inputs:
                views.append((position, len(chunk)))
                position += len(chunk)
            tape = (position, len(coins)) if coins else (0,0)
            out = (base+len(data), draw.output_bytes)
            work = (out[0]+out[1], draw.workspace_bytes)
            bound = draw.bind(views, out, work, coins=tape)
            rejects(lambda: draw.bind(views, (work[0], out[1]), work, coins=tape))
            rejects(lambda: draw.bind(views, (out[0]+1, out[1]), work, coins=tape))
            data.extend(b"\x5b"*(size-len(data)))
            offset = bound.metadata_address-base
            data[offset:offset+len(bound.metadata)] = bound.metadata
            gpu.staging[:size] = data
            gpu.call("cuMemcpyHtoDAsync_v2", ptr, gpu.host, SIZE(size), gpu.stream)
            before = gpu.readbacks
            gpu.enqueue(bound)
            gpu.enqueue(bound, stream=gpu.stream.value)
            assert gpu.readbacks == before
            gpu.call("cuMemcpyDtoHAsync_v2", gpu.host, ptr, SIZE(size), gpu.stream)
            gpu._readback()
            result = bytes(gpu.staging[:size])
            assert struct.unpack_from("<I", result, bound.status_address-base)[0] == status
            assert result[:out[0]-base] == data[:out[0]-base]
            assert result[offset:offset+len(bound.metadata)] == bound.metadata
            if expected is not None:
                assert result[out[0]-base:work[0]-base] == expected
        finally:
            gpu.call("cuMemFreeAsync", ptr, gpu.stream)


RUNTIME_TESTS = [runtime_matrix, runtime_ring, runtime_conversion, runtime_digits,
                 runtime_sampling, runtime_wide, runtime_invalid, runtime_resident]


def run():
    tests = RUNTIME_TESTS
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repeat", type=int, default=1, help="identical seeded round trips")
    parser.add_argument("--only", choices=[test.__name__ for test in tests],
                        help="run the same selected group in every round")
    parser.add_argument("--device", type=int, default=0, help="logical CUDA device ordinal")
    args = parser.parse_args()
    if args.only:
        tests = [test for test in tests if test.__name__ == args.only]
    if args.repeat <= 0:
        parser.error("--repeat must be positive")
    if not __debug__:
        parser.error("test assertions require Python without -O")
    print("command", *sys.orig_argv)
    for path in [ROOT / "catalog.json", ROOT / "gpu_driver.py", ROOT / "test_runtime_gpu.py",
                 ROOT / "check_gpu.py", ROOT / "gpu_runtime.py", ROOT / "generated/runtime.ptx"]:
        print(path.name, "sha256", digest(path.read_bytes()))
    for key in ["CUDA_VISIBLE_DEVICES", "CUDA_MODULE_LOADING", "CUDA_LAUNCH_BLOCKING"]:
        print(key, os.getenv(key, "<unset>"))
    for tool in ["ptxas", "nvcc"]:
        print(subprocess.check_output([tool, "--version"], text=True).strip().splitlines()[-2])
    gpu = Driver(device_id=args.device)
    failures = 0
    try:
        for repeat in range(1, args.repeat+1):
            rng = random.Random(181)
            failed = False
            for test in tests:
                before, submits, reads = gpu.count, gpu.submissions, gpu.readbacks
                try:
                    test(gpu, rng)
                except Exception:
                    traceback.print_exc()
                    print(f"round {repeat} {test.__name__} failed")
                    failed = True
                else:
                    print(f"round {repeat} {test.__name__} passed {gpu.count - before} kernels "
                          f"in {gpu.submissions - submits} submissions, {gpu.readbacks - reads} readbacks")
            failures += int(failed)
    finally:
        gpu.close()
    print(f"{args.repeat} repetitions, {failures} failed, {gpu.count} kernels, "
          f"{gpu.submissions} submissions, {gpu.readbacks} readbacks")
    return int(failures > 0)


if __name__ == "__main__":
    raise SystemExit(run())
