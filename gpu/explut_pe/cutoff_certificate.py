"""Bound cutoff aborts for padded, independent fair tapes in FiniteCore.

The CDT retries only after a rejected triple. An accepted out-of-range
integer aborts the stage immediately. The reported intervals include both
events. They describe extensionDraw and the fresh-error draws, excluding
all anchor sampling, spectral arithmetic and ternary sampling. Extension
rows additionally give the failure probability of five complete candidates
per slot, as used by the optional calendar Engine::runIndexedFive entry.
"""
from fractions import Fraction
from functools import lru_cache
import json
from math import isqrt
import re

from gaussian_certificate import PROFILES, U, check_factors, generator, require, weight
from profiles import read_lean

SCALE = 1 << 192


def ceil_div(a, b):
    return -(-a // b)


def power(x, n, upper):
    """Directed dyadic powering, including x=0 and n=0."""
    require(0 <= x <= 1 and n >= 0, "probability")
    bias = SCALE - 1 if upper else 0
    b = (x.numerator * SCALE + (x.denominator - 1 if upper else 0)) // x.denominator
    a = SCALE
    while n:
        if n & 1:
            a = (a * b + bias) // SCALE
        b = (b * b + bias) // SCALE
        n >>= 1
    return Fraction(a, SCALE)


def masses(raw, cutoff, factors, precision=10):
    """Inclusive triple-count bounds for accepted magnitudes <= and > cutoff."""
    whole = raw // U
    require(1 <= whole < 2**54 and cutoff >= 0, "invalid CDT inputs")
    require(len(factors) == 70 and all(0 <= f < U for f in factors), "factor bounds")
    step = 1 if whole < 8 else 1 << (whole.bit_length() - 1)
    half = 12 * (whole + 1) if step == 1 else 24
    # Negative and positive bins start at 0, 1, step, step+1, ... .
    starts = [i * step + side for i in range(half) for side in (0, 1)]
    envelopes = [weight(d * U, raw, factors) for d in starts]
    total = sum(envelopes)
    require(total > 0, "zero table")
    inv = U**2 // raw
    require(0 <= precision <= 16, "precision")
    shift = 64 - precision
    floor = U - 1
    for f in factors[:shift]:
        floor = floor * f // U

    @lru_cache(maxsize=1024)
    def interval(prefix):
        # Earlier low-bit multiplications only decrease the mass. All later
        # fixed multiplications are monotone in their input even with floors.
        lo, hi = floor, U - 1
        while prefix:
            bit = prefix & -prefix
            f = factors[shift + bit.bit_length() - 1]
            lo, hi = lo * f // U, hi * f // U
            prefix -= bit
        return lo, hi

    inside, outside = [0, 0], [0, 0]
    cumulative = previous = 0
    for start, envelope in zip(starts, envelopes):
        cumulative += envelope
        cut = ceil_div(cumulative * U, total)
        ranks, previous = cut - previous, cut
        if not ranks:
            continue
        if step == 1:
            counts = inside if start <= cutoff else outside
            for i in (0, 1):
                counts[i] += ranks * U**2
            continue
        d = start
        stop = min(start + step, ceil_div(10 * U, inv))
        while d < stop:
            # prefix = floor((d * inv)^2 / 2^(65+shift)). Split at
            # the exact first integer with a different exponent prefix.
            prefix = (d * inv)**2 >> (65 + shift)
            end = min(stop, 1 + isqrt(((prefix + 1) << (65 + shift)) - 1) // inv)
            require(end > d, "empty exponent interval")
            accepted = max(0, min(end, cutoff + 1) - d)
            for i, mass in enumerate(interval(prefix)):
                coins = min(U, ceil_div(U * mass, envelope))
                count = ranks * (U // step) * coins
                inside[i] += accepted * count
                outside[i] += (end - d - accepted) * count
            d = end
    require(previous == U and 0 < inside[0] + outside[0]
            <= inside[1] + outside[1] <= U**3, "triple counts")
    return inside, outside


def failure_bounds(inside, outside, count, trials=128, candidates=1):
    """First-accept law, followed by a product across independent slots."""
    require(trials > 0 and count >= 0 and candidates > 0, "counts")
    require(0 <= inside[0] <= inside[1] and 0 <= outside[0] <= outside[1]
            and 0 < inside[0] + outside[0] and inside[1] + outside[1] <= U**3,
            "invalid acceptance interval")
    one, all_slots = [], []
    for upper in (False, True):
        # f = q + (1-q)r^trials increases in both arguments. q is the
        # conditional outside fraction, r the single-trial rejection rate.
        tail, good = outside[upper], inside[not upper]
        q = Fraction(tail, tail + good)
        r = 1 - Fraction(inside[not upper] + outside[not upper], U**3)
        f = (q + (1 - q) * power(r, trials, upper)) ** candidates
        one.append(f)
        all_slots.append(1 - power(1 - f, count, not upper))
    return one, all_slots


def bounds(raw, cutoff, count, factors, extension=False):
    inside, outside = masses(raw, cutoff, factors)
    one, batch = failure_bounds(inside, outside, count)

    def scaled(pair):
        return [int(pair[0] * SCALE), ceil_div(pair[1].numerator * SCALE, pair[1].denominator)]

    row = dict(raw_sigma=raw, cutoff=cutoff, calls=count, inside_triples=inside,
               outside_triples=outside, one_q192=scaled(one), batch_q192=scaled(batch))
    if extension:
        five, batch_five = failure_bounds(inside, outside, count, candidates=5)
        row.update(five_q192=scaled(five), batch_five_q192=scaled(batch_five))
        require(row["batch_five_q192"][1] < SCALE >> 128, "five-candidate bound")
    return row


def certificate():
    header = generator()
    factors = check_factors(header)
    result = {}
    for name, row in zip(PROFILES, read_lean(), strict=True):
        n, tau, mb, helpers, length, num, den, key_cut, error_cut = row[:9]
        radix, width, ell, rounds, chi_n, chi_d = (row[i] for i in (10, 11, 14, 18, 20, 21))
        source = "small" if name == "smallNoisy" else name
        pair = re.search(rf" {source}_s = {{(\d+)ULL,(\d+)ULL}};", header)
        raw = num * U // den
        require((int(pair[1]) * U + int(pair[2])) == raw, "generated key width")
        ext = (length - width * mb) * n
        result[name] = {"extension": bounds(raw, key_cut, ext, factors, extension=True)}
        if chi_n:
            companions = (ell + (radix - 1) * rounds) * 4 * tau**2
            errors = (mb + 1 + (1 + helpers + ell) * 2 * tau + companions) * n
            result[name]["fresh"] = bounds(chi_n * U // chi_d, error_cut, errors, factors)
    return result


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
