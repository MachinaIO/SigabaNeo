"""Exact rational certificates for Practical/Comparison.lean. See GAUSSIAN_CERTIFICATE.md."""
import ast
from dataclasses import dataclass
from fractions import Fraction as F
from hashlib import sha256
import json
from math import ceil, isqrt
from pathlib import Path
import re
import subprocess
import sys

HERE = Path(__file__).resolve().parent
LEAN = HERE.parents[1] / "AdvancedEncryption/PE/ExpLUT/Practical"
U = 1 << 64
GRID = 1 << 48
EPS = F(1, 1 << 160)
TARGET = F(1, 1 << 50) - F(1, 1 << 72)
PROFILES = ("small", "smallNoisy", "calendar")
# The two reviewed profile families use the same scalar widths. The newer
# family adds the GaussianChecks structure and changes the reference joint
# law. Neither reference perturbation enters the scalar calculation.
REVIEWED = {
    False: "42a1a7e958d109e7cc9f1c8d900cf24dc9fc84de57754abf476caf48369b42e8",
    True: "58ec07e18640af920990dceb168b03c10d9bebded4b272520737457d0057eb3c",
}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def definition_hash():
    # Pin the manually translated definitions. Ignore unrelated proofs and whitespace.
    checks = "structure GaussianChecks" in (LEAN / "Comparison.lean").read_text()
    names = {
        "Comparison": "density gaussianUpper" + (" GaussianChecks" if checks else ""),
        "BlockSampler": ("unit weight shift half bin table gadgetSigma seedParams "
                         "roundParams digitParams generated"),
        "BlockMass": "bins cut point threshold multiplicity triples atom positions capped",
        "PreimageSampling": "normSq width center liftValue",
        "PracticalProfiles": "std lattice gadget profile smallProfile noisyProfile calendarProfile",
        "FixedPoint": "sqrtRaw",
        "Params": "digitsPerLimb",
    }
    digest = sha256()
    for file, keys in names.items():
        text = (LEAN / (file + ".lean")).read_text()
        for key in keys.split():
            parts = re.findall(r"^(?:private )?(?:def|structure) " + key + r"\b.*?(?=\n\n)",
                               text, re.M | re.S)
            require(len(parts) == 1, (file, key))
            digest.update((" ".join(parts[0].split()) + "\n").encode())
    require(digest.hexdigest() == REVIEWED[checks],
            "Lean definitions changed, review the translation")
    return digest.hexdigest()


def generator():
    return subprocess.run([sys.executable, "preimage_tables.py"], cwd=HERE, check=True,
                          capture_output=True, text=True).stdout


def check_factors(header):
    lean = (LEAN / "PracticalTables.lean").read_text().split("def factors : Factors := ![")[1]
    factors = [int(x, 16) for x in re.findall(r"0x\w+", lean.split("]")[0])]
    words = header.split("U weights[] = {")[1].split("};")[0]
    require(factors == [int(s.strip().removesuffix("ULL"), 16) for s in words.split(",")]
            and len(factors) == 70, "factor word mismatch")
    # Consecutive alternating Taylor sums enclose exp(-x) on [0,1].
    # For bits above 64 raise the enclosure at 1 to an integer power.
    for i, word in enumerate(factors):
        x = min(F(1 << i, U), F(1))
        term = upper = F(1)
        for k in range(1, 49):
            term *= -x / k
            upper += term
        lower = upper - term * x / 49
        power = 1 << max(i - 64, 0)
        require(0 <= word <= lower**power * U <= upper**power * U < word + 1 <= U,
                ("factor floor", i))
    require(upper < F(3, 8) and F(3, 8)**50 < F(1, U)
            and F(3, 8)**72 < F(1, 1 << 100), "exponential tails")
    return factors


@dataclass(frozen=True)
class Width:
    name: str
    raw: int                # actual Q64.64 standard deviation
    variance: F             # exact ideal s^2/(2*pi)
    n: int                  # coefficient multiplicity

    def shape(self):
        whole = self.raw // U
        require(1 <= whole < 8 or self.name == "grid" and self.raw == GRID*U, self)
        return (24, GRID) if whole >= 8 else (12*(whole+1), 1)


def widths(profile, header):
    params = (LEAN / "Params.lean").read_text()
    num, digits = re.search(r"trapdoorStdDev : ℚ := (\d+) / 10 \^ (\d+)", params).groups()
    r = F(int(num), 10**int(digits))
    require(r == F(5154369773525533, 1 << 50), "binary64 trapdoor width")
    source = profile
    if profile == "smallNoisy":
        updates = params.split("def smallNoisy : Params :=")[1].split("}")[0]
        require(" ".join(updates.split()) == "{ small with sigmaChi := 319 / 100, "
                "sigmaFl := 319 / 100, errorCutoff := 27", "noisy inheritance")
        for suffix in ("q", "r", "g"):
            require(f"auto &smallNoisy_{suffix} = small_{suffix};" in header, suffix)
        source = "small"
    body = params.split(f"def {source} : Params where")[1].split("def ")[0]

    def field(key):
        return int(re.search(rf"^  {key} := (\d+)$", body, re.M)[1])

    primes = ast.literal_eval(re.search(r"qPrimes := (\[[^\]]+\])", body)[1])
    words = re.search(rf" {source}_q\[\] = {{([^}}]+)}};", header)[1]
    require(primes == list(map(int, words.split(","))), "ordered Q basis")
    n, base, bits = field("n"), field("betaG"), field("baseBits")
    d = (field("crtBits") + bits - 1)//bits
    require(base == 1 << bits and field("tau") == d*len(primes), "place count")
    require((n, base, d, len(primes)) == ((32768, 4096, 2, 15) if source == "calendar"
                                         else (16, 1024, 3, 7)), "profile mapping")
    g = (base + 1)*r
    for key, value in (("r", r), ("g", g)):
        pair = re.search(rf" {source}_{key} = {{(\d+)ULL,(\d+)ULL}};", header)
        require((int(pair[1]), int(pair[2])) == divmod(int(value*U), U), key)
    yield Width("grid", GRID*U, F(GRID**2), 1)
    yield Width("rounding", int(r*U), r*r, 1)
    norm = [sum(base**(2*k) for k in range(j+1)) for j in range(d)]
    root = [isqrt(v*U**2) for v in norm]
    s = int(g*U)
    for i, q in enumerate(primes):
        for j in range(d):
            # Keep both intermediate floors in sampleG and gadgetSigma.
            if j == 0:
                raw = s*root[-1]//U//q
                var = g*g*norm[-1]/q**2
            else:
                raw = (s*root[j-1]//U)*U//root[j]
                var = g*g*norm[j-1]/norm[j]
            yield Width(f"q[{i}]={q}/j={j}", raw, var, n)


def weight(distance_raw, raw, factors):
    t = distance_raw * (U**2 // raw) // U
    if t >= 10*U:
        return 0
    a = t*t // U // 2
    w = U-1
    for i, f in enumerate(factors):
        if (a >> i) & 1:
            w = w*f // U
    return w


def bins(width, center, factors):
    half, step = width.shape()
    frac = center % U
    return [weight(i*step*U + delta, width.raw, factors)
            for i in range(half) for delta in (frac, U-frac)]


def sqrt_interval(v):
    # Outward dyadic enclosure, exact on dyadic squares at this precision.
    scale = 1 << 160
    k = isqrt(int(v*scale**2))
    lo = F(k, scale)
    return lo, lo if lo*lo == v else F(k+1, scale)


def certify(width, factors):
    half, step = width.shape()
    length = half*step
    var = width.variance
    lo, hi = sqrt_interval(var)
    s_lower = sqrt_interval(6*var)[0]  # pi > 3
    require(s_lower >= 8 and length**2 >= 144*var, width.name)
    inv = U**2 // width.raw
    delta = F(ceil(U*max(abs(inv-U/lo), abs(inv-U/hi))), U)
    # Sum distances over the 2*length points is exactly length^2.
    # Word errors: initial 1, 70 factors and products, exponent 1, distance 1.
    mass_error = F(2*length*(1 + 2*len(factors) + 1 + 1), U) + delta*length**2/U
    if step == 1:
        total_bound = F(2*half)
        abort = F(0)
    else:
        require(width.name == "grid" and var == GRID**2 and inv == 1 << 16, width)
        total_bound = F(sum(bins(width, 0, factors)), U)
        abort = F(1, 2)**128
    rank_error = 2*length*total_bound/U
    coin_error = F(2*length if step > 1 else 0, U)
    tail = 2 * (1 + var/length) / (1 << 100)
    error = F(ceil((mass_error + rank_error + coin_error + tail)*U**2), U**2)
    accepted_lower = s_lower*(1-EPS) - error
    require(accepted_lower > 0, "positive normalization")
    if step > 1:
        require(2*accepted_lower >= step*total_bound, "grid acceptance >= 1/2")
    upper = error/s_lower + 2*EPS + abort
    bound = ceil(upper*U)
    require(F(bound, U) <= TARGET, (width.name, bound))
    return dict(table=width.name, coefficient_multiplicity=width.n,
                variance=str(var), raw=width.raw, reciprocal_raw=inv,
                reciprocal_error_upper_q64=ceil(delta*U),
                sigma_interval_q160=[int(x*(1 << 160)) for x in (lo, hi)],
                half=half, step=step, bin_total_upper_raw=int(total_bound*U),
                lattice_width_lower_q160=int(s_lower*(1 << 160)),
                l1_upper_q128=ceil(error*(1 << 128)), abort_upper=str(abort),
                gaussianUpper_q64=[0, bound])


def certificate():
    digest = definition_hash()
    header = generator()
    factors = check_factors(header)
    rows = {p: [certify(w, factors) for w in widths(p, header)] for p in PROFILES}
    return dict(definitions_sha256=digest, header_sha256=sha256(header.encode()).hexdigest(),
                factor_floors_verified=len(factors), target=str(TARGET), profiles=rows)


if __name__ == "__main__":
    print(json.dumps(certificate(), indent=2))
