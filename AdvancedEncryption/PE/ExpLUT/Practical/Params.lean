module

public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Nat.Prime.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Algebra.Group.Nat.Defs

/-!
# Compact ExpLUT parameter records

Conventions follow mxx 1ddf8d93, crates/pe/src/{params,budget,noise}.rs.
Widths are sampler standard deviations. Multiply by √(2π) for manuscript widths.
The evaluation basis is q, the auxiliary basis p and the publication modulus Q = pq.
-/

public section

namespace AdvancedEncryption.ExpLUT.Practical

structure Params where
  n : ℕ
  qPrimes : List ℕ
  pPrimes : List ℕ
  crtBits : ℕ
  baseBits : ℕ
  betaG : ℕ
  tau : ℕ
  ell : ℕ
  alphabet : ℕ
  w : ℕ
  tMax : ℕ
  B : ℕ
  r : ℕ
  W : ℕ
  mBar : ℕ
  mc : ℕ
  sigmaT : ℚ
  sigma : ℚ
  sigmaChi : ℚ
  sigmaFl : ℚ
  errorCutoff : ℕ
  keyCutoff : ℕ

namespace Params

variable (a : Params)

def q : ℕ := a.qPrimes.prod
def p : ℕ := a.pPrimes.prod
def Q : ℕ := a.p * a.q
def mB : ℕ := a.mBar + a.tau
def digitsPerLimb : ℕ := (a.crtBits + a.baseBits - 1) / a.baseBits
def levels : ℕ := 2 * a.tMax + 2
def generator : ℕ := 1 + (2 * a.n) / a.W

/-- The nonzero single-digit exponents of the radix tree. -/
def switchingExponents : List ℕ :=
  (List.range a.r).flatMap fun j =>
    (List.range (a.B - 1)).map fun d => (d + 1) * a.B ^ j

def helperExponents : List ℕ :=
  (a.switchingExponents ++ a.switchingExponents.map (fun e => a.W - e)).eraseDups

/-- Ascending automorphism indices as in rns_bgg/setup.rs. -/
def helperIndices : List ℕ :=
  (a.helperExponents.map fun e => a.generator ^ e % (2 * a.n)).mergeSort

/-- A compact key includes all decompressed anchor columns and the identity block. -/
def keyLength : ℕ :=
  a.W * (a.mB + a.mc * a.tau + 1 + a.helperIndices.length * (2 * a.tau)) + 2 * a.tau

/-- The maximum prime width is declared for q. Extension primes can have fewer bits. -/
def BasisOK : Prop :=
  a.qPrimes ≠ [] ∧ a.pPrimes.length = a.qPrimes.length ∧
  (a.qPrimes ++ a.pPrimes).Nodup ∧
  2 ≤ a.crtBits ∧ a.crtBits ≤ 60 ∧
  (∃ l ∈ a.qPrimes, 2 ^ (a.crtBits - 1) ≤ l) ∧
  ∀ l ∈ a.qPrimes ++ a.pPrimes, Nat.Prime l ∧ l < 2 ^ a.crtBits ∧ l % (2 * a.n) = 1

/-- Algebraic and layout constraints only. A noiseless functional fixture is allowed.
No correctness bound, estimator output, or security claim follows from this predicate. -/
def AlgOK : Prop :=
  (∃ k : ℕ, a.n = 2 ^ k) ∧ a.BasisOK ∧
  0 < a.baseBits ∧ a.baseBits < 32 ∧ a.betaG = 2 ^ a.baseBits ∧
  a.tau = a.qPrimes.length * a.digitsPerLimb ∧
  0 < a.ell ∧ 0 < a.tMax ∧ 0 < a.w ∧ 0 < a.alphabet ∧
  2 ≤ a.B ∧ 0 < a.r ∧ a.W = a.B ^ a.r ∧ a.W = a.w * a.alphabet ∧
  2 * a.W ∣ a.n ∧
  0 < a.mc ∧ a.mc ≤ a.mBar ∧
  0 < a.sigmaT ∧ 0 < a.sigma ∧ 0 ≤ a.sigmaChi ∧ 0 ≤ a.sigmaFl ∧
  (a.sigmaChi = 0 ↔ a.errorCutoff = 0) ∧ 2 * a.errorCutoff < a.q ∧
  0 < a.keyCutoff ∧ 2 * a.keyCutoff < a.q ∧
  (a.keyCutoff : ℚ) ≤ 13 * a.sigma / 2 ∧ 13 * a.sigma / 2 < (a.keyCutoff : ℚ) + 1

end Params

/-- Exact decimal expansion of the binary64 input 4.578. -/
def trapdoorStdDev : ℚ := 457800000000000029132252166164107620716094970703125 / 10 ^ 50

/- Prime order follows ir-core/src/ring.rs generate_crt_basis at double depth.
The key widths are BigDecimal 0.4.10 outputs of the statistical branch of
backends/src/sampler/bounds.rs minimum_preimage_sigma, using the spectral estimate
σT √n (√mBar + √tau + √ln(512 n)) and rounding the variance to 100 digits. -/

/-- §7.1 date class, mxx crates/pe/lean/average-w256-n32768-crt15x24-compact.
The two prime products match PeSetup.Q and PeSetup.P in that export. -/
def calendar : Params where
  n := 32768
  qPrimes := [16580609, 16515073, 16384001, 16121857, 14942209, 14155777, 13631489,
    13565953, 13238273, 12451841, 11599873, 11468801, 11272193, 10223617, 10027009]
  pPrimes := [9502721, 8716289, 8650753, 8519681, 8257537, 7667713, 7340033, 6946817,
    6750209, 6684673, 5767169, 5308417, 3735553, 3604481, 2752513]
  crtBits := 24
  baseBits := 12
  betaG := 4096
  tau := 30
  ell := 2
  alphabet := 32
  w := 8
  tMax := 2
  B := 16
  r := 2
  W := 256
  mBar := 265
  mc := 1
  sigmaT := trapdoorStdDev
  sigma :=
    4015560457125778034655391526853672702806300708412577324947823323076068617583238592624523185196062234 /
    10 ^ 91
  sigmaChi := 319 / 100
  sigmaFl := 319 / 100
  errorCutoff := 31
  keyCutoff := 2610114297

/-- pe/src/test_support.rs parameters(PeClass::new(2,2,2,2)) with radix 2 and
compact encodings enabled. The fixture deliberately bypasses StatisticalBudget. -/
def small : Params where
  n := 16
  qPrimes := [1073741441, 1073740609, 1073739937, 1073739649]
  pPrimes := [1073739617, 1073739361, 1073739169, 1073739041]
  crtBits := 30
  baseBits := 10
  betaG := 1024
  tau := 12
  ell := 2
  alphabet := 2
  w := 2
  tMax := 2
  B := 2
  r := 2
  W := 4
  mBar := 24
  mc := 1
  sigmaT := trapdoorStdDev
  sigma :=
    9765759939380260861425054647315572211852555850855615475930541014779852935892917838390831553018298975 /
    10 ^ 94
  sigmaChi := 0
  sigmaFl := 0
  errorCutoff := 0
  keyCutoff := 6347743

/-- The noisy small round trip in gpu/explut_pe. Depth seven is the first
accepted by the mxx average-case noise check with failure exponent 128. -/
def smallNoisy : Params :=
  { small with
    qPrimes := [1073741441, 1073740609, 1073739937, 1073739649, 1073739617, 1073739361, 1073739169]
    pPrimes := [1073739041, 1073738977, 1073738753, 1073738273, 1073737537, 1073737409, 1073737057]
    tau := 21
    mBar := 126
    sigma :=
      1616260746271519504355362952664478052876582507996786099690726559827253215517677838037899503705335743 /
      10 ^ 93
    sigmaChi := 319 / 100
    sigmaFl := 319 / 100
    errorCutoff := 27
    keyCutoff := 10505694 }

end AdvancedEncryption.ExpLUT.Practical
