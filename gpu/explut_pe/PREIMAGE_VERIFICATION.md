# ExpLUT preimage verification

The standalone sampler implements the statistical branch of the trapdoor
construction in ePrint 2026/2539, Lemma 4 and §6.1. The preimage equation
and rounded LDL algorithm are proved in Lean. The distributional result
is a conditional transfer theorem. A negligible distance for a concrete
profile remains open.

## Lean

`AdvancedEncryption/PE/ExpLUT/Practical.lean` re-exports these modules
from its sibling `Practical/` directory.

| New module | Exported theorems | Main results |
| --- | ---: | --- |
| FixedPoint | 40 | Limb identities, overflow predicates, restoring division, integer square-root search and truncation bounds |
| LDL | 12 | `elimination`, `certified`, `trapdoor`, `eventually_ready` and unit lower triangularity |
| IntegerLDL | 4 | Executable integer recurrence, equality with decoded elimination and positive raw pivots |
| CDT | 22 | Uniform-word lookup, normalization, Gaussian tails, shifted rounding, binary search and weight error |
| BlockCDT | 5 | Dyadic block rejection, exact cap failure probability and finite TV sum |
| PreimageSampling | 27 | CRT transcript reconstruction, one-row PMF and multi-row equations, sequential GPV error and statistical transfer |
| SpectralSampler | 4 | Canonical embedding, offline factors, joint perturbation centers, setup bound and transfer |
| BlockSampler | 11 | Integer mass construction, composition with abort, exact successful outputs, TV, failure and adaptive bounds |

For a spectral block of size m with k trapdoor columns, let u = 2⁻ᶠ,
b = s² − r², g = γ/2, B = b + g and K = 2B/g + 2. The input values are
decoded spectral coefficients. Assume α ≥ 0, γ > 0 and an adjoint norm
bound s₁ with b − αs₁² ≥ γ. The following quantities bound the errors.

* Assembly contributes a = (2 + 4kα)u per entry.
* Each elimination contributes e = (2B + 4 + 2K)u per entry.
* Each rounded root and column scaling contributes
  t = (2 + K)u(2K√B + 2 + K) to a rank-one product entry.

If ma + m²e ≤ g, every pivot is at least g. The Frobenius error of LDL*
is at most m(a + me). After square roots and rounded column scaling it is
at most m(a + m(e + t)). The induction proves a nearby rank-one split
at each column and propagates both quadratic-form bounds. It never
requires a residual test of a proposed answer.

For the canonical shifted CDT the TV bound is
(2c + 1)/2ᵏ + 6·4⁻ᴹ for k random bits, lattice width w ≥ 1 and c ≥ w√M.
The wide implementation uses a different table. `CDT.Block.tv_iff`
computes its exact distance from any reference PMF by summing over the
finite output image of one triple of words and including abort. With
one-trial rejection probability ρ the cap costs ρ¹²⁸ in abort mass.
`BlockSampler.transfer` adds the seed, rounding and conditional gadget
table discrepancies to the canonical sampler budget. The target is the
product Gaussian reduced modulo q and conditioned on the target fiber.

## Verification run

* Root `lake build` passed with 19,890 jobs. The AdvancedEncryption
  build passed with 10,681 jobs. All 125 explicit exported theorems
  passed `#print axioms` with only `propext`, `Classical.choice` and
  `Quot.sound`. No proof placeholders or native decision shortcuts were used.
* `fixed_point.cuh`, `ldl.cuh`, `cdt.cuh` and `preimage.cuh` implement
  the reference sampler. `preimage_tables.py` generates the factors and
  test vectors. `preimage_check.cu`, `audit_preimage.py`, `Makefile` and
  `README.md` provide tests, build targets and usage instructions.
* The host suite passed 1,024 arithmetic vectors, the transform round trip,
  two 100,000-draw CDT moment checks and 80 RNS gadget and preimage trials.
  The maximum measured LDL or scaled-factor component error was 15 Q64.64
  ulps. An independent comparison of all raw D, L and scaled L entries
  for the 3-by-3 complex fixture matched the executable Lean recurrence.
* CUDA 13.1.80 compiled both kernels for sm_89. The generated PTX contained
  zero f32/f64 or forbidden carry-chain instructions. One complete GPU draw
  matched host p, z and x. `git diff --check` passed.

## Scope

The statistical theorems require perturbation stability, a bound for GPV
relative to ideal gadget coset sampling, and Gaussian convolution and
syndrome mass estimates. The numerical table discrepancies have not been
evaluated for a deployment profile. The spectral residual starts from
decoded inputs. Root generation, the white grid, scalar parameters and
embedding error relative to the continuous model still need analysis.
The integer refinement assumes enough range. There is no proof of CUDA
compilation, whole-sampler overflow safety, tape sufficiency or the
absence of timing leakage. The GPU reference targets small instances and
is separate from the Rust driver. Calendar dimensions exceed its indexing
limit. No registry changes, commits or pushes were made.
