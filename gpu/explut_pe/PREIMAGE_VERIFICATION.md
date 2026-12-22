# ExpLUT preimage verification

The standalone sampler implements the statistical branch of the trapdoor
construction in ePrint 2026/2539, Lemma 4 and §6.1. The preimage equation
and rounded LDL algorithm are proved in Lean. The one-row TV bounds
use proved scalar estimates. The comparison to the ideal law still
requires a spectral hypothesis and perturbation stability.

## Lean

`AdvancedEncryption/PE/ExpLUT/Practical.lean` re-exports these modules
from its sibling `Practical/` directory.

| Module | Exported theorems | Main results |
| --- | ---: | --- |
| FixedPoint | 40 | Limb identities, overflow predicates, restoring division, integer square-root search and truncation bounds |
| LDL | 12 | `elimination`, `certified`, `trapdoor`, `eventually_ready` and unit lower triangularity |
| IntegerLDL | 4 | Executable integer recurrence, equality with decoded elimination and positive raw pivots |
| CDT | 22 | Uniform-word lookup, normalization, Gaussian tails, shifted rounding, binary search and weight error |
| BlockCDT | 5 | Dyadic block rejection, exact cap failure probability and finite TV sum |
| PreimageSampling | 27 | CRT transcript reconstruction, one-row PMF and multi-row equations, sequential GPV error and statistical transfer |
| SpectralSampler | 4 | Canonical embedding, offline factors, joint perturbation centers, setup bound and transfer |
| BlockSampler | 11 | Integer mass construction, composition with abort, exact successful outputs, TV, failure and adaptive bounds |
| ConcreteRange | 15 | Table, gadget, syndrome and lift ranges |
| ConcreteSpectral | 12 | Roots, direct transforms, scalar errors, profile margins, factor range and Gram residual |
| Butterfly | 3 | Error and range along radix-two evaluation trees |
| SchurRange | 2 | Rounded rank-one products and every Schur subtraction prefix |
| ConcreteTV | 19 | Generated-table abort, adaptive discrepancy, one-row TV and failure budgets |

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

## Numerical results

| One-row quantity | smallNoisy | calendar |
| --- | ---: | ---: |
| Independent and adaptive scalar calls | 5,040 | 20,316,160 |
| Sufficient decoded spectral norm upper bound | 340 | 21,000 |
| Certified margin γ under that hypothesis | 10¹⁰ | 10¹⁵ |
| Abort upper bound for all trial rejection rates ≤ 1/2 | 2⁻¹¹⁵ | 2⁻¹⁰³ |
| Generated-table abort before the key cutoff | 2⁻²¹⁰ | 2⁻¹⁹⁸ |
| Conditional TV and additive excess event probability | 2⁻³⁵ | 2⁻²³ |

`ConcreteSpectral.small_margin` and `calendar_margin` use 64 fractional
bits, the profile output width, r = trapdoorStdDev and g = (βG + 1) r.
The norm hypothesis applies to each decoded spectral block. The root
generation bound is 10⁻⁹ in complex norm through 14 half-angle steps,
16,384 powers and exact quadrant rotations. The direct evaluation lemmas
take the corresponding pointwise root error as input. `exact_model`
combines the decoded LDL guarantee with direct embedding and scalar
errors relative to the chosen exact model. `factor_range` bounds stored
raw pivots, decoded L and scaled columns for a nearby Hermitian assembly.
`SchurRange.block_safe` uses the same assembly certificate, spectral
margin, γ ≥ 10¹⁰, base ≤ 1.62 × 10¹⁷, and at most 265 rows. The two
diagonal energies in the reconstructed LDL product bound the sum of
absolute rank-one contributions to each entry. This controls intermediate
products and every prefix of the rounded subtractions below 2⁶⁴ in
decoded magnitude. It does not establish refinement of the CUDA loops.

`Butterfly.propagation` bounds the error by d M (2.01)ᵈ / 10⁹ for a tree
of depth d, decoded input norm at most M ≥ 1 and twiddle norm error at
most 10⁻⁹. Depth ≤ 16 and M ≤ 2⁴⁷ give a Q64.64 magnitude bound on the
products and outputs. This covers the depth of a twist and 15 stages.
The input bound still needs to be established for every inverse transform.
The direct evaluation proof and the tree proof have different rounding sites.

`ConcreteRange` bounds the table total below 2⁷², the unshifted rank
numerator below 2¹³⁶ and the acceptance product below 2¹²⁸. Successful
shifted draws under the input guards have magnitude below 2⁶¹. White
integers have magnitude at most 24 × 2⁴⁸. Narrow draws have error at most
98 in the rational center units including truncation. Given the matching
conditional center equations and these errors, the two radix recurrences
bound digit magnitudes by 2²⁰. For trapdoor coefficients and digits bounded
by 2²⁰ every signed convolution prefix added to a perturbation of magnitude
below 2⁶¹ fits signed 64 bits. The bottom lift and the unsigned modular
accumulator have separate bounds.

`ConcreteTV.generated_rates` proves that the generated rounding and
gadget tables have unit step for both profiles. Only the white grid can
reject. `WhiteGrid.rejection` proves the one-trial grid rejection
probability at most 3/10 in Lean. `GeneratedAbort` specializes
`generated_abort` to the initialized profiles and covers all anchors
before the norm cutoff.
The independent integer calculation in `preimage_tables.py` verifies the
last inequality for the generated factors. It counts word ranks by exact
ceiling differences, partitions each of 48 blocks into 64 equal intervals,
and lower-bounds each point mass by considering every possible prefix of
the raw exponent above bit 55 with all 56 low bits set. Every extra
factor weakly decreases the iterated integer product. The acceptance
comparison gives a lower bound on successful coin words. At least
4447907386899231038293228809618497869873577931708102082560 of 2¹⁹²
triples succeed. The host checks the same cumulative total. The Lean
argument does not depend on the Python computation.

`smallNoisy_tv`, `calendar_tv` and the corresponding failure theorems
compare a single column including abort to the ideal conditional law.
The status of their hypotheses is as follows.

* `Surrogate` uses a 128-bit comparison CDT, grid 48, radii 24 × 2⁴⁸,
  128 and 512 for seed, rounding and digit sampling, and tail index 64.
  The implemented sampler still uses 64-bit words.
* `Trials` requires rejection at most 1/2 and successful subprobability
  excess at most 2⁻⁵⁰ per trial against each comparison law, uniformly
  over adaptive centers. The retry multiplier is at most two.
  `ScalarChecks` proves these obligations for all three profiles.
* `GadgetChecks` proves pointwise projected gadget density, syndrome
  masses around q⁻ⁿ and the GPV comparison for every input.
  `ConvolutionChecks` supplies the pointwise lower and upper bounds for
  the projected integer Gaussian under the real operator inequality
  2g ‖Aᵀy‖² ≤ b ‖y‖², where g and b are gadget and output variances
  and A stacks the trapdoor over the identity. The analytic bridge
  still needs 2⁻⁴⁸ perturbation stability for that same projected law.
  `Reference` includes an inadmissible trapdoor, so success of Setup
  alone cannot justify a universal positive covariance assumption.

## Reproduction

Run from the repository root with the pinned mxx revision available locally.

```sh
lake build
(cd AdvancedEncryption && lake build)
make -C gpu/explut_pe ARCH=sm_89 test cuda preimage-test preimage-cuda preimage-ptx
export MXX_ROOT=/home/sora/codes/mxx
python3 gpu/explut_pe/profiles.py
cd gpu/explut_pe
OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 ./run.sh cpu small run
CUDA_ARCH=89 ./run.sh cuda date check
rustc --edition 2024 --test -D warnings driver/fixed.rs -o /tmp/calendar-rust-fixed
/tmp/calendar-rust-fixed
./run.sh fixed small check
./run.sh fixed small run
./run.sh fixed calendar check
/usr/bin/time -v ./run.sh fixed calendar run
# With a visible CUDA device
make ARCH=sm_89 preimage-gpu-test
ARCH=sm_89 ./run.sh fixed-cuda calendar run
```

For the 51 new public theorems run from `AdvancedEncryption/`.

```sh
{
  echo 'import PE.ExpLUT.Practical'
  for m in Butterfly ConcreteRange ConcreteSpectral ConcreteTV SchurRange
  do
    awk -v m="$m" '/^(theorem|lemma) / {print "#print axioms AdvancedEncryption.ExpLUT.Practical." m "." $2}' "PE/ExpLUT/Practical/$m.lean"
  done
} > /tmp/calendar-final-axioms.lean
lake env lean /tmp/calendar-final-axioms.lean
```

## Validation and limits

* Both builds passed with 19,890 and 10,691 jobs. All 51 new public
  theorem checks reported subsets of `propext`, `Classical.choice` and
  `Quot.sound`. The five modules contain no proof placeholders, native
  decision shortcuts or new axioms. The eight earlier modules account
  for another 125 public theorems.
* The host tests passed 1,024 integer arithmetic vectors, two 100,000-draw
  moment checks, 80 dense fixture trials, both FFT checks and distinct
  factor slots. The small complex fixture had a maximum component
  residual of 15 Q64.64 ulps. CUDA 13.1.80 compiled for sm_89. The PTX
  audit covered 11 entry points and reported zero f32/f64 and forbidden
  carry-chain instructions. No CUDA device was visible. The Rust CUDA
  check propagated the allocation failure and device execution remains
  unverified.
* The Rust layout test, both pinned profile comparisons, the mxx CUDA date layout check and both payload
  bits on the small mxx CPU round trip passed. The fixed host modes
  checked both profiles and sampled structured one-row preimages.
  The full calendar draw checked all 491,520 target residues. The timed
  run took 313.01 seconds with 548,152 KiB maximum RSS before the extra
  distinct-slot and grid-total assertions were added. These are host
  measurements for the structured fixture.
* The spectral API accepts distinct dense matrices in tiles. The full
  calendar run uses a constant sparse trapdoor with factor reuse. The
  launcher does not replace mxx key generation. Random dense calendar
  setup, full-schedule GPV refinement, whole-sampler
  overflow safety, executable FFT wiring, tape sufficiency, compiler
  refinement and timing leakage remain outside the proofs.
* See [full protocol verification](EQUIVALENCE_VERIFICATION.md) for the
  later dense device run, recursive theorem audit, key equation and
  remaining device obligations. The table, gadget and convolution
  results above do not imply an unconditional PE failure rate.
