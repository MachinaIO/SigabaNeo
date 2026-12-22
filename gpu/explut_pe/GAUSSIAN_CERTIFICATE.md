# Scalar Gaussian certificates

From this directory, with Python 3.10+ and a C++17 compiler for the tests, run

```sh
python3 -B gaussian_certificate.py > /tmp/gaussian.json
python3 -B cutoff_certificate.py > /tmp/cutoff.json
python3 -B -m unittest -v test_gaussian_certificate test_cutoff_certificate
make preimage-test
```

The first JSON gives inclusive endpoints for each scalar `gaussianUpper`
expression in `Comparison.lean`. The script recognizes the reviewed scalar
definitions both before and after the introduction of the `GaussianChecks`
structure. The reported definitions digest distinguishes the two. Neither
profile's reference perturbation enters this calculation.
Divide each field ending in `_qN` by 2^N. The target is
2^-50 − 2^-72. Use arbitrary precision integers to read the JSON.
All three rows below use the same grid and rounding bounds. Entries are
**upper endpoints multiplied by 2^64**, rounded up.

| Profile | Grid | Rounding | Maximum digit | Tower/place pairs | Events |
| --- | ---: | ---: | ---: | ---: | ---: |
| small | 2891 | 2938 | 3121 | 21 | 336 |
| smallNoisy | 2891 | 2938 | 3121 | 21 | 336 |
| calendar | 2891 | 2938 | 3920 | 30 | 983040 |

Events count all coefficients per GPV schedule. The maximum occurs at
calendar tower 13 (zero-based), prime 10223617, place 0.
These are uniform bounds, so the maximizing actual distance may differ.

## Mapping

Let U = 2^64. Raw widths are integer standard deviations scaled by U.
The ideal lattice width is s = √(2π) σ. The script stores σ² exactly.
It reads the ordered Q basis and trapdoor width r from Params.lean,
checks the generator's actual words and the smallNoisy aliases, and
pins reviewed Lean definition blocks by hash. The grid uses σ = 2^48
and center 0. Rounding uses r, the exact value of the binary64 input
4.578, for all three profiles. The preimage parameter named sigma in
Params.lean is a separate quantity.

For radix b, D places and N_j = Σ_{k=0}^j b^(2k), set g = (b+1)r,
S = floor(U g), R_j = floor(U √N_j). At place zero the ideal σ² is
g² N_{D−1}/q² and the raw width is floor(floor(S R_{D−1}/U)/q).
At place j > 0 the ideal σ² is g² N_{j−1}/N_j and the raw width is
floor(floor(S R_{j−1}/U) U/R_j). This preserves the order in
BlockSampler.gadgetSigma and preimage.cuh sampleG.

Both digitParams and GaussianChecks use the same GPV.center integer,
including truncation toward zero. At the lift it is trunc(−v U/q) for
the canonical limb residue v. At later places it is trunc(h b^j U/N_j)
for the residual h. The following argument allows **every integer** a
as a raw center for rounding and digits, including arbitrary prior
draws. In particular it includes all centers allowed by the host guard
|a| < 2^60 U. The proof concerns the scalar laws. The probe checks
sampleG on scheduled histories and cannot certify machine range safety
for arbitrary ideal inputs.

## Uniform enclosure

Write c = a/U, d = |z−c|, f(x) = exp(−x²/2), g_z = f(d/σ).
All arithmetic for the witnesses uses integers and rational intervals.

1. For actual raw width W let I = floor(U²/W). The script encloses
   σ by integer square root at 160 fractional bits and bounds
   |I−U/σ| by δ using both endpoints. Thus t = floor(d I)/U satisfies
   |t−d/σ| ≤ (1+dδ)/U. The derivative of f has magnitude at most one
   (its maximum on the positive half-line is at 1).
2. For t < 10 the exponent word is floor(U t²/2), below 2^70.
   For each of the 70 factors the degree 49 and 48 alternating Taylor
   sums enclose exp(−x) for x in [0,1]. For higher bits the enclosure
   at 1 is raised to the exact power of two. Both endpoints certify
   the same floor after scaling by U, matching PracticalTables.lean
   and preimage_tables.py. Starting at (U−1)/U costs 1/U. Each selected
   bit costs at most 2/U for its factor and the product floor, since
   multiplication by a number in [0,1] is nonexpansive. Exponent flooring
   costs at most 1/U by the derivative of exp(−x) on x ≥ 0. For t ≥ 10
   the discarded f(t) is ≤ exp(−50) < 1/U. Consequently the actual
   weight w_z divided by U differs from g_z by at most (143+dδ)/U.
3. Let m = 2^shift, L = half m. On opposite sides of floor(c), the
   two distances for offset k are k+{c} and k+1−{c}, for 0 ≤ k < L.
   These 2L positions are distinct and their distances sum to L².
   The trailing empty Lean bin has zero ranks. Outside the 2L positions
   both tails start at distance at least L ≥ 12σ. The first weight is
   at most exp(−72) < 2^-100. The ratio is ≤ exp(−L/σ²) ≤ 1/(1+L/σ²),
   giving total omitted mass ≤ 2(1+σ²/L) 2^-100.
4. Let T be the sum of bin start weights divided by U. Use T ≤ 2 half
   for narrow tables and the exact T = 64685874591157678614/U for the
   grid. For a bin with start weight e in units of U (so 0 ≤ e < 1)
   and R integer ranks, BlockMass.cut gives |T R/U−e| ≤ T/U by
   differencing two ceilings. Let p be the threshold divided by U.
   When m = 1, p = 1. Otherwise e p differs from min(e,w_z/U) by
   at most 1/U by the saturated ceiling, also when e = 0. The ideal
   start weight is at least g_z and the start distance is ≤ d. Thus
   the minimum differs from g_z by at most (143+dδ)/U even if the
   integer weights increase inside a bin.
5. Put A_z = m T atom(some z) = T (R/U) p on the 2L positions, zero
   elsewhere. This is the triple count in BlockMass.lean, with uniform
   offsets since m divides U. The preceding bounds give

       Σ_z |A_z − g_z| ≤ E
       E = (286 L + δ L² + 2 L (T_upper + [m > 1])) / U
           + 2 (1 + σ²/L) 2^-100

   E is rounded upward at 128 fractional bits. For the lattice width
   lower bound s₀ use √(6σ²) rounded down at 160 fractional bits.

## Normalization and retries

Let ε = 2^-160, G = Σ g_z and H = s(1+ε). The script checks s₀ ≥ 8.
By CDT.roundIdeal_apply, Smoothing.shifted and Smoothing.unit_covolume,
s(1−ε) ≤ G ≤ H. Thus B = Σ A_z ≥ s₀(1−ε)−E > 0. The grid certificate
checks that this lower bound is at least m T/2, so its 128-trial abort
probability is ≤ 2^-128. Narrow tables accept immediately.

Write P = Σ (A_z−g_z)₊ and N = Σ (g_z−A_z)₊. Both are ≤ E and
B−G = P−N. If B ≥ H then Σ (A_z/B−g_z/H)₊ ≤ P/H. If B < H the
same sum is ≤ (P+H−B)/H = (N+H−G)/H. In both cases it is bounded by
E/s₀ + 2ε. BlockMass.capped multiplies A_z/B by one minus the abort
probability. Adding the atom at none therefore gives

    gaussianUpper ≤ E/s₀ + 2ε + abort_upper.

This uses the exact density denominator and positive-part subtraction.
No smoothing or 128-bit CDT allowance is taken from the reserved 2^-72.
The script checks the final endpoint against the reduced target.

The Python certificate and its definition hashes are external checks.
The unit tests replay the dyadic inequalities, reject altered inputs
and compare 453 host tables, including every cumulative weight, through
`gaussian_probe.cpp`.

The [Lean proof](../../AdvancedEncryption/PE/ExpLUT/Practical/ScalarChecks.lean)
checks the generated tables independently. In `ConcreteTV` the three
theorems `small_checks`, `noisy_checks` and `calendar_checks` establish
`GaussianChecks` without numerical assumptions. The corresponding
`_trials` and `_finiteChecks` theorems apply to every preimage input.
The proof covers all 78 rows, the 70 factor floors, the fixed zero
grid center and all integer rounding and adaptive GPV centers. Its
comparison includes rejection and exhaustion after 128 triples.

[GadgetChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/GadgetChecks.lean)
also bounds every gadget syndrome mass between (1 ± 2^-50) q^(-n).
The exact-center sampler is within 3 × 2^-50 of the ideal conditional
law in total variation. The canonical CDT and reference samplers are
each within 2^-48. The estimates use all integer lifts modulo q.
Perturbation stability, convolution and agreement with device arithmetic
are separate obligations.

## Cutoff and retry audit

`cutoff_certificate.py` treats one draw as at most 128 triples of
independent uniform 64-bit words. The first accepted integer ends that
draw. A magnitude above the inclusive cutoff fails the draw immediately.
This distinction matters for the extension part of KeyGen. In the
original layout, the first failed draw aborts the operation.

For each bin, count rank words by differencing consecutive integer cuts
and offset words by their residue modulo the step. Split the offsets at
the sign-specific inclusive cutoff and at changes in the high bits of the
fixed-point exponent. On each resulting interval, skipping every low-bit
factor gives an upper bound and applying every low-bit factor gives a
lower bound. The fixed sequence of high-bit multiplications preserves
these inequalities because each multiply-and-floor is monotone. The
resulting thresholds count the accepted third words. These calculations
also include the tables with step one, where the third word is unused.

Let g and b denote the probabilities of acceptance within and outside
the cutoff on one triple. With q = b/(g+b) and r = 1−g−b, one complete
draw fails with probability f = q + (1−q) r^128. For N independent
coefficients and k independent complete candidates per coefficient, the
batch fails with probability 1−(1−f^k)^N. The script evaluates the
powers with directed rounding at 192 fractional bits. It records k=1
as `one_q192` and `batch_q192` and k=5 as `five_q192` and
`batch_five_q192`. The table rounds the batch intervals outwards.

| Draw | Coefficients | One candidate | Five candidates |
| --- | ---: | ---: | ---: |
| small and smallNoisy extension | 10,144 | [8.139, 8.156] × 10^-7 | [3.374, 3.408] × 10^-47 |
| calendar extension | 22,911,254,528 | [0.84093, 0.84151] | [7.621, 7.697] × 10^-41 |
| smallNoisy fresh error | 119,296 | [5.885, 5.886] × 10^-13 | unused |
| calendar fresh error | 3,878,944,768 | 0 | unused |

`Engine::runIndexedFive` implements the additional candidates for
calendar extensions. The other five-candidate numbers describe a
hypothetical retry policy for the same scalar tables. The original
KeyGen tape occupies 10,795,081,531,392 words. Four additional
8,797,921,738,752-word intervals follow it in candidate order, giving
45,986,768,486,400 words in total. Each interval covers every extension
slot. No candidate reuses the anchor words. Generation can be lazy.

The five-candidate rule changes the unconditional law, including the
abort mass. Conditional on extension success, each output has the same
relative mass as with one candidate, since every successful scalar atom
is multiplied by the same geometric sum. The calculation assumes an
immutable independent fair tape. A deterministic regression seed does
not supply that distribution. The audit excludes anchor coefficients,
trapdoor construction, numerical failures, secret sampling and the
decryption error. It supplies no bound on their combined failure rate.

## Formal connection to KeyGen

[ExtensionCorrespondence](../../AdvancedEncryption/PE/ExpLUT/Practical/ExtensionCorrespondence.lean)
identifies the three MSB-first words, bin selection, signs, 128-trial
slot and integer cutoff with the draw in the finite specification.
[IndexedKeyGen](../../AdvancedEncryption/PE/ExpLUT/Practical/IndexedKeyGen.lean)
proves pointwise agreement of the first candidate with the original
KeyGen on every correctly sized tape. Its `calendar_original_abort`
proves that the original calendar KeyGen fails with probability greater
than 1/2 for every fixed key and predicate. For five candidates the
extension failure is at most 2^-128. The theorem `five_abort` adds
the probability of failure in the remaining stages, which must be
bounded for extension vectors within the inclusive cutoff.

[IndexedCore](../../AdvancedEncryption/PE/ExpLUT/Practical/IndexedCore.lean)
defines the opt-in `Extension.calendarFivePE`. The theorem
`calendar_key_words` checks the exact bit counts and four additional
starting addresses. The theorem `conditional_joint` proves equality of
the two full transcript distributions conditional on any event of
positive original probability implying that the emitted key is nonempty.
This covers correlation with Setup, Enc and Dec. The theorem
`calendar_five_execution` covers the finite reference machines on fair
tapes. CUDA agreement requires a separate refinement proof.

## Whole-column retries

[ConditionalTail](../../AdvancedEncryption/PE/ExpLUT/Practical/ConditionalTail.lean)
compares the target masses of any two syndromes through the projected
convolution. Translating a large integer coefficient by either sign of
`keyCutoff + 1` moves its fiber into exactly one other fiber. This gives
an ideal conditional overflow probability of at most
`2 * mB * n / 1400000000`. The argument includes all modular lifts and
uses no independence between coordinates after conditioning.

[KeyProbability](../../AdvancedEncryption/PE/ExpLUT/Practical/KeyProbability.lean)
adds the finite column TV charge. The bounds below apply to each fixed
trapdoor satisfying `Convolution.Domain` and `AnchorTail.Stable`, with
arbitrary public input and predicate. They assume a fresh fair tape.
The probability of drawing such a trapdoor in Setup remains separate.

| Profile | Single column failure | KeyGen failure with five extension candidates | With 23 candidates per column as well |
| --- | ---: | ---: | ---: |
| small, smallNoisy | ≤ 1/290000 | ≤ 1/72000 | ≤ 2^-128 |
| calendar | ≤ 1/72 | ≤ 39/40 | ≤ 2^-128 |

The middle column uses a product over independent anchor tapes given
the extension. These are conservative upper bounds, not measurements.
For the last column the proved sum is bounded by
`22911254528 * (1/6500000000)^5 + 256 * (1/72)^23`.

[ColumnRetry](../../AdvancedEncryption/PE/ExpLUT/Practical/ColumnRetry.lean)
defines the separate finite maps `small23`, `noisy23` and `calendar23`.
For the latter, all offsets and lengths in the following table count
64-bit words. Both row and candidate numbers are zero-based.

| Region | Start | Length |
| --- | ---: | ---: |
| First extension | 0 | 8797921738752 |
| Candidate t for row i | 8797921738752 + (23 i + t) × 7801405440 | 7801405440 |
| Further extension c, 0 ≤ c < 4 | 54732596969472 + c × 8797921738752 | 8797921738752 |

The complete logical tape occupies 89924283924480 words. `rows_at`
proves the address formula and `calendar_layout` checks the counts.
The retry discards all fields of the failed column, including its
perturbation. Each successful atom for a fixed target is multiplied by
the same geometric sum. This multiplier can depend on the target, so
the earlier joint conditioning theorem for extension-only retries
does not apply to this variant. `ColumnRetry.execution` gives the
joint transcript law of its own compiled machine.

## Source estimates and the alternative retry budget

[StabilityChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/StabilityChecks.lean)
proves a limitation of uniform center comparison for all three profiles.
At coefficient `n/4`, doubling a single bottom seed from one to two
introduces a rounding discrepancy that no linear transform can reproduce
within the proposed uniform allowance for a charge of 2^-48. This excludes
that proof of `Stable`. The TV distance after averaging over the seed
remains open.

[MarginRetry](../../AdvancedEncryption/PE/ExpLUT/Practical/MarginRetry.lean)
uses a different set of sufficient conditions. Its `Sources` predicate
requires the 63/64 spectral margin, the algorithmic LDL certificate and
the online and offline error estimates at the chosen allowances. The
predicate is evaluated once with a zero public row and zero syndrome.
`sources_at` transfers it to every actual target with the same trapdoor.
The following are implications in Lean. Certifying the predicate for
the trapdoors produced by Setup is a separate obligation.

| Profile | Center allowance | Covariance allowance | Column TV | Column failure | Attempts per column |
| --- | ---: | ---: | ---: | ---: | ---: |
| small, smallNoisy | 2^-27 | 2^-31 | ≤ 2^-15 | ≤ 1/72 | 23 |
| calendar | 1/8 | 2^-31 | ≤ 1/6 | ≤ 1/5 | 64 |

With five extension attempts the conditional KeyGen failure is at most
2^-128 in each row. For `calendar64` the sum is bounded by
`22911254528 * (1/6500000000)^5 + 256 * (1/5)^64`. The first extension
interval still starts at zero. Candidate t for row i starts at
`8797921738752 + (64 i + t) * 7801405440` words. The four remaining
extension intervals start at `136616148467712 + c * 8797921738752`
for c from zero through three. The proved logical size is
171807835422720 words. Each word has 64 bits.

## Actual LDL and generated columns

[`SourceTVChecks`](../../AdvancedEncryption/PE/ExpLUT/Practical/SourceTVChecks.lean)
derives the comparison from a single input test. At every frequency the
matrix formed by the quantized embedding of the centered trapdoor must
have spectral norm at most the listed cap. `Source.Admitted` expresses
the mathematical condition. The `*_certified_column` theorems also
accept a successful rational certificate check on that input. Both
routes analyze the Q64.64 factors, direct online transform and rounding
in the Lean model. The test does not inspect the LDL result. The table uses
the improved calendar estimate in
[`StrictChecks`](../../AdvancedEncryption/PE/ExpLUT/Practical/StrictChecks.lean)
and the per-draw accounting in
[`Reliability.Targets`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/Targets.lean).
All values in the last two columns are upper bounds on statistical distance.

| Profile | Cap | Untruncated perturbation | Generated column including abort |
| --- | ---: | ---: | ---: |
| small, smallNoisy | 340 | 2.28 × 10⁻¹² | 6.78 × 10⁻¹² |
| calendar | 21,000 | 9.555 × 10⁻⁸ | 1.136 × 10⁻⁷ |

The perturbation reference projects the full integer Gaussian, including
every wrap. The column comparison includes the table, retry, digit,
convolution and normalization charges.
[`MarginalChecks`](../../AdvancedEncryption/PE/ExpLUT/Practical/MarginalChecks.lean)
proves that the earlier 2⁻⁴⁸ objective for the calendar perturbation is
false. The total variation distance between the untruncated implementation
and `Convolution.reference` strictly exceeds 5.07 × 10⁻¹⁵ for **every**
admitted calendar input, including the zero trapdoor. This lower bound
concerns the intermediate perturbation alone. The final column still meets
its 2⁻²³ target.

## Statistical distance of the four outputs

With the actual Setup law, `small_target`, `noisy_target` and
`calendar_target` give 2⁻³⁵, 2⁻³⁵ and 2⁻²³ respectively for one raw
column. The caller can select its left matrix and target after seeing
the public key and trapdoor. For a sequence of n adaptive requests,
`Reliability.adaptive` charges the admission event once and the column
estimate n times. Each request uses fresh independent words.

[`Reliability.ConcreteJoint`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/ConcreteJoint.lean)
compares the joint Setup, KeyGen, Enc and Dec output to the same protocol
using ideal Gaussian coset samples for the raw anchor columns. Both sides
retain the exact finite extension sampler, cutoffs, retry policy, encryption
and decoder. Aborts remain observable. The bound includes the probability
of leaving the admitted domain under the actual signed Setup distribution.

| Profiles and variants | Anchor columns | Joint TV bound |
| --- | ---: | ---: |
| small and smallNoisy, original or 23 attempts | 4 | 3.96 × 10⁻¹¹ |
| calendar, original, five extensions, 23 or 64 attempts | 256 | 2.95 × 10⁻⁵ |

The comparison covers a single key issuance for any encoded predicate,
attribute and bit, including unauthorized cases. Whole-column retries
increase the per-column charge by at most 72/71 by summing the probabilities
of reaching each attempt. The result concerns independent logical bits.
It makes no assumption that a seeded fixture is a source of such bits.

## Setup and encryption on independent fair bits

[`Reliability.Budgets`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/Budgets.lean)
checks all the following bounds. Each public RNS coefficient reserves
128 independent words. Its rejection threshold is at most 2³¹. The
trapdoor table always accepts on the first triple. A ternary secret
coordinate rejects only if all 128 words are zero.

| Profile | Public slots in Setup | Fresh slots in Enc | Setup abort | Enc abort |
| --- | ---: | ---: | ---: | ---: |
| small | 3,288,320 | 0 | ≤ 2⁻⁴¹⁸⁶ | ≤ 2⁻⁸¹⁷⁷ |
| smallNoisy | 3,288,320 | 119,296 | ≤ 2⁻⁴¹⁸⁶ | [5.885014697, 5.885014698] × 10⁻¹³ |
| calendar | 229,975,818,240 | 3,878,944,768 | ≤ 2⁻⁴¹⁸⁶ | ≤ 2⁻⁸¹⁷⁷ |

The exact Enc success probability for any public key, attribute and bit
is `(1 - 2^(-8192))^n * (1 - d)^freshSlots`. The inclusive cutoff 27
rejects exactly 91 of the 2⁶⁴ first word ranks in each noisy small draw,
so d = 91/2⁶⁴ there. The calendar cutoff 31 rejects no rank. The small
fixture disables fresh draws. All three statements concern the finite
tape model. A deterministic test store does not provide independent
fair bits.

[`Reliability.TrapTape`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/TrapTape.lean)
identifies every coefficient of a successful Setup trapdoor with the
first tape region. Its unconditional law there is the product of the
actual signed rank counts on indices −60 through 60. Taking the larger
count of each opposite pair gives a symmetric envelope with total
2⁶⁴ + 22. Lean checks every rank interval, normalization and all even
moments from order 0 through 400 against width 4.58. For any event on
the whole trapdoor, its probability on successful Setup outputs is at
most `(1 + 10^(-9))` times the event probability in this symmetric
product law. This bounds the joint event with Setup success, without
conditioning on a particular public key.

## Authorized transcript failure

[`AdmissionRiskChecks`](../../AdvancedEncryption/PE/ExpLUT/Practical/AdmissionRiskChecks.lean)
proves upper bounds of 2⁻³⁶ and 2⁻⁴⁷ on the spectral event for the
symmetric product. The moment argument uses pairs of exact conjugate
frequencies and transfers to the quantized roots. It requires no
independence between frequencies. The exponents in the moment argument
are 185 for both small profiles and 325 for calendar.
[`Reliability.Admission`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/Admission.lean)
uses longer auxiliary walks in the proof, evaluates the integer comparisons
before rounding the bounds and charges the signed rank correction.
The resulting contributions are at most 1.2011 × 10⁻¹¹ and 4.3906 × 10⁻¹⁵.

[`Reliability.Closed`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/Closed.lean)
covers every representable predicate, attribute and bit with predicate
result zero. Failure means the decoded word differs from the specified
singleton. The authorized correctness theorem makes this equivalent to
an empty word. These are bounds on a single complete execution over
independent fair bits, with no assumption of spectral admission.

| Core | Upper bound on failure | Lower bound on failure |
| --- | ---: | ---: |
| Original small and smallNoisy | 1/62,000 | 0 |
| Original calendar | 1 | strictly above 1/2 |
| Calendar with five extension attempts | 977/1000 | 0 |
| small, five extension and 23 column attempts | 1.202 × 10⁻¹¹ | 0 |
| smallNoisy, five extension and 23 column attempts | 1.26 × 10⁻¹¹ | 5.885014697 × 10⁻¹³ |
| calendar, five extension and at least 23 column attempts | 4.391 × 10⁻¹⁵ | 0 |

The original calendar lower bound already follows from the first
extension. On the admitted domain the per-column failure bound is
1/290,000 for the two small profiles and 1/72 for calendar. Raising the
column bound to the number of attempts uses disjoint complete column
tapes for a fixed target. Union bounds cover the different targets.
For the retry cores the contributions from Setup abort and key failure
on the admitted domain, plus Enc abort on small and calendar, sum to at
most 2⁻¹²⁸. The spectral event is charged separately. The smallNoisy Enc
floor persists no matter how often KeyGen retries.

`Reliability.failure_eq` averages over the actual shared master. After
a successful Setup yielding `(K,T)`, the exact failure probability is
`1 - (1 - keyRisk(K,T)) * (1 - encRisk)`. Each branch uses independent
key and encryption tapes under that same master. The conclusion makes
no assumption that the deterministic CUDA fixtures sample this law.
