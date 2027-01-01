# GPU gadget trapdoors and Gaussian preimages

Use [`cuda/sampler.cuh`](cuda/sampler.cuh) for the host API and
[`Layout.lean`](Layout.lean) for the exact finite-tape laws. This directory
implements two shared operations registered in [`proofs.shared`](../cuda/catalog.json).
Their circuits live in `SigabaNeo.Lattices.GPU.Trapdoor`. Import
`SigabaNeoStd.Lattices.GPU.Trapdoor` to use them from any lattice scheme.
The [generic proofs](../../Trapdoor/MP12) and [radix-two transforms](../../NTT)
cover other dimensions. The [key profile](Profile/Key.lean) and
[row sampler profile](Profile/Row.lean) instantiate them for the single-prime reference circuit.

| IR ID | Fixed subcircuit | CUDA method |
| --- | --- | --- |
| `lattice.trapdoor_sample` | [`trapdoorSample`](Circuit/Key.lean) | `sigaba::mp12::Sampler::trap_gen` |
| `lattice.preimage_sample` | [`preimageSample`](Circuit/Preimage.lean) | `sigaba::mp12::Sampler::sample_pre` |

Both methods use [one PTX module](cuda/generated/mp12.ptx). The degree,
ordered public prime basis, radix and digit count are runtime inputs.
[Calling and building](#calling-and-building) describes the buffer layout.

## What is proved

[`DoubleCRT.samplePre`](../../Trapdoor/MP12/DoubleCRT.lean) shows that the
per-tower residual equations imply the public equations for one common
integer preimage. It is generic in the degree, basis, radix and digit count.
The new CUDA module passes the Lean decoder and ABI checks. The two blocked
transform entries and the raw matrix product are read from the module
directly. The remaining execution proofs use [reference programs](Compiled/Reference).
The runtime sampler's complete PTX execution and distribution are unproved.

### Single-prime reference circuit

For a key produced by TrapGen and a target polynomial `u`, a successful
SamplePre returns a vector of signed integer polynomials `x` with
`A x = u` modulo `q` and `X^1024 + 1`. The reference distribution assigns
each such vector mass proportional to `exp(-π ‖x‖² / S²)`. It depends on
the public row, target and parameters alone.

The following declarations are in `SigabaNeo.Lattices.GPU.Trapdoor`.
All probability bounds include sampling failure. They assume independent
uniform bits, including the unused portion of every tape.

| Declaration | Statement |
| --- | --- |
| [`Layout.trapGen_eq`, `Layout.output_eq`](Layout.lean) | For each tape the key and the entire signed reply agree with [the coefficient-domain calculation](Run.lean), including failure. |
| [`Compiled.Keygen.trapdoor`, `Compiled.Keygen.distribution`](Compiled/KeyGeneration.lean) | For every supported base and digit count, the eleven key-generation launches give the circuit's decoded key pair or failure on its tape and in distribution. |
| [`Compiled.Sampler.preimage`, `Compiled.Sampler.distribution`](Compiled/Sampler.lean) | For every supported base and digit count with a prepared key, the proposal, refinement and online launches agree with the entire signed circuit reply on its tape and in distribution. |
| [`trapdoorSample_correct`, `trapdoorSample_read`](Circuit/Key.lean) | The Fixed NAND key generator agrees with the model on every bit tape. Decoding recovers both keys or failure. |
| [`trapdoorSample_distribution`, `trapdoorSample_law`](Circuit/Key.lean) | The joint circuit law agrees with the model on the raw output port and with `keyGen` on decoded keys. |
| [`preimageSample_correct`, `preimageSample_aborted`](Circuit/Preimage.lean) | Every bit tape gives the same signed words and failure bit on a generated key and canonical target. A failed key always gives a failed response. |
| [`preimageSample_valid`, `preimageSample_distribution`, `preimageSample_law`, `preimageSample_page`](Circuit/Law.lean) | Every successful answer satisfies the public equation and signed bound. The circuit, its equation page and the sampler have the same law. |
| [`preimageSample_stream`, `preimageSample_hides`](Circuit/Law.lean) | On-demand randomness preserves the entire port law. Switching between generated trapdoors of the same row costs at most `2^-148` in statistical distance on raw bits. |
| [`Layout.trapGen_correct`](Layout.lean) | Every successful key has the gadget relation and secret coefficients in `[-2, 2]`. |
| [`Layout.key_law`, `Layout.public_uniform`](Layout.lean) | Exact joint law of the key pair and failure on random bytes. The public row is within `2^-131` of uniform. |
| [`Layout.published_uniform`](Published.lean) | The same `2^-131` bound holds for the canonical words published in NTT order, including the failure event. |
| [`Layout.key_bits`, `Layout.output_bits`](Layout.lean) | Joint key and signed sample laws on the bit tapes used by Fixed circuits. |
| [`Layout.samplePre_correct`, `Layout.read_output`](Layout.lean) | The equation holds for every successful tape. The signed 64-bit encoding preserves every coefficient. |
| [`Layout.output_distribution`](Layout.lean) | Reading the success flag and signed output under uniform byte tapes gives exactly `samplePreLaw`. |
| [`samplePre_close`, `samplePre_failure`](Preimage.lean) | Distance to the public coset Gaussian is at most `2^-149`. Failure probability is at most `2^-149`. |
| [`Layout.output_hides`](Layout.lean) | For two generated trapdoors of the same row, output distributions are within `2^-148`. |
| [`Layout.observe_distribution`, `Layout.close`](Layout.lean) | For any target chosen as a function of the public row, the joint observation is within `2^-130` of a uniform row and its public Gaussian. |
| [`Adaptive.hides`](Adaptive.lean) | For a fixed public row, changing between two generated trapdoors costs at most `k · 2^-148` in distance for `k` adaptive calls. |
| [`Adaptive.close_many`](Adaptive.lean) | With one key and up to `2^20` adaptive calls the entire view is within `2^-128` of a uniform row and public Gaussian replies. |
| [`Adaptive.circuits_eq`, `Adaptive.circuits_close`](Circuit/Session.lean) | Feeding the key circuit's original output to the sample circuit gives the same session law and the same `2^-128` bound. |

The [joint simulator](Joint.lean) includes a failure outcome for an empty
coset. In [adaptive sessions](Adaptive.lean) a randomized policy sees the
row and the history of targets, signed replies and failures. Each call
takes a fresh independent tape. Keep intermediate proposals,
the trapdoor, status details, iteration counts and timing private.
The public interface modeled above exposes only success or failure and
zeros the output on failure. The implementation is variable-time.

[The finite sampler](Run.lean) uses the signed integer correction test
and reads its upper and lower output blocks separately. The key steps are

* [Butterflies](Transform/Butterflies.lean) proves that both 1024-point
  tables, the Shoup multiplications and the ten forward and inverse
  levels implement the negacyclic transform in bit-reversed order.
  [Ownership](Transform/Ownership.lean) proves unique ownership of
  coefficient positions and the warp-local dependency condition.
* [Products](Transform/Products.lean) relates the four thread rows and
  their 128-bit accumulators to a ring inner product.
  [Views](Transform/Views.lean) verifies the byte strides for ordinary,
  transposed and reversed reads, given resident input arrays.
  [Public](Transform/Public.lean) reconstructs the key and the cached
  product `A p`, including the two-component shift and add.
* [Gram](Transform/Gram.lean) identifies reversed transform slots with
  the adjoint, bounds each signed coefficient and proves that the maximum
  of the block totals equals the row bound used in the acceptance test.
  [Images](Transform/Images.lean) handles the proposal and each digit plane.
* [Normal](Normal.lean) proves exponent bounds for the distance, denominator,
  center hint and fast comparison. This includes both input paths, the five
  Taylor steps, all fourteen directed squares and the final prefix scaling.
* [Rounding](Rounding.lean) connects the PTX binary64 encoder and register
  decoder to the directed rounding functions and the nearest-rounding
  contract for the signed center. [Compare](Compare.lean) executes the
  comparison on register words with the PTX ALU. `Double.PTX.test_eq`
  proves that it returns the same rejection, acceptance or tie as
  `FilterData.test`, given the input endpoints.
  [Inputs](Inputs.lean) constructs those endpoints from integer words.
  [Reader](Reader.lean) runs this PTX comparison on the white and gadget
  tapes. `Geometric.request_result` proves equality of the candidate and
  tie flag on each tape and `Double.PTX.read_law` proves their joint law.
  [Decision](Decision.lean) uses the same comparison on the integer bounds
  at each reached perturbation round, justified by `Double.PTX.interval_eq`.
* [Wide](Wide.lean) proves that the early-exit addition, borrow chain,
  shift, high-word comparison and schoolbook multiplication implement
  the packed operations in [Fixed](Fixed.lean). The refinement covers the
  quotient loop and the sequence of 224 truncated squares.
* [Lifting](Lifting.lean) proves the low and high residue split and the
  two-prime recovery of the proposal image.
* [Iteration](Iteration.lean) establishes the signed Q56.208 recurrence
  from the initial shift through all the 24-bit carry steps. The row
  bound supplies the size conditions at every iteration.
* [Lanes](Lanes.lean) proves agreement of the eight-candidate search
  and the scalar word reader on every tape, including a rejected tie
  followed by an overlapping group of proposals. [Ballot](Ballot.lean)
  proves the selection and rank calculations using the PTX definitions
  of ballot, bit reversal, bit search, shuffle and population count.
* [Reduction](Reduction.lean) computes signed shuffles with the PTX
  source-lane function, including out-of-range lanes, and proves the
  two stages of reduction equal an integer sum.
* [Accumulator](Accumulator.lean) verifies the 352-bit signed additions.
  [Accumulation](Accumulation.lean) proves that the resulting decision
  for every coin equals the one in the statistical proof. This includes
  the one-component and two-component paths and all 224 refinements.
* [Recovery](Recovery.lean) proves that each signed correction in the
  upper block fits the selected one- or two-prime representation. The
  lower block uses the signed digits already held by the gadget kernel.

[The Fixed key generator](Circuit/Key.lean) reads the same bounded trials,
runs the [ten transform levels](Circuit/Transform.lean) and forms the
right block from the shared left and secret arrays. From low to high the
output holds the public row, the primary secret in digit-major order and
an abort bit. On failure the circuit sets this bit and zeros the payload.
This encodes the absence of a key. Discard invalid device storage separately.

`Hardware.Agreement` connects the key circuit to the finite-tape model.
[The Fixed preimage circuit](Circuit/Preimage.lean) accepts that same key
port and the 1024 canonical 32-bit coefficients of the target. It expands
the key, prepares the Gram tables, selects a proposal, samples the digits
and adds the signed correction. The output is the signed 64-bit coefficient
array followed by the high abort bit. Either a key failure or a sampling
failure sets that bit and clears the payload. The agreement theorem assumes
a generated key or the key generator's failure encoding. It makes no claim
about unrelated bit strings supplied as keys.

The circuit reserves a fixed tape of 128 proposal slots and one online
slot. [The host law](Host.lean) asks for one fresh proposal at a time,
reuses its comparison coin for every refinement, and requests the online
tape only after acceptance. This gives the same distribution on the
entire output port, without allocating the full tape on the device.
The equality assumes successful allocation and execution. It does not
cover callback errors, the trace of requests or timing.

### Reference kernel proofs

The [entry proofs](Compiled) start with the three shared entries from
`cuda/generated/mp12.ptx` and the archived entries from `Compiled/Reference`. Each uses the decoded launch geometry,
native pointer arguments and the PTX block scheduler. The statements
quantify over admitted placements with the required input bytes and
disjointness. They cover instruction interleavings, every output word
and the untouched bytes outside the write set.

| Profile | Compiled entry | Connection |
| --- | --- | --- |
| All | [roots](Compiled/RootGrid.lean) | All four tables supply the powers, inverse scales and Shoup quotients consumed by the transform grids. |
| All | [raw_matrix_mul](Compiled/MatrixGrid.lean) | Over either prime the four partials give the circuit's modular dot product and optional addend at every coordinate. |
| All | [ntt_forward](Compiled/NttCircuit.lean) | Each block stores the circuit's packed transform of one polynomial over the selected prime. |
| All | [ntt_inverse](Compiled/NttCircuit.lean) | From a tile encoding that spectrum, the inverse grid writes the circuit's coefficients. |
| All | [uniform](Compiled/Uniform.lean) | The status matches the abort bit for every tape. On success the left coefficients and both secret limbs match the decoded circuit key before transformation. |
| All | [subtract](Compiled/Key.lean) | Given the transform products for a successful tape, the right block equals the key circuit's bits. |
| All | [identity](Compiled/Gram.lean) | Adding the diagonal gives the primary Gram table. |
| All | [norm](Compiled/NormGram.lean) | After inversion of a generated key's primary Gram table, the row maximum agrees with the circuit. In-place conversion gives every coefficient needed for the auxiliary transform and preserves status. |
| All | [white](Compiled/WhiteCircuit.lean) | Both ballots, the optional exact comparisons and the final status give the circuit's result on each tape. Uniform bytes induce the same law, including failure. |
| All | [lift](Compiled/LiftGrid.lean) | Both residues represent the signed proposal or its low and high parts. |
| All | [norm_v](Compiled/NormVInner.lean) | The saved coefficients match the 80-bit proposal image of a generated secret and bounded proposal. Each of one or three planes has `4W` partial sums. |
| All | [decision_first](Compiled/DecisionImage.lean) | The weighted sum of the `norm_v` planes gives the acceptance circuit's first status. A tie preserves the three coin words and saves the accumulator and tail for the next round. |
| All | [init_digits](Compiled/Refine.lean) | A 128-bit load from each image coefficient initializes both arrays of eleven planes. The represented value agrees with the 264-bit circuit register. |
| All | [advance](Compiled/Refine.lean) | Given the two Gram products, the eleven carry steps and two zero extensions agree with the next circuit register for any refinement round. |
| All | [dot](Compiled/DotInner.lean) | For a saved image and a represented digit vector, the 11 columns of partial sums give the 352-bit circuit inner product after weighted reduction. |
| All | [decision_refill](Compiled/RefillCircuit.lean) | Starting with the saved workspace and the next partial sums, the status and any state for a further refinement match the acceptance circuit. |
| All | [gadget](Compiled/GadgetCircuit.lean) | For each coefficient, eight lanes sample `W` digits from the residual. The status, digit residues and signed lower rows agree with the circuit, including exhaustion. |
| Split proposals | [combine](Compiled/CombineGrid.lean) | The low and high products merge to the cached transform at the selected shift. |
| All | [finish](Compiled/Preimage.lean) | Given an accepted proposal and the online stage's buffers, the status and signed words agree with the sample circuit, including online exhaustion. |

In `norm`, `norm_v` and `dot`, all 256 threads participate in the first five shuffle
rounds. Eight warp leaders store their results in a shared array. After
the block barrier the first warp reads the eight sums and performs three
more rounds. The [block proof](Compiled/Blocks.lean) accounts for these
steps. In `norm`, each leader can issue its [atomic maximum](Compiled/BlockMaximum.lean)
before the other warps have exited. The generated key bound rules out the
invalid status branch. In `norm_v` and `dot`, each leader writes a partial
sum. The interpretation of the two arrays uses `Reduction.block` in Lean.

[`fromImage`](Compiled/DecisionImage.lean) assumes that the next launch
sees the same `4W` pairs of 64-bit words for each active plane. For
a split proposal, the three planes hold the square of the low part,
twice the cross term and the square of the high part. The accumulator
shifts each plane into place before the comparison. The [entry](Compiled/DecisionExecute.lean)
checks the proposal status, compares the 192-bit coin using its prefix,
and writes status 0, 4 or 5 for accept, retry or refine. A previous
proposal failure leaves the heap unchanged. On a tie the next round
receives three 64-bit coin words, eleven 32-bit accumulator words and
eight 32-bit bound words. The [circuit proof](Compiled/DecisionCompare.lean)
expresses the result on that path using the remaining 223 rounds.
The [refill proof](Compiled/RefillCircuit.lean) follows a pending round
from these buffers through the comparison, including the final cutoff.
When no refinement is pending, the [guard](Compiled/RefillExecute.lean)
leaves public memory unchanged.

The [white grid](Compiled/WhiteGrid.lean) assigns a row of 128 draws to
each of `8(136+W)` warps. A [trace](Compiled/WhiteTraceRun.lean) covers up
to 24 ballots of each kind. One ballot ranks the lanes that need three
more words. The next ranks the accepted lanes. On exhaustion the warp
clears the unwritten part of the row and its leader raises the status
word. The [observable result](Compiled/WhiteAnswer.lean) includes the
failure flag and, on success, all `1024(136+W)` signed coordinates in physical
row order.

The status word in `uniform_kernel` is updated by relaxed unsigned atomic
maxima. The [scheduling proof](../../../GPU/PTX/Block/MaximumGrid.lean)
allows independent exhaustion in different lanes. The old register values
can differ across schedules. The final flag is the maximum of all requested
updates, and all private stores complete.

The [root generator](Compiled/RootGrid.lean) covers 16 blocks of 256
threads. Only index zero of each table also writes its two scale words.
The [division proof](Compiled/RootQuotient.lean) follows the four quotient
digits, including the correction branches, for each permitted reciprocal
estimate. The resulting 65,600 bytes are independent of the estimate
and the schedule.

The [NTT block proof](Compiled/NttBlock.lean) covers the 256 threads
that read a 1024-word row, synchronize through five radix-four passes
in shared memory and write the result. The [grid proof](Compiled/NttGrid.lean)
keeps other rows and the read-only tables separate. The input and output
of a single block may occupy the same bytes. The final [circuit statements](Compiled/NttCircuit.lean)
identify the packed 32-bit words and preserve the frame outside the
destination rows and shared scratch space.

The [matrix launch](Compiled/MatrixJob.lean) covers the sampler's products
with up to 196 terms, including transposed and conjugate views. Each
thread runs the [accumulation loop](Compiled/MatrixLoop.lean) for one
residue class modulo four. The [block proof](Compiled/MatrixGrid.lean)
joins their shared residues across the barrier. Only the first of the
four threads stores the result. The [footprint proof](Compiled/MatrixSeparate.lean)
permits the addend and destination to coincide and rules out concurrent
access to another block's output.

### Composing the launches

The [catalog](../cuda/catalog.json) records both controller proofs and
the checked reference images for base 2 and 31 digits. They share the forward transform, inverse
transform and matrix product. The [catalog check](../../../../tests/GPU.lean)
follows the definitions used in each execution statement to the decoded
kernels, including the compiler variants. It checks their entry symbols,
decoding theorems and PTX bytes.
The `combine` template comes from the base-256 build. Its launch
occurs only for a two-component proposal.

* [Key generation](Compiled/KeyGeneration.lean) uses the four generated
  root tables in all transform launches. It computes the right block,
  both secret limbs, the Gram tables and the row bound even on a tape
  with a failed window. The [status proof](Compiled/KeyProducts.lean)
  shows that the norm grid preserves the failure. Only success publishes
  a usable key.
* [A proposal](Compiled/Propose.lean) uses one allocation for its white
  words and its three comparison words. It retains the signed draw and
  caches the public product before reusing the workspace. The norm and
  first decision still run if the white sampler ran out of words.
* [A refinement](Compiled/Refinement.lean) initializes the digit planes on
  the first tie. Each round transforms the planes, multiplies them by
  the Gram matrices, inverts the result, advances the digits and runs
  the dot and comparison kernels. [The saved words](Compiled/ResumeTransfer.lean)
  carry the same comparison coin across at most 224 rounds.
* [The outer loop](Compiled/Sampler.lean) takes a fresh proposal only
  after status 4. After 128 rejections or a sampling failure the visible
  reply has a failure bit and a zero payload. On success the status,
  draw and cached product pass to [the five online launches](Compiled/Online.lean).
  The separate suffix supplies digit randomness. The final store zeros
  the payload on online exhaustion.

Each launch contract quantifies over legal placements, including the
required initialization and separation of buffers. At a launch boundary
[`Buffer.Feeds`](Compiled/Handoff.lean) records equality of device addresses
and preservation of the specified bytes. Sampling assumes that a prepared
key supplies the transformed operands, root tables and row bound, and that
the target is canonical. The proofs derive intermediate arithmetic results,
decisions and saved state from the PTX.

The key-generation proof specializes the decoded programs by radix and
digit count. It handles both forms of the diagonal stride, the shift
and multiply used to address norm rows, and the separate subtraction
programs for residues zero and one. `Keygen.Decoded` identifies the eight
entries used across the eleven launches. `Keygen.archived` checks the
committed reference images.
The [refinement product](Compiled/RefineProduct.lean) covers the supported
radices and widths. Its [workspace pitch](Compiled/WorkLayout.lean)
accounts for padding when the proposal columns occupy more space than
the eleven digit planes. The [initialization proof](Compiled/InitDigits.lean)
handles all 31 shift counts, including windows that cross the 64-bit
boundary. The [dot grid](Compiled/DotInner.lean) writes four partials
per digit and plane, and their weighted reduction is the circuit register.

The [preimage proof](Compiled/Sampler.lean) covers the same range of
radices and digit counts as key generation. `Sampler.Decoded` identifies
the thirteen common entries and the additional merge entry for a split
proposal. `Sampler.archived` checks the reference images. The
[first decision](Compiled/DecisionKernel.lean) and
[gadget sampler](Compiled/GadgetKernel.lean) each use one instruction
sequence with profile-dependent immediates. The
[refill](Compiled/RefillKernel.lean) has a shorter path at shift zero.
The [online column proof](Compiled/GadgetColumn.lean) follows the same
loop for redundant digits, the lift and positional digits. A signed
[floor estimate](Compiled/GadgetRatio.lean) is within one unit and the
[integer correction](Compiled/GadgetCorrect.lean) recovers the exact
quotient and remainder. The [correction launches](Compiled/Correction.lean)
use one or both primes as required by the bound on the signed output.

The host control flow and failure clears are modeled in Lean. The CUDA
compiler, C++ implementation of that control flow, runtime scheduling
between launches, memory allocation, entropy source, callback failures,
hardware errors and timing are outside these statements. The checks
below exercise the interface with the device.

## Profile and method

The construction uses the gadget relation and perturbation approach of
[Micciancio and Peikert](https://eprint.iacr.org/2011/501.pdf).
See also [Genise and Micciancio](https://eprint.iacr.org/2017/308.pdf)
for arbitrary-modulus sampling. The finite rejection budgets, arithmetic
and error bounds here are specific to this implementation.

The single-prime reference uses degree 1024 and modulus 2013265921.
The runtime ring is `(ℤ/Qℤ)[X]/(X^N+1)`, where `Q` is the product of the
ordered primes. Each tower stores evaluations at the odd powers of a
primitive `2N`-th root in bit-reversed order. The basis follows the
native 64-bit backend's 60-bit prime limit and supports different prime
widths in one basis.

* Choose a power-of-two degree `N`, 1–64 distinct primes `pᵢ < 2^60`
  with `pᵢ ≡ 1 mod 2N`, a radix `2 ≤ B < 2^32` and 1–64 digits per tower.
  Require `B^digits ≥ max pᵢ`. The total column count is `W = P × digits`
  for `P` towers. The constructor validates primality, roots, coverage,
  kernel index capacity and signed sampling width before allocation.
* The internal primes 2013265921 and 1811939329 recover signed integer
  products. They do not belong to the public basis unless explicitly
  supplied. Both need a primitive `2N`-th root. Storage for the two Gram
  tables alone takes `8 N W²` bytes. The implementation checks its 32-bit
  array indices and rejects an unrepresentable shape.
* The gadget width is `G = 2^(ceil(log₂(min(B,max pᵢ))) + 3)`. The
  output width starts at `S = 2^18 G` and doubles until
  `1 + 4 N² · 136 · W < (S/G)² / 2`. The signed sampler requires
  `S ≤ 2^59`. The actual Gram row bound is checked before sampling.
  These width and storage conditions are separate from the prime limit.

TrapGen draws a uniform left block `A₀` of 136 polynomials and a short
matrix `T` with 136 rows and `W` columns. It returns
`A = [A₀ | g − A₀ T]`, where tower `i` has powers
`1,B,…,B^(digits−1)` in block `i` of `g` and zeros elsewhere.
Writing `R = [T; I]` gives `A R = g`. Each coefficient of `A₀` gets
five uniform-word trials. Each centered coefficient of `T` gets three.

SamplePre draws a spherical perturbation proposal on all `136 + W`
coordinates, then corrects its covariance by rejection. The
[precision correction](Interval.lean) uses the Gram matrix `R* R` and
a contracting series. The single-prime reference proof bounds the exact proposal acceptance
probability below by `3/5` for generated keys. The device refines an
ambiguous comparison at most 224 times with the same 192-bit coin.
Only an actual rejection requests a new proposal, up to 128 proposals.
A shortage of words terminates the call.

Given the accepted perturbation `p`, the online stage samples `z` with
`g z = u − A p` and returns `x = p + R z`. For each tower, let `K` be the least positive digit count covering its prime.
The sampler first draws the `digits−K` extra digits and subtracts their contributions, then samples a lift and
the remaining digits from high to low. The final digit is the exact
residual. [`Column.lean`](Column.lean) proves the per-column equation and
bounds for all reached steps.

## Calling and building

Compile [`mp12.cu`](cuda/mp12.cu) once and include `sampler.cuh` in the
caller. Keep IEEE rounding enabled.

```sh
nvcc -std=c++17 -O3 -arch=sm_89 -c cuda/mp12.cu -o /tmp/mp12.o
```

For example, use two 60-bit-or-smaller primes with a 1024-ary gadget.

```cpp
sigaba::mp12::Parameters cfg(1024, 6, 2048, {1152921504606584833ULL, 576460752301785089ULL});
sigaba::mp12::Sampler sampler(cfg);
```

1. Construct `Parameters cfg(base, digits, degree, primes)` before allocation.
   Invalid values throw `std::invalid_argument` or `std::overflow_error`. Construct one
   `sigaba::mp12::Sampler sampler(cfg)` per stream and owning host thread.
   Call `create(stream, tape, context)`. The callback supplies a device
   pointer with the requested number of fresh 64-bit words, ready in
   that stream. A caller may refill and reuse a single allocation of
   `max({cfg.key_words, cfg.perturb_words, cfg.online_words})` words.
2. Allocate `cfg.key_bytes()` device bytes for a `Key *`, call `trap_gen(key)` and check the returned
   `Result`. The public row `cfg.a(key)` uses 64-bit words in
   `[column][tower][evaluation]` order. The remaining
   key material is private. A prepared key can be shared read-only
   between samplers using the same configuration and ordered basis.
3. Pass `sample_pre(key, target, out)` a `uint64_t *` of `cfg.target_bytes()` device
   bytes in `[tower][coefficient]` order, canonical in each tower, and an
   `Output *` with `cfg.output_bytes()` device bytes. On success,
   `cfg.x(out)` contains the 136 left polynomials followed by the `W` gadget
   polynomials. Coefficient `i` of polynomial `j` is at `j*cfg.N + i`.
   Discard failed results. Invalidations on failure are stream ordered.
4. Destroy the sampler before the stream. The caller owns the key,
   target, output and entropy buffer and handles their secure release.

The low-level calls take `cfg` first. Use `cfg.proposal_bytes()` and
`cfg.work_bytes()` for their scratch buffers. Reuse a buffer only with the
configuration that determined its size and offsets.

The sampler allocates scratch once. It overwrites a consumed tape with
ones. This detects immediate stale-buffer reuse. The caller still has to
supply independent entropy. Each decision reads one pinned 32-bit status
through an event on its own stream. No device-wide wait is needed.
[`Layout.sample`](Layout.lean) concatenates all possible proposals and
one online tape for the law. The device only requests the tapes reached.

[`transforms.cuh`](cuda/transforms.cuh) retains the original NTT and matrix product
code at revision `474fd52a4a488f9ada5a2190889ebfa5bafbd3fb`.
Conjugation uses a reversed coefficient stride. The matrix product adds
the bottom block directly. The digit recurrence follows
`sampleG` from revision `a28e9a94`
with integer remainders and bounded coin readers.

## Checks

From the repository root, use

```sh
python3 -B python/check_layout.py
lake build SigabaNeoStd.Lattices.GPU.Trapdoor
python3 -B SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/check_mp12_gpu.py --lean
```

Add `--upstream /path/to/upstream` to compare the preserved source fragments.
Add `--ptx --arch sm_89` to compile the translation unit once, assemble it,
decode all 20 kernels with Lachesis and compare the module byte for byte
with `cuda/generated/mp12.ptx`. Sixteen kernels take the same 112-byte shape.
The per-tower kernels additionally receive a 64-byte tower record. The host checks reject invalid and overflowing inputs and compare
widths, tape lengths and allocation sizes with the Lean model at boundary
radices and all reference digit counts. Use `--write-ptx` with CUDA 13.1 to refresh the module.
Neither command selects a profile or regenerates the reference proof inputs.

Add `--device --arch sm_89 --samples 3` for the CUDA builds and device tests.
The tests use deterministic tapes and compare intermediate values,
signed coefficients, modular equations, exhaustion, buffer reuse and
multiple refinements. Multi-prime cases check the public equation in every
tower, including 60-bit primes, 64 towers and 120 total gadget columns. The 64/60 and 65/6 inputs exercise opposite choices
for proposal splitting and two-prime correction. The maximum base at 60
digits also checks all 59 redundant digits. With `--device --lean`, the driver also compares
4,488 device decisions to `Double.PTX.test`, covering all buckets, intervals
straddling 64 and prefixes on both sides of the cutoff. The test PRNG
is for reproducibility only.

## Timing the host API

From `cuda/`, build the timing harness and run 1,024 calls.

```sh
nvcc -std=c++17 -O3 -arch=sm_89 -lineinfo bench_gpu.cu -o /tmp/mp12-bench
/tmp/mp12-bench 1024 2 31 1024 2013265921
/tmp/mp12-bench 1024 1024 6 2048 1152921504606584833 576460752301785089
```

The arguments are sample count, radix, digits per tower, degree and one or more primes. The Philox fill
provides repeatable benchmark inputs. Supply independent cryptographic
randomness in production.
