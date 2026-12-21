# ExpLUT PTX verification

The standalone [Lachesis project](lachesis_verify/) decodes **65 distinct
entries**. Entry-to-exit proofs cover 21 scalar probes, five stage probes
and both production `peDecode` entries. The production decoder proofs
include the exact CRT decision byte for both profiles. An active rejection
path also exits in `setupKernel`.

| Obligation | Current result | Remaining boundary |
| --- | --- | --- |
| A-2 | The active byte and synchronized readback implement the centered CRT threshold. | Requires canonical phase inputs, matching table data and the checked artifact conditions below. |
| A-1 | Signed division, modular LDL, successful SampleG recurrences, full staged NTT, two extended preimage paths and every dense PE guard. | Successful preimage continuations, stream kernels and the active bodies of the other 26 dense PE entries. |
| A-3 | Resolved lane footprints and synchronized transfers for stage probes and decoder, plus a source-level PE allocation model. | Refinement of all compiled accesses to those allocations and composition through the whole PE graph. |

## Reproduce

Run from the repository root with Git, Bash, tar, Python 3, Elan, Lean
4.35.0, Lake, a C toolchain, curl and CUDA 13.1 V13.1.80 (`nvcc` and `ptxas`) for PTX 9.1
and sm_89. A cold bootstrap also needs network access for dependencies and
the Mathlib cache. Set `LACHESIS_REPO` to a local Git clone containing
commit `bf40794a187f21ede9e3550bc983d5f448fa6117`. The script has a
machine-local default.

```sh
cd gpu/explut_pe/lachesis_verify
bash bootstrap.sh
bash verify.sh
```

Bootstrap extracts the pinned Lean package into the ignored `upstream/`
directory, obtains the Mathlib cache and compiles remaining dependencies
including FloatLib. A cold build involves over 20,000 Lake jobs. Subsequent
checks need only `bash verify.sh`. This assembles the recorded inputs,
builds Lean, checks the axiom inventory and decodes the PTX again. No CUDA
device is required.

To regenerate with CUDA 13.1 V13.1.80, run the following from the same
directory. `EXPLUT_SRC` defaults to `..` and can point to the corresponding
ExpLUT PE source directory in another checkout.

```sh
bash regenerate.sh
bash verify.sh
```

Regeneration uses `nvcc -std=c++17 -O2 -arch=sm_89 -ptx` and removes
trailing blank lines. It regenerates the preimage tables, audits 28
entries in `generated/production.ptx`, then copies the header and two
complete `peDecode` entries verbatim into `ptx/dispatch.ptx` using
[isolate_decode.py](lachesis_verify/isolate_decode.py). The nine checked-in
files are pinned by [artifacts.sha256](lachesis_verify/artifacts.sha256).
[production.sha256](lachesis_verify/production.sha256) pins the complete
production module separately. Verification generates it if missing.
A cached copy checks the pinned PTX independently of subsequent source
changes. Run regeneration to check the source-to-PTX mapping anew.

[audit_modules.py](lachesis_verify/audit_modules.py) checks the inventory,
module headers and equality of the extracted dispatch file to the pinned
one. It emits each production entry and each of the nine preimage stream
entries with its original module header for separate Lachesis decoding.
There are 30 checks on the nine files and 37 additional entry checks,
with two duplicates for the isolated decoders. Set `DECODE_JOBS` to
control concurrent decodes (default 8). All ten modules are assembled
and scanned for floating-point f32/f64 and carry-chain instructions.
Assembly and instruction audits do not measure GPU execution.

## Machine contract

[Machine.lean](lachesis_verify/ExpLUT/Machine.lean) checks certificates
against Lachesis `Valid`. `Refines` requires a matching instruction list,
entry PC zero and backed accesses. Each supplied numeric read must fit
its width and every access must resolve through `Env.elems`, including
alignment. Traces retain ordered reads and 1-, 4- or 8-byte global stores.
`Progress` gives a finite sequence of fault-free steps to exit.
`Forced` proves that every valid step with the same read record produces
the same events and next state. An unspecified ALU result fails the
certificate. `Progress.run` gives a Lachesis `Run`.

`Cert.take` and `Cert.goto` fetch the destination in the same code.
`segmentCert`, `Path.finish` and `Path.resume` compose forced paths at a
cut. `LoopRefines.run` inducts on a decreasing natural number and passes
the backing condition for the remaining trace to the next iteration.
Lookup uses the interval width. Scaled root uses induction on the number
of remaining two-bit iterations. `Refines.launch` and
`LaneRefines.launch` specialize to `KLaunch.env`.

The trusted front end is `Front.decodeKernelText`.
[ExpLUT/Decode.lean](lachesis_verify/ExpLUT/Decode.lean) and
[LaneDecode.lean](lachesis_verify/ExpLUT/LaneDecode.lean) elaborate the
decoded probes into ordinary Lean terms. [Decode.lean](lachesis_verify/Decode.lean)
reparses every file on each verification, including when Lake reused
cached modules. It compares probe bodies, special registers, layouts
used in memory proofs, extended preimage prefixes, the setup status tail,
exit targets, production phase prefixes and reconstructed suffixes.
[GridDecode.lean](lachesis_verify/GridDecode.lean) also checks branch
bounds, instruction families, vector widths and the PE grid guards.
The stream diagnostic entries each have one 32-bit global exchange of
the value 1. The dense PE entries contain no atomic operations.
These file, parser and Boolean certificate checks run outside the Lean
kernel. The Lean theorems prove implications from the certificate
conditions. Their application to files relies on those external checks.

## Coverage

Names below are in namespace `ExpLUT`. Counts include the extra exit
inserted by Lachesis. The probe results apply to their own decoded bodies.
Inlining into other compiled bodies requires a separate proof.

| PTX | Entry | Lines | Lean theorems and result |
| --- | --- | ---: | --- |
| core.ptx | shoup_mul | 16 | `shoup_trace`, `shoup_mul` store xw mod q |
| core.ptx | dif | 27 | `dif_trace`, `dif` store x+y and (x−y)w modulo q |
| core.ptx | dit | 27 | `dit_trace`, `dit` store x+yw and x−yw modulo q |
| core.ptx | aut | 25 | `aut_trace`, `slot_eq`, `aut` copy the sourceSlot word to slot s |
| core.ptx | dc_step | 32 | `dc_trace`, `dc_eq`, `dc_step` store nearest(d,z) mod q for signed z |
| probes.ptx | limb_add | 15 | `add_trace`, `limb_add` store the low 128 bits of the magnitude sum |
| probes.ptx | limb_sub | 15 | `sub_trace`, `limb_sub` store the difference modulo 2^128 |
| probes.ptx | limb_mul | 26 | `mul_trace`, `limb_mul` store product bits 64 through 191 |
| probes.ptx | root_step | 11 | `root_trace`, `root_step` accept the candidate t exactly when t² ≤ x |
| probes.ptx | scaled_root | 165 | `scaled_root` stores the exact floor square root after 96 bit trials |
| probes.ptx | lookup | 46 | `lookup_rank`, `lookup_trace`, `lookup`, `lookup_backed` cover the rank, search and 32-bit bin store |
| pe.ptx | pe_factor | 18 | `pe_factor_trace`, `factor_eq`, `pe_factor` store floor(w × 2^64 / q) |
| pe.ptx | pe_mac | 21 | `pe_mac_trace`, `pe_mac` store (acc + xw) mod q |
| pe.ptx | pe_phase | 13 | `pe_phase_trace`, `pe_phase` store (y − z) mod q |
| signed.ptx | signed_add | 61 | `signed_add` stores signed sum, sign and sticky error |
| signed.ptx | signed_sub | 64 | `signed_sub` stores signed difference, sign and sticky error |
| signed.ptx | signed_div | 200 | `signed_div` covers 192 quotient bits, overflow and zero divisor |
| signed.ptx | signed_mul | 56 | `signed_mul` truncates toward zero and stores sign and sticky error |
| digits.ptx | rns_digits | 39 | `rns_digits` stores three signed balanced digits, `digits_reconstruct` proves reconstruction |
| sampler_step.ptx | sampleg_update | 63 | `sampleg_update` stores the magnitude and sign of h−aw with clear bad flag |
| sampler_step.ptx | ldl_scale | 78 | `ldl_scale` stores two nonnegative Q64.64 products and valid = 1 |
| stage.ptx | stage_mul | 25 | `stage_mul` proves one twist or pointwise multiplication per lane |
| stage.ptx | stage_dif | 39 | `stage_dif` proves both forward butterfly stores per lane |
| stage.ptx | stage_dit | 39 | `stage_dit` proves both inverse butterfly stores per lane |
| stage.ptx | stage_dc | 38 | `stage_dc` proves one centered tower drop per lane |
| stage.ptx | stage_aut | 26 | `stage_aut` proves the sourceSlot gather per lane |
| dispatch.ptx | peDecode (small) | 1291 | `decode_small_phase` reaches PC 990, `decode_small` exits after the byte store |
| dispatch.ptx | peDecode (smallNoisy) | 2654 | `decode_noisy_phase` reaches PC 1711, `decode_noisy` exits after the byte store |
| preimage.ptx | setupKernel | 3849 | `setup_scale_square` reaches PC 75, `setup_reject_bad` and `setup_inactive` exit |
| preimage.ptx | preimageKernel | 11324 | `sample_grid_from_args` reaches PC 89, `sample_inactive` exits via PC 11322 |

### Arithmetic and sampling

The formulas mirror the Practical sources in the other toolchain. These
Lean 4.35 modules do not import the Lean 4.36 definitions.

- [ScaledRoot.lean](lachesis_verify/ExpLUT/ScaledRoot.lean) proves
  `Nat.sqrt ((a*2^64+b)*2^64)` for every pair of 64-bit words. The
  bracket in [RootMath.lean](lachesis_verify/ExpLUT/RootMath.lean) tracks
  alignment and both square bounds through 48 iterations. It accounts
  for carries, overflow checks and equality including the low product.
- [Lookup.lean](lachesis_verify/ExpLUT/Lookup.lean) uses 1–192 unsigned
  128-bit cumulative masses and any unsigned 64-bit u. The scaled rank
  is floor(total × u / 2^64). For a nondecreasing table of positive total,
  the zero-based index is the first strict upper threshold, including
  duplicate thresholds as in `CDT.Table.lookup`. Only equal high limbs
  trigger a low-word load. The trace still describes machine behavior for
  a zero total or unordered table. `LookupMemory` reduces backing to the
  fixed parameter, count, live pair and output footprint, with no table
  address wrap. It does not establish a probability law.
- The original limb probes discard flags. [Signed.lean](lachesis_verify/ExpLUT/Signed.lean)
  uses separate probes of the Q operators with Boolean input signs and
  errors. For signed raw result z, the stored magnitude is |z| modulo
  2^128, high word first. The sign is negative exactly for z < 0 and a
  nonzero wrapped magnitude. Either input error or |z| ≥ 2^128 sets bad.
  Multiplication uses signed truncating division by 2^64.
  [Division.lean](lachesis_verify/ExpLUT/Division.lean) proves division by
  induction with `LoopRefines.run` through 48 iterations of four restoring
  steps each. For nonzero divisor y, the signed result truncates x·2^64/y
  toward zero. Zero divisors produce two all-ones magnitude words, XOR
  sign and a set error flag.
- [Digits.lean](lachesis_verify/ExpLUT/Digits.lean) specializes
  `Compact.step` to radix 1024. The standalone probe centers x < q < 2^31
  and emits three two's-complement digits with ties rounded to an even
  quotient. Reconstruction applies when the centered input has absolute
  value at most 2^29. Reduction into all destination towers is open.
- [SamplerStep.lean](lachesis_verify/ExpLUT/SamplerStep.lean) checks
  separately compiled operations used in SampleG and LDL. The update
  requires signed 64-bit h and a, unsigned 64-bit w, |a|w < 2^64 and
  |h−aw| < 2^64. Scaling requires two nonnegative components and a
  nonnegative scalar with both raw products below 2^192.
- [LDL.lean](lachesis_verify/ExpLUT/LDL.lean) gives modular scalar-probe
  executions for arbitrary matrix size. `ldl_probes` includes pivot checks,
  normalization and the nested Schur updates. `ldl_factor_probes` includes
  scaled roots, column scaling and early invalid results. The loop control
  and array updates are Lean definitions.
- [SampleG.lean](lachesis_verify/ExpLUT/SampleG.lean) proves probe contracts,
  digit reconstruction and tape bounds through the lift and all digit
  steps for each row, tower and coefficient. `sampleg_towers` assumes
  successful bounded draws with explicit first-acceptance and cursor
  witnesses, representable intermediates and supplied CDT and mass functions.
  It does not establish table construction, failure probabilities or a
  sampling law. Neither modular proof identifies these operations inside
  a larger inlined PTX body.
- [PreActive.lean](lachesis_verify/ExpLUT/PreActive.lean) covers the setup
  status store and exit on a set bad flag for s. With three valid positive
  widths, the accepted path reaches the first Q64.64 square. The active
  sampler computes the tape offset i × size modulo 2^64, exact when
  count × size ≤ 2^64. It initializes local grid storage with twelve
  stores and performs five loads. `sample_grid_from_args` resolves initial
  arguments and replays local bytes. `grid_disjoint` separates these bytes
  across CTAs and lanes. The remaining setup and SamplePre computations
  and all nine streaming diagnostics still need active trace proofs.
  In the stream diagnostics, simultaneous failures can exchange the same
  flag (`preimage_check.cu`, `streamKernel`). Their shared flag needs an
  atomic safety proof. Claiming disjoint write addresses there would be false.

### Ring and production paths

- The Shoup contracts assume canonical operands, 2q < 2^64 and a factor
  floor(w × 2^64 / q). `pe_factor` requires q < 2^31, w < q, v < 2^64,
  r < q and vq + r = 2^64. The host supplies v and r.
- [Stage.lean](lachesis_verify/ExpLUT/Stage.lean) verifies array probes
  built with the same ring helpers. Launch one one-dimensional CTA, with
  one lane per element or pair. Butterfly arrays point at the two span
  halves. A drop assumes an odd d, canonical
  residues and a supplied inverse modulo q. For a permutation use odd
  k < 2n, n = 2^e, e ≤ 31 and disjoint buffers. `laneAddr_eq` and
  `lane_separate` require indices fitting 32 bits and nonwrapping addresses.
- [Production.lean](lachesis_verify/ExpLUT/Production.lean) uses the actual
  two `peDecode` entries, one CTA of 32 threads and logical count one.
  `decode_inactive` covers the other lanes. Lane zero subtracts the second
  public message and all four correction rows modulo the corresponding
  prime for each of 64 or 112 coefficients. It stores those phase words
  and an equal number of zero auxiliary words.
  [Dispatch.lean](lachesis_verify/ExpLUT/Dispatch.lean) checks the remaining
  dataflow, including register initialization, nonzero remainder divisors,
  and the final bit store. Its table supplies nonzero words modulo 2^64.
  The phase and suffix are linked by the following result.

### Exact production decision

[Formula.lean](lachesis_verify/ExpLUT/Formula.lean) builds expressions
from the actual tail instructions and checks structural equality with
two sequences of sign tests, centered drops and the final XOR.
[Radix.lean](lachesis_verify/ExpLUT/Radix.lean) proves that the last
nonzero balanced digit gives the centered sign. Applying this twice,
to the coefficient and its double, proves `radix_decodeZMod`. Write Q
for the product of the odd moduli and c for the CRT reconstruction of
the constant phase coefficient. The stored byte is 1 exactly when
`Q ≤ 4 * |c.valMinAbs|`, the predicate in
[decodeZMod](../../SigabaNeoStd/Lattices/Decode.lean) used by
[CompactCorrectness](../../AdvancedEncryption/PE/ExpLUT/Practical/CompactCorrectness.lean).
The statements mirror that definition across the Lean toolchain boundary.

[Decision.lean](lachesis_verify/ExpLUT/Decision.lean) applies the expression
proof in `decode_small_crt` and `decode_noisy_crt`. `crtByte_nearest`
also gives the nearest-half form. With a the absolute centered value
and H = ⌈Q/2⌉ the formula is ⌊(2a+H)/(2H)⌋ mod 2, rounding half ties
upwards on the magnitude. This specifies both rounding conventions.
The contract requires canonical inputs, each modulus d satisfying
2d < 2^64, valid pairwise inverses and high product factors, matching
modulus words and the actual phase residues at offsets 16i. It makes
no machine-word bound on Q.

[PEGrid.lean](lachesis_verify/ExpLUT/PEGrid.lean) checks the 28 dense PE
entries (289,548 decoded lines) across both profiles. `pe_grid_launch`
covers every physical lane in the rounded-up 32-thread geometry under
parameter backing and signed index bounds. `pe_grid_padding` gives a
complete exit for padded lanes. Active lanes reach the first job
instruction with the exact linear index. Beyond that point, only the
two decoders have full production proofs. The remaining job families
are Setup, Switch, Digits, Mul, Product, Helper, Lut, Factor, KeyGen,
Sample, Enc, Companion and Dec in each profile.

## Launch composition and remaining trust boundary

[Host.lean](lachesis_verify/ExpLUT/Host.lean) proves `dispatch_eq`,
`readback_before_wait`, `execute_eq` and `execute_law` under per-call
agreement and a joint tape coupling. [Launch.lean](lachesis_verify/ExpLUT/Launch.lean)
models the successful small-profile launch order with shapes (4, 24, steps)
and (7, 126, steps) for one or two steps. `serial_effect` and
`graph_serial` account for explicit waits. `graph_refines` and `graph_law`
still require a per-action simulation for the actual backend.

[Memory.lean](lachesis_verify/ExpLUT/Memory.lean) instantiates a synchronized
byte model for the scalar gather. Each valid launch resolves parameters
and heap bytes through `KLaunch.init` and `Env.elems`. `aut_events` proves
two consecutive gathers of 2^e slots, each implemented by 2^e one-lane
launches. Each wait publishes a little-endian store. The next gather's
input is derived from those stores. The final output can reuse the original
input. Neighboring source and destination buffers must be disjoint and
8-byte aligned in a single arena.

[StageMemory.lean](lachesis_verify/ExpLUT/StageMemory.lean) proves
`mul_block` for all lanes reading the same starting snapshot.
`aut_mul_block` uses a complete gather followed by a single admitted
multiplication block with 2^e lanes for e ≤ 10. Its inputs are the initial
source array, factors and precomputations. The gather's writes supply the
next data array and preserve the disjoint factor buffers.
[Publication.lean](lachesis_verify/ExpLUT/Publication.lean)
proves stability under other lanes' stores and order-independent byte
publication. `aut_mul_pipeline` carries that state through multiple
multiplication launches. [StageAccess.lean](lachesis_verify/ExpLUT/StageAccess.lean)
covers the array gather and in-place tower drops. `aut_dc_pipeline`
derives the result of rounding by the product of the odd dropped moduli
given the appropriate disjoint remainder arrays for each pass.

[NTT.lean](lachesis_verify/ExpLUT/NTT.lean) connects the stage probes with
one CTA per span, including both butterfly outputs. `ntt_transform`
and `ntt_forward_inverse` cover twist, descending DIF, ascending DIT,
scaling and untwist with read-only factor arrays supplied initially.
For n = 2^bits ≤ 1024, canonical input, ψ^(2n) ≡ 1 and n·invN ≡ 1
modulo q, `ntt_roundtrip` proves byte readback of every original word.
This uses the modular stage schedule. A correspondence with inlined
ring code in the dense PE entries remains open.

[PEMemory.lean](lachesis_verify/ExpLUT/PEMemory.lean) proves the graph
count bounds for both profiles and both step counts. Its source-level
layout assigns byte spans to lanes, including separate factor arrays,
target strides, draw slots and status flags. `pe_disjoint`, `pe_pending`
and `pe_wait` establish separation, read stability and publication for
an allocation of these arrays when mutable accesses are confined to the
lane's slice. The proof still needs a compiler layout and address
correspondence for the active PTX.

For the final two launches, `pe_small_readback` and `pe_noisy_readback`
start with the four producers' final row words and any ordering of
32 lanes, including padding. [DecodeMemory.lean](lachesis_verify/ExpLUT/DecodeMemory.lean)
derives every decoder input from published rows and the original message
and ring bytes in disjoint buffers. [DecodeLanes.lean](lachesis_verify/ExpLUT/DecodeLanes.lean)
proves launch admission, all 32 traces, resolved cross-lane separation
and readback at result byte offset 5120 or 8960. Computing the four row
images in `peDec` remains a premise.

### Trusted boundary

The formal results rely on the Lean kernel and its stated axioms, the
chosen definitions of Lachesis semantics and the mathematical contracts.
Linking to the files also trusts the front end, elaboration, external
comparisons, SHA-256 tools and verification scripts. Source and device
claims additionally require `nvcc`, `ptxas`, the CUDA runtime and driver,
successful allocations and waits, and GPU hardware conforming to the
model. The synchronized byte model does not establish whole-program
Lachesis `Prog.Safe`, weak-memory realizability, general barriers, CUDA
failure handling or end-to-end device equivalence.

## Axiom audit

Every exported theorem has an explicit `#print axioms` query. `verify.sh`
checks the source inventory, replays the queries against the built library
and records the results in `generated/axioms.log`. The audit permits only
`propext`, `Classical.choice` and `Quot.sound`. The current inventory
contains 185 exported theorems.
