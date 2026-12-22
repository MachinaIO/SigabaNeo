# ExpLUT PTX verification

The [serialized gate backend](verified_gate/README.md) uses a separate
PTX program and the same Lachesis model. Its parsed-source and full
four-stage proofs have their own build and audit. This report covers the
optimized dense and streaming programs and the standalone probes.

The standalone [Lachesis project](lachesis_verify/) decodes **65 distinct
entries**. Entry-to-exit proofs cover 21 scalar probes, five stage probes
and both production shapes of `peDecode`, `peSwitch`, `peDigits` and
`peHelper`. The production decoder proofs
include the exact CRT decision byte for both profiles. Active rejection paths
also exit in `setupKernel`, `RoundTile` and both `ApplyTile` entries. The graph
proof goes from a prepared heap through every grid to a CRT decision,
conditional on successful serial replay and explicit decoder checks.
The `peMul` proofs cover active suffixes under specified entry states.
Eight further production entries (`peSetup`, `peCompanion`, `peEnc` and
`peKeyGen`, both widths) have full grid proofs with word-circuit outputs.
The complete production arithmetic and success proof remains open.

| Obligation | Current result | Remaining boundary |
| --- | --- | --- |
| A-2 | The active byte and synchronized readback implement the centered CRT threshold. | Requires canonical phase inputs, matching table data and the checked artifact conditions below. |
| A-1 | Modular arithmetic and sampler proofs, dense guards, ApplyTile bounds and RoundTile center rejection and forced byte replay through exit on accepted inputs. | A successful replay and agreement with the arithmetic specification for every admissible input of each stream and the remaining dense entries. The original monolithic sampler continuations are also open. |
| A-3 | Conditional byte-backed execution of the four-stage launch graph, including every padded lane and host transfers, followed by certified CRT readback. | Successful replay on production inputs, host preparation from raw coins, cross-lane separation for earlier grids, and equivalence to the intended stage results. |

## Reproduce

Run from the repository root with Git, Bash, tar, Python 3, Elan, Lean
4.35.0, Lake, a C/C++17 toolchain, curl and CUDA 13.1 V13.1.80 (`nvcc` and `ptxas`) for PTX 9.1
and sm_89. A cold bootstrap also needs network access for dependencies and
the Mathlib cache. Set `LACHESIS_REPO` to a local Git clone containing
commit `bf40794a187f21ede9e3550bc983d5f448fa6117`. The script has a
machine-local default.

```sh
cd gpu/explut_pe/lachesis_verify
bash bootstrap.sh
bash verify.sh
bash full_replay.sh
bash separation.sh
```

Bootstrap extracts the pinned Lean package into the ignored `upstream/`
directory, obtains the Mathlib cache and compiles remaining dependencies
including FloatLib. A cold build involves over 20,000 Lake jobs. Subsequent
checks need only `bash verify.sh`. This assembles the recorded inputs,
builds Lean, checks the axiom inventory and decodes the PTX again. No CUDA
device is required. The replay harness uses the Linux Lean shared
libraries, Python 3 and a little-endian 64-bit C++ host ABI. Set `CXX`
to select a compiler. Native compilation accelerates external checks.
It supplies no Lean proof terms.

Each run includes eleven replay plans. Set `REPLAY_JOBS` to
control concurrency (default 6). To include the much longer 265-row
factorization, run the following in the same directory.

```sh
REPLAY_LARGE_FACTOR=1 bash verify.sh
```

The per-launch log is `replay.log` alongside the plans, host argument
images and expected outputs in `generated/replay-default/` or
`generated/replay-extended/`. The ABI checks live in
`generated/replay-checks/`. Fixtures use process addresses as simulated addresses and are regenerated
together. Only the PTX files have pinned digests.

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
The stream diagnostic entries each have one unguarded 32-bit GPU-scoped
relaxed global exchange of the value 1 immediately followed by exit.
The RoundTile and both ApplyTile prefixes and failure suffixes are
checked instruction by instruction. The dense PE entries contain no atomic operations.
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
  across CTAs and lanes. The remaining monolithic setup and SamplePre
  computations still need active trace proofs.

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
instruction with the exact linear index. See the entry-specific results
below for complete executions, numerical readback and arithmetic refinements.

### Production initialization, encryption and KeyGen grids

[InitSafe](lachesis_verify/ExpLUT/InitSafe.lean) exposes
`dense_init_steps`, `dense_setup_steps` and `dense_enc_steps`. These
compose with further steps by `Prefix.trans` and close with `Prefix.close`.
`dense_init_numeric` gives exact bytes for every destination on both
stored and snapshot views. The encryption proof feeds Enc's published
image into Companion. The KeyGen theorem covers its four-lane grid.
Sampler preparation, sampling and the other KeyGen jobs are separate.

| Grid | Active / launched, 4 limbs | Active / launched, 7 limbs | Static cases incl. control variants |
| --- | ---: | ---: | ---: |
| Setup | 36 / 64 | 147 / 160 | 183 |
| Companion | 2,304 / 2,304 | 7,056 / 7,072 | 9,360 |
| Enc | 36 / 64 | 147 / 160 | 1,464 |
| KeyGen | 4 / 32 | 4 / 32 | 16 |

[InitCheckAll](lachesis_verify/InitCheckAll.lean) evaluates the static
`codeReady` premise on the eight pinned decoded entries (11,023 cases).
This native computation is external to the kernel. The Lean theorems
also require the specified fuel and [input](lachesis_verify/ExpLUT/InitBytes.lean)
conditions, including fresh private space, heap layout, initialized read
windows, nonzero moduli and the KeyGen program length. The numerical result
is an operation-by-operation word circuit. Modular sum, difference,
Shoup product and reciprocal blocks have arithmetic lemmas under their
operand conditions. Identification with independent full ring expressions
requires a further proof.

### Active replay and shared failure word

[Replay.lean](lachesis_verify/ExpLUT/Replay.lean) proves `replay_lane`.
If replay succeeds, there is a Lachesis `Run` from `Env.start` to an
exit event ending with PC equal to the code length. The same trace has
a fault-free `Valid` and `Forced` witness at every step. For loads and exchanges,
determinacy assumes the same read record. The proof also identifies the
final byte map with a fold over all emitted events. The sparse
register file is related to `TState.set` in Lean. Loads use `Env.elems`,
including vector alignment, and assemble numeric values from the latest
little-endian bytes or `KLaunch.init`. Stores update all resolved bytes.
Missing inputs, unspecified ALU results, unsupported instructions and
exhausting the budget (four billion steps per lane in the fixtures)
fail the check. Replay success for all admissible arguments remains open.

[StreamApply.lean](lachesis_verify/ExpLUT/StreamApply.lean) proves
`apply_tile_reject` for an active lane with `first + i ≥ N`. It covers
both branches, including the check before subtraction. The only global
event is the exchange. The failure blocks start at PC 1034 for N = 16
and PC 1033 for N = 32768. In the same file, `round_tile_bad_center`
covers an active lane with the real component's error byte set to one.
It reads both magnitude words and the sign and error bytes, branches to
PC 504 and exchanges the flag before exit. It needs no table or tape
data.

[StreamFlag.lean](lachesis_verify/ExpLUT/StreamFlag.lean) proves
`stream_exchange_exit` for the actual atomic instruction and return,
including the returned old value. `stream_exchange_bytes` checks the
four-byte update via Lachesis `Upd.eval`. On the projection to the
common flag, `stream_flag_order` starts at zero and permits any ordering
of the lane outcomes. If no lane fails, the flag stays zero and the
projected trace is empty. Otherwise the first writer reads zero and
each later writer reads one.
[FlagTrace.lean](lachesis_verify/ExpLUT/FlagTrace.lean) proves
`stream_flag_trace` for complete byte histories including ordinary
loads and stores between exchanges. The premise classifies actual
events and excludes ordinary stores overlapping the flag. Deriving
this non-overlap from arbitrary stream arguments and proving
weak-memory safety remain open.

[ReplayChecks.lean](lachesis_verify/ReplayChecks.lean) exercises the
decoded instructions with initial bytes and argument blocks from
[ReplayFixtures.cpp](lachesis_verify/ReplayFixtures.cpp). Within a plan, CPU and PTX
start with the same input bytes and run separately. Checks of stores require actual
written bytes even if the expected value is zero. The fixture generator
uses the host operators from the corresponding source tree.

| Stream entry | Decoded lines (16 / 32768) | Concrete checks |
| --- | ---: | --- |
| RoundTile | 510 shared | One shifted center and two invalid centers in the same CTA, plus 16 successful rounds after each inverse transform |
| ApplyTile | 1039 / 1038 | All strided output components for the last spectral slot |
| TransformRows | 1443 / 1443 | Forward then inverse on the published buffer, every real and imaginary field after each pass |
| FactorTile | 1860 / 1860 | All numeric fields of the factor matrix, including the upper triangle |
| GadgetTile | 3012 / 2379 | All strided signed output digits for the input prime minus one |

The 126-row factorization publishes its output directly to ApplyTile.
The extended run does the same for 265 rows. The default 32768-point
ApplyTile plan starts from the host factor matrix instead. Both
TransformRows plans pass their inverse output directly to RoundTile.
Each stream plan includes all padding lanes. Successful tiles require
an untouched flag. The factor buffer has initialized padding, matching
the zero-filled host allocation. A test with no initial bytes failed
at PC 1513 in both factor entries on the 16-bit padding load. The
fixture does not assume that every byte of a C++ object is a live
numeric field.

Both dense plans run lane zero of Setup, Switch, Digits, Mul, Product,
Helper, Lut, KeyGen, Sample, Enc and Companion in order on one heap.
The check samples the declared outputs of these lanes and compares
the host projection of the first published Setup anchor against C++. The plans
exercise the empty-tape rejection in Sample and intentionally continue
with diagnostic inputs. Each profile also has a separate Factor plan
for lane zero covering the full embedded trap and factor fields. The
dense plans end with all 32 physical lanes of Dec
and all 32 of Decode. The complete row array, phase array and decision
byte are compared to C++. The result allocation starts with no
initialized bytes. Before Decode, the checker tests both `rowsReady`
and `Dense.ready` on the actual bytes. These plans provide concrete
differential evidence
for active bodies. They omit most active lanes and host actions of
the production schedule and do not establish PE correctness or a law
for the draws.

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
This uses the modular stage schedule. The inlined production proofs
below use explicit 16-point transforms. Identifying all of them with
source-level ring operations remains open.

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
and readback at result byte offset 5120 or 8960. These statements take the four
row images as premises.

[ReplayGraph.lean](lachesis_verify/ExpLUT/ReplayGraph.lean) adds
`replay_publish`, `replay_schedule` and `replay_append` for lists of
decoded launches sharing one allocation list. Each lane starts with
fresh registers. At each wait only heap bytes persist. `replay_transfer`
and `replay_fresh` cover written heap bytes and fresh parameter and
local locations. The caller specifies the lane order. The model
serializes the selected lanes. Arbitrary lists may omit lanes. The
production graph below fixes the list to cover the entire grid.

[ReplayDecode.lean](lachesis_verify/ExpLUT/ReplayDecode.lean) proves
`replay_small_crt` and `replay_noisy_crt` from a successful producer
schedule starting with an empty store map. The Boolean `rowsReady`
checks that every byte in all four rows was stored and the auxiliary
towers are zero. The row field is rebuilt directly from these stores.
`replay_rows` proves that publishing this image again is the identity.
The existing exact CRT proof then applies to the absolute-address
snapshot of the replay heap, under its canonical input, buffer, table
and code conditions. This bridge allows arbitrary producers satisfying
the checks. It leaves open the derivation of the row formula from
the actual key and ciphertext and the proof of successful replay on
every valid production input.

### Conditional execution of the four-stage graph

[PEPipeline.lean](lachesis_verify/ExpLUT/PEPipeline.lean) specializes
the byte interpreter to `Launch.lean`. Theorems `dense_split` and
`dense_prefix` use the concatenation of Setup, KeyGen, Enc and Dec,
with the last Decode grid handled by `DecodeBlock`. Each preceding
grid is built from the job, profile, stage and address layout. It
uses consecutive physical lane numbers from zero through the end
of the padded grid. The storage map starts empty and overlays the
initial allocations. No later grid supplies an independent load oracle.

The model starts from a prepared input image. Random values that the
host creates independently of grid output, program data, roots, scales,
sample reservations and configuration tables must already be in their
ABI locations. Setup preparation and finish, and Enc preparation, are
identity steps on this image. Moving those host writes to the initial
image requires their buffers to be independent of preceding accesses.
The model copies the saved offline branch, initializes the online state
and copies the master trap to all four sampler inputs. For each setup
anchor it computes the host projection by dropping auxiliary towers
using the stored anchor words and ring inverses. The status checks
require all 16 factor and four sample success bytes in the store map
(`dense_status`). A missing byte, bad status or failed lane stops the
graph. These transitions model successful synchronization.

[Admission.lean](lachesis_verify/ExpLUT/Admission.lean) proves
`replay_admits`. The interpreter checks the actual launch directives,
cluster configuration, parameter sizes and grid bounds. The sufficient
layout conditions require disjoint simulated allocations above the
generic local window, bounded by 2^64, and no declared global variables.
Under these conditions the launch satisfies Lachesis `KLaunch.Admits`.
The graph checks admission at every grid preceding Decode. The
`DecodeBlock` proof supplies admission for the last grid.

[DenseLane.lean](lachesis_verify/ExpLUT/DenseLane.lean) proves
`dense_lane`. Given a successful prefix and linkage of the catalog to
the named decoded sources, any selected physical lane has a complete
Lachesis run. The witness includes the earlier jobs and lanes that
produced its starting bytes and the history after it. The theorem
applies to active and padding lanes.

The final phase input is reconstructed from the snapshot, with all row
bytes required to be stored. The Boolean `Dense.ready` checks the
decoder source bytes, canonical ranges, alignment and separation from
the result. Theorem `dense_ready` derives `DecodeBuffers` and
`PhaseInput.Canonical` from these checks. Under successful prefix
execution, those checks and the remaining code, pointer and CRT table
conditions, `dense_small_crt` and `dense_noisy_crt` give the complete
serial history and the centered CRT byte at offset 5120 or 8960.
The decoder uses a single arena over the same absolute-address image.

[GraphChecks.lean](lachesis_verify/GraphChecks.lean) compares the grid
sequence, kernel names, thread counts, argument fields and status offsets
against [GraphABI.cpp](lachesis_verify/GraphABI.cpp), which computes
addresses using C++ fields. The counts below describe the schedule.
The metadata check does not execute those lanes.

| Limbs | Program steps | Grids | Active lanes | Padding lanes |
| ---: | ---: | ---: | ---: | ---: |
| 4 | 1 | 48 | 9029 | 475 |
| 4 | 2 | 88 | 15653 | 763 |
| 7 | 1 | 48 | 26531 | 861 |
| 7 | 2 | 88 | 45683 | 1549 |

### Dense replay and access separation

`full_replay.sh` translates the decoded production instructions to
native code for an external differential test. Each of the three one-step
fixtures (legacy four-prime, seven-prime and noisy seven-prime) carried
one heap through all 48 grids and returned the expected bit 1. The
default Lean checks replay Setup and the final Dec and Decode grids
from saved snapshots for each fixture. These are six replay segments.

`separation.sh` checks the same fixtures and their two-step XOR schedules.
The six native tests passed 408 grids with 169,110 active and 6,058
padded lanes, comparing 344,296,062 bytes with host results. Each
grid tracked ownership of every touched byte and allowed shared reads.
All five deliberate overlap tests were rejected, including a store
following reads from multiple lanes. The Lean ABI checker validated the
six launch manifests. The native access checker and comparisons are
external tests. They do not prove separation for arbitrary tapes.

### Input-dependent production execution

[ProgressReplay.lean](lachesis_verify/ExpLUT/ProgressReplay.lean) connects
instruction certificates to `Checked.drive`. A potential decreases at
each internal instruction. A bound on its increase at memory operations
and the number of events gives sufficient fuel. The proof also checks
the chronological byte commitments. [ReplayBytes.lean](lachesis_verify/ExpLUT/ReplayBytes.lean)
relates these to aligned, covered byte spans in the actual heap.
Where part of a body is masked for the ranking check, the path proof
must exclude those instructions. Execution uses the original body.

The following grid theorems construct successful `Checked.job` results
for either dense profile. Each requires the specified decoded kernel,
positive grid size, a well-formed heap, fresh named bytes, the fuel
bound, and the grid's `Inputs`. These describe the fitted packet, legal
counts, canonical operands, table values and aligned memory layout.
The proofs include padding lanes and give exact output bytes, preservation
outside the output, successful serial replay and the synchronized
reordering result.

| Theorem | Operation | Sufficient fuel per lane |
| --- | --- | ---: |
| [`dense_switch`](lachesis_verify/ExpLUT/SwitchGrid.lean) | 16-point twisted DIF, source-slot permutation, inverse DIT, normalization and untwist | `(6+217*L)*3001` |
| [`dense_digits`](lachesis_verify/ExpLUT/DigitGrid.lean) | Center, select a balanced base-1024 digit with ties to even, lift to each modulus and transform | `(22+289*L)*3001` |
| [`dense_helper`](lachesis_verify/ExpLUT/HelperGrid.lean) | Accumulate `6*L` transform products of helper polynomials and digits, with the prior destination added in online mode | 10,550,000 |

[DenseDecoder.lean](lachesis_verify/ExpLUT/DenseDecoder.lean) proves
`dense_small_decoder` and `dense_noisy_decoder`. Given a successful
checked prefix and the code, CRT data, buffer and fuel conditions, they
derive checked decoder success, phase publication and the decision byte
on the replay heap for arbitrary lane orders. The prefix success
hypothesis remains.

For `peMul` the result starts inside the lane. In the four-limb profile
[`mul_four_sum`](lachesis_verify/ExpLUT/SeedFormula.lean) starts at PC 39
with the decomposed lane and pointers specified in `Column.Entry`.
It checks the accumulator clear, 64 register loads, all 24 reductions,
inverse transform, zero padding, stores and exit. The 52,477 accesses
consist of 193 initial events, 2,146 per reduction and 780 final events.
9,600,000 fuel suffices. `Projection.Sequence` fixes the index and
propagates the computed accumulator and packet. `Projection.Data`
specifies the compact input, tables and digit bytes at each index. The
result uses the modular sum of the 24 frequency products. Each compact
coefficient is scaled in eight moduli and reduced to four by centered
division. `projection_integer` identifies all four rounds with successive
nearest divisions when the scaled residues represent a common integer,
the dropped moduli are odd and the inverse entries satisfy the indicated
congruences.

For either profile [`stage_success`](lachesis_verify/ExpLUT/MulStageSuccess.lean)
starts after conversion in the last reduction at PC 712 or 613. From
the converted polynomial, prior accumulator, register state and table
inputs, it covers the forward transform, pointwise update, inverse
transform, publication and exit with 9,650,001 fuel. `stage_update`
and `stage_memory` apply at any legal index. The four-limb entry through
PC 38, the seven-limb conversion and outer loop, padding lanes and
whole-grid multiplication remain open. [GridDecode.lean](lachesis_verify/GridDecode.lean)
compares the decoded production templates, including the proved suffixes.
The external comparisons bind the templates to the files.

### Whole-kernel register flow and memory preconditions

[FlowPlan](lachesis_verify/ExpLUT/FlowPlan.lean) checks a candidate mask for
every program counter against the instructions from the decoder. The solver
uses reverse sweeps. The proof checks the resulting masks on every edge
and requires no convergence assumption. The two sampling joins in each `peSample` use
[conditional register facts](lachesis_verify/ExpLUT/FlowFacts.lean). For
example, a failed draw can reach the join without a sample register. The
predicate guarding the use of the sample forces the failure branch in
that case. The checker tracks copies, comparison polarity, and the
lifetime of reused predicate registers. It rejects an absent justification
at a join.

* `Flow.verified_registers` quantifies over every launch, CTA, lane and
  state reached by any finite sequence of nonterminal Lachesis steps.
  The next instruction is in bounds, reads initialized registers and has
  a determinate ALU result whenever it is an arithmetic instruction.
* `Flow.reached_progress` derives issue and publication of that instruction
  on the sparse replay machine, including exact vector loads and stores,
  when each accessed address resolves and every byte read is initialized.
  These are genuine preconditions. The statement alone supplies neither
  a termination argument nor ownership of those bytes.
* `GridDecode.lean` checks the executable premises for both limb counts of
  `peSwitch`, `peDigits`, `peProduct`, `peLut`, `peFactor`, `peSample`,
  `peEnc` and `peCompanion` (16 entries, 160,220 instructions).
  Ten negative controls cover a mismatched graph, an undefined source,
  a branch outside the body, an unspecified bit-field position, and the
  loss of the sampler's conditional facts for each limb count.

[FlowProjection](lachesis_verify/ExpLUT/FlowProjection.lean) and
[FlowSimulation](lachesis_verify/ExpLUT/FlowSimulation.lean) retain every
memory operation, all register dependencies of addresses and selected
branch conditions. Both successors of every other visible branch must
satisfy the continuation. Each suppressed instruction decreases a
checked distance to the same retained instruction. `Flow.Safe.drive`
charges those steps against the original `Checked.drive` budget.
The two 2,266-instruction `peFactor` bodies validate against the same
409-node graph with profile-specific constants. It includes all 204
static memory operations. The projected proof tracks the 18 populated
bytes of each 24-byte private value, aligned field bounds, and early
error exits. `Flow.factor_root` accounts for the counter wrap during the
48 two-bit iterations. [FlowFactorControl](lachesis_verify/ExpLUT/FlowFactorControl.lean)
composes 16 input coefficients per trapdoor entry, Gram accumulation,
all pivots, column division, triangular updates, diagonal normalization
and failure branches through exit. `Flow.factor_control` gives a conservative
2,400,000,011-step bound per active lane. `Flow.factor_padded` uses 12
steps. Application to actual input bytes requires the `Runner` memory
invariants and the validated graph. The projection bounds execution and
accesses. Each numerical output still requires a value refinement.

### Byte separation and reordered publications

[ReplaySeparation.lean](lachesis_verify/ExpLUT/ReplaySeparation.lean)
treats a read or write as a single event over its entire ordered list
of locations. Reads check their little-endian values against the overlay
with fallback to the launch image. A weave preserves each lane's ordered
projection, including repeated local writes and reads.
[ReplayTransport.lean](lachesis_verify/ExpLUT/ReplayTransport.lean)
selects trace witnesses for a duplicate-free order and reconstructs
publications in any permutation.
[ReplayBridge.lean](lachesis_verify/ExpLUT/ReplayBridge.lean) uses the
actual Lachesis `StepOut`, `Run`, forced `RunBy`, exit, PC and fault
conditions. The representation observes the sparse map at every heap
and named byte. The recovered publications have equal stored bytes and
snapshots without requiring the same hash table representation.
`replay_interleaving` also constructs a real `Replay.event` fold for
any weave of the chosen records.

[DenseLayout.lean](lachesis_verify/ExpLUT/DenseLayout.lean) specifies the
output fields of all 13 prefix families and the decoder. Under the
supported shape, array bounds and separation of the sampler and key
regions, `dense_allocated` proves their width, stride and disjointness
conditions. `GraphChecks.lean --fields` checks the declared base, stride,
width and count against C++ fields in all four schedule variants.
[DensePublication.lean](lachesis_verify/ExpLUT/DensePublication.lean)
projects successful raw events, including grouped vector components,
with a per-byte policy. A heap store must be owned by its lane. Reads
may also touch bytes outside every mutable slot. Named writes must be
private to the current block and thread. Shared parameters are read-only.
[DenseHistory.lean](lachesis_verify/ExpLUT/DenseHistory.lean) carries
these observations through host copies, status checks, projection and
packet formation. `dense_permuted` gives a concrete history with the
same heap and decoder input for arbitrary per-grid orders, conditional
on prefix success and footprints of reachable runs.

[DenseChecked.lean](lachesis_verify/ExpLUT/DenseChecked.lean) adds an
executable alternative for discharging those conditions. It uses
`Replay.issue` and `Replay.publish` directly and checks each emitted
byte before advancing. It accepts weak numeric reads, weak writes and
exit, with an empty unit list. The decoder allows only lane zero to
touch heap bytes. For either supported profile and BP length,
`checked_full` proves that success of `Checked.run` implies success of
the uninstrumented prefix and decoder on the same output maps, as
well as publication under arbitrary lane permutations. The proof
requires no separate footprint hypothesis. These are results about
synchronized records. They do not assert arbitrary PTX weak-memory
realizability or termination of the executable for every input.

### Single-heap replay

After building the library and native replay dependencies, use
`FULL_XOR=1 bash full_replay.sh` to generate all six fixtures, or omit
the environment variable for one-step fixtures only. From the
verification directory, run `bash replay.sh --prefix full PROFILE` for
`Dense.executePrefix` and the decoder, or
`bash replay.sh --prefix checked PROFILE` for the instrumented execution.
Select `legacy4` (the default), `small7` or `noisy7`, optionally prefixed
by `xor-` for two steps. The launcher loads local compiled dependencies
in import order. The entry-point library is `ExpLUT.DenseChecked:dynlib`.
Both use the Setup allocation image, empty branch buffer and immutable
sampler tape. Only the final comparisons read expected row, phase and
bit images. No intermediate grid output is injected. The `pilot` and
`checked-pilot` modes stop after the first multiply lane. The
`checked-sample`, `checked-enc` and `checked-tail` diagnostics use
checkpoint inputs. The `controls` mode exercises positive and negative
footprint examples without launching kernels.

The legacy4 one-step fixture (seed 1584, input 10, message 1) completed
all 47 prefix grids and the decoder on one heap with the original
executable. That covers 9,029 active lanes and 475 padding lanes.
The 4,096 row bytes, 1,024 phase bytes and decision byte matched the
host images. The decision was 1. This is a concrete execution, separate
from the proof of the instrumented checker's success implication.

The instrumented checker also completed both legacy runs. Each loaded
13 entries and 13 allocations. Both returned the host row, phase and
decision images, 5,121 bytes in total per run. One step took 1 h 31 min
24 s for 48 grids (peak RSS 3,426,256 KiB). Two steps took 1 h 31 min
48 s for 88 grids (peak RSS 3,801,880 KiB). Both processes exited zero.
The two-step fixture is unauthorized, so this checks byte agreement only.
The seven-limb `small7` pilot matched 1,994,496 bytes after Setup,
switching and digit decomposition and reached the first multiply lane.

Open obligations include deriving the initial image from raw tapes,
showing successful replay for permitted inputs, linking each body's
stores to the intended arithmetic, proving the host transitions agree
with the source, and proving that every permitted compiled execution
passes the footprint check. The conditional CRT result does not imply that an
authorized ciphertext decrypts to the original message.

### Trusted boundary

The formal results rely on the Lean kernel and its stated axioms, the
chosen definitions of Lachesis semantics and the mathematical contracts.
Linking to the files also trusts the front end, elaboration, external
comparisons, SHA-256 tools and verification scripts. The differential
runs additionally trust the Lean runtime, compiled checker, host compiler,
ABI and C++ reference for their reported comparisons. Source and device
claims additionally require `nvcc`, `ptxas`, the CUDA runtime and driver,
successful allocations and waits, and GPU hardware conforming to the
model. The synchronized byte model does not establish whole-program
Lachesis `Prog.Safe`, weak-memory realizability, general barriers, CUDA
failure handling or end-to-end device equivalence.

## Axiom audit

[Audit.lean](lachesis_verify/Audit.lean) checks import coverage and runs
`Lean.collectAxioms` over every declaration in every local library module,
including private and auxiliary declarations. The 312-module audit checked
24,499 declarations, including 17,718 theorem declarations. The only
permitted axioms are `propext`, `Classical.choice` and `Quot.sound`.
`verify.sh` also replays 646 explicit theorem queries outside the nested
`Init*` modules. It records both reports in `generated/library-audit.log`
and `generated/axioms.log`. [InitAudit](lachesis_verify/InitAudit.lean)
provides a separate inventory of the 61 word-circuit modules.
