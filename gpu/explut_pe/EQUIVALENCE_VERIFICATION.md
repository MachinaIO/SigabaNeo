# ExpLUT PE implementation and equivalence

**Partial verification.** The standalone programs run on the CPU and GPU.
Lean proves exact replay and fair-tape laws for the mathematical core.
For all three profiles, every authorized tape either aborts at an upstream
stage or returns the original bit. The proof covers arbitrary supported
branching programs and all the retry policies below.
The [serialized gate backend](verified_gate/README.md) proves the full
four-stage relation for a parsed PTX kernel under Lachesis semantics.
The optimized dense and streaming CUDA kernels still have open proof
obligations at the PTX boundary. All small-profile
regressions pass. The full calendar CUDA fixture completed all 2,560 branch
visits and both authorized messages decrypted correctly. The host/device
calendar log comparison covers the smoke fixture only.

## Standalone implementation

[explut_pe_core.cuh](explut_pe_core.cuh) provides the four methods of
`explut::pe::PE<L,M>`. It uses managed memory on CUDA, explicit synchronization
after each launch and the same job operators on the CPU. Setup samples the
trapdoor and the public matrices from words. Key generation evaluates the
public BP, samples the extension, solves each residual with the fixed-point
preimage sampler and checks each equation. Encryption builds the compact
ciphertext with no predicate input. Decryption evaluates the ciphertext with
the cached public matrices and contracts the anchor, helper, compressed and
output blocks. The identity extension contributes zero.

The reference for these choices is the local mxx checkout at
`1ddf8d93ce471bb9fec31de179604b6c613d8115`, in particular
`crates/pe/src/{setup,keygen,encryption,decryption}.rs` and
`crates/exponent-lut/src/rns_bgg/encoding/dynamic.rs`. This is a standalone
variant. Public matrices come from direct draws, the encryption secret is
ternary and there is no mxx hash expansion, artifact store or wire format.
The original Rust launcher remains separate. The dense PE engine supports
`small` and `smallNoisy` at N = 16, radix 2, W = 4, one or two BP steps and
two binary attributes. The calendar schedule is separate and described below.

### Reproduce

From the repository root, with CUDA 13.1, Python 3 and a C++17 compiler,

```sh
lake build
lake --dir AdvancedEncryption build > /tmp/explut-advanced.log 2>&1
python3 gpu/explut_pe/audit_equivalence.py /tmp/explut-advanced.log
python3 gpu/explut_pe/profiles.py
make -C gpu/explut_pe ARCH=sm_89 test cuda preimage-test preimage-cuda preimage-ptx
make -C gpu/explut_pe ARCH=sm_89 pe-test pe-cuda pe-ptx pe-ring-test
make -C gpu/explut_pe ARCH=sm_89 gpu-test preimage-gpu-test pe-ring-gpu-test
make -C gpu/explut_pe ARCH=sm_89 pe-compare
make -C gpu/explut_pe ARCH=sm_89 pe-stress
make -C gpu/explut_pe ARCH=sm_89 pe-calendar-test pe-calendar-cuda pe-calendar-ptx pe-calendar-compare
gpu/explut_pe/build/calendar-sm_89 --calendar-edge
gpu/explut_pe/build/calendar-sm_89 --calendar-sample
# Long end-to-end run
CALENDAR_SPILL=1 ARCH=sm_89 gpu/explut_pe/run.sh pe-cuda calendar run
(cd gpu/explut_pe/lachesis_verify && bash verify.sh)
git diff --check
```

At the joint statistical comparison checkpoint, AdvancedEncryption
completed 11,387 jobs. The log audit covered 95 exported theorems and
eight definitions. An independent traversal with `Lean.collectAxioms`
checked 7,740 theorem constants in 370 Practical modules, including the
nested scalar, gadget, convolution, stability, reliability and correctness proofs. The separate Lean 4.35.0
Lachesis project built 20,763 jobs and passed 226 theorem checks,
65 distinct entry decodes and eleven byte replay plans. Four host-schedule
theorems are shared between the projects. Every checked dependency list was
a subset of `propext`, `Classical.choice` and `Quot.sound`. The source scan for
proof placeholders and new axioms and `git diff --check` passed.

See [Lachesis verification](LACHESIS_VERIFICATION.md) for the first bootstrap,
regeneration and exact entry coverage. The standalone executable accepts
no argument for packed XOR, `--padded-one-step` for the fixed-address
one-query predicate and `--padded` for fixed-address XOR. The largest padded
test reserves 437,161,984 64-bit words for setup alone.

### Observed behavior

On the local RTX 4080 SUPER, all three host and device logs matched, including
word counts and 64-bit FNV-1a digests of the public and master keys, predicate
key with cache, ciphertext and phase. The test generator starts at 1584.
Digest equality is regression evidence. It does not establish equality on
all tapes. Each row below covers both messages and two unauthorized calls
per profile. The one-step predicate rejects a zero first symbol. XOR rejects
unequal symbols. An unauthorized output is an unrestricted bit.

| Tape and predicate | Authorized small | Authorized smallNoisy | CPU/GPU agreement |
| --- | --- | --- | --- |
| Packed XOR | 2/2 | 2/2 | Yes |
| Padded one-step | 2/2 | 2/2 | Yes |
| Padded XOR | 2/2 | 2/2 | Yes |

The original four-prime layout passed the preimage checks but failed
padded XOR on both authorized messages. Its largest absolute centered
error was about 4.77 × 10³⁵, above floor(q/4) ≈ 3.32 × 10³⁵.
`build/pe-check --legacy-four-prime` preserves that negative control
(exit 1). The current `small` shares the seven-prime q and p bases,
21 digits, 126 left columns, sampler width and key cutoff of `smallNoisy`.
Only the fresh error settings differ. Compact expansion still rounds.
An instrumented host replay measured absolute errors about 4.46 × 10³⁶
and 1.50 × 10³⁶ on `small` against floor(q/4) ≈ 4.11 × 10⁶².
The two matching CPU/GPU padded XOR phase digests are
`010118e8068342a1` and `06ac6d48b565fe60` for `small`, and
`d8e01452633c09a9` and `25500eecda1fdd77` for `smallNoisy`.
These tests establish no universal correctness bound.

[pe_ring_check.cu](pe_ring_check.cu) passed 32 dense N = 16 cases on each
of three prime bases on both devices. The full N = 32768 calendar product,
automorphism, downscaling and 30 Dc weights were checked on the host.
The existing preimage tests passed and the PTX audit found no f32, f64
or forbidden carry-chain instructions in 11 sampler and 28 PE entries
including their emitted device functions. SHA-256 of the PE translation
unit was `27df74f7e864aea990dd0f26ed899291c3e74d96ee52ed6b88f471497af1fd4b`,
identical in the Make and Lachesis builds.

### Calendar streaming verification

[The streaming engine](explut_pe_stream.cuh) instantiates N = 32768,
15 + 15 towers, 30 digits, 295 anchor columns, radix 16, 256 group
elements and 45 helpers. It retains 16 low-digit parents on the host and
expands one compact component across 60 columns on the device. Each
high-digit package serves all 16 parents. Each step visits a root, 15
low-digit branches and 240 high-digit branches. EvalPK runs two steps,
and EvalCT runs two for each of four ciphertexts with shared public rows.
That gives 512 public and 2,048 online branch visits. The full
compact ciphertext alone would require 452,984,832,000 bytes at four
bytes per residue. Instead, the Enc producer supplies encrypted tiles
to EvalCT, which recomputes public branch matrices. Dec contracts the
extension rows from replayed key coordinates. The date BP uses states
0 through 7 with index state + 8 × symbol.

[Calendar ring](calendar_ring.cuh) uses packed 32-bit residues. CUDA
uses two shared-memory NTT passes and 32-bit Shoup factors derived from
the upper word of the reference reciprocal. The projection specializes to
the checked decreasing calendar primes. Products accumulate at most 295
pairs of 24-bit residues before a single reciprocal reduction. Device
tiles use the CUDA stream-ordered allocator. Small read-only ring and CDT
tables use managed memory. [Calendar sampler](calendar_sampler.cuh) stages 256
frequency slots per tile, reuses packed lower triangles and works with
Q64.64 FFTs, LDL factors and integer CDT draws. A pinned host tile
stages the dense factors for eight perturbations at a time. Two cached
trapdoor towers suffice for the bounded signed lift. Every sampled preimage
is checked against the original target in all q towers. The harness uses
deterministic indexed regression coins. The uniform public matrices are
sampled directly in NTT order. These choices and the FFT truncations
require separate refinement proofs.

#### Profiling and regression checks

The baseline Nsight Systems trace on the RTX 4080 SUPER attributed
30.81 s (57.9% of kernel time) to the forward 15-tower butterflies
and 9.93 s (18.7%) to projection. The 16,415 synchronization calls
included time waiting for these kernels. They are not an additional
53 s of work. The optimized single edge still expands all three rows,
whereas the full evaluation amortizes the high-digit work over 16 parents.

| CUDA 13.1, sm_89, RTX 4080 SUPER | Observed result |
| --- | --- |
| CPU/GPU smoke | Identical logs, 1,024 date pairs, sampler digest `fa76c55b5df9c2db`, PE digest `15f90e2bae39cdc7` |
| Original full switching edge plus LUT | 55.13 s, digest `fa9ed4766e8dbcf1`, 7,219,445,764 bytes peak live PE tiles |
| Batched full switching edge plus LUT | 11.17 s, same digest, 5,744,885,764 bytes peak live PE tiles |
| Dense Setup and sample | 82.82 s, all 32,768 slots factored, preimage digest `71e0ed779d94375d` |
| Calendar PTX | 39 entries, zero f32/f64 and forbidden carry-chain instructions, SHA-256 `db61169388910f10289bcc7fc0d1cefafa41d5491ea2dd7f01c870747c6374b3` |

The component timings above were taken during optimization before
adding optional file backing. The first in-memory end-to-end attempt
verified 144 rows before a system-wide host OOM kill at 67,139,776 KiB
process peak RSS. The next run used `CALENDAR_SPILL=1` from Setup and
stored 36,957,061,120 bytes of lower triangles and 19,797,114,880 bytes
of key rows in temporary files. All 256 preimage equations passed.

#### Full calendar run on the RTX 4080 SUPER

On 2026-12-21, the driver completed in **56 min 23.15 s** including
the build and audit. GNU time reported 24,061,428 KiB peak process RSS.
The peak process GPU memory observed using `nvidia-smi` at 100 ms
intervals was **10,548 MiB** across 33,592 samples. Shorter peaks may
have been missed. The allocator recorded 10,534,256,644 bytes of live
PE tiles at its high water mark, excluding spectral allocations, ring
tables, pool slack and CUDA overhead.

| Stage | Wall time (s) |
| --- | ---: |
| Setup | 1.885509 |
| KeyGen including EvalPK and key digest | 1,124.518571 |
| Enc, four producers plus streamed work | 108.843362409 |
| Dec, four ciphertexts excluding streamed Enc | 2,133.838572591 |
| Sum of stages | 3,369.086015 |

The synchronized Dec batch took 2,242.677441 s including 108.838868409 s
inside Enc callbacks. The separate producer and message-block checks
took 4,494 µs combined. The stage split subtracts callback time from
the batch and adds it to Enc. Setup, KeyGen, producer and batch timers
report whole microseconds. Callback timers report nanoseconds. These
are measured wall times with synchronization overhead. The four Dec
calls share the public projection and extension replay in one batch.

Setup seed 1584 gave public-anchor digest `82cb2e829c3d2f05` and master
digest `74363b4a1b20f3d2`. KeyGen seed 1591 gave signed-anchor digest
`252fef364b125a6e`. Calendar digests apply the 64-bit FNV-1a update to
each whole element, unlike the dense small fixture's byte digests.

| Enc seed | Date | F | m | Dec | Message block | Phase |
| ---: | --- | ---: | ---: | ---: | --- | --- |
| 1600 | Feb 29 | 0 | 0 | 0 | `2a5b463da8a8a421` | `36b4e55941922448` |
| 1601 | Feb 29 | 0 | 1 | 1 | `d6c8c9963a7d0c1f` | `888a86688a347ad0` |
| 1602 | Feb 30 | 1 | 0 | 0 | `16eb53a39b250ee9` | `b6377fc691d88141` |
| 1603 | Mar 16 | 1 | 1 | 0 | `2a066f0fbb05354a` | `2e8dfc770bb22eab` |

The two authorized errors below are the centered constant coefficients
after subtracting the encoded message, reconstructed from all 15 q
residues. Both absolute values are strictly below the stated threshold.

```text
m=0  -43910089319936734550101119056697596881324806026733467260203716431
m=1   17502036022605281588951167965218391481376323866042261646053940229
floor(q/4) = 17923329246162474210976063360872300975555024369071362256194158818996164946620715210952413641997974115663872
```

The two F = 1 outputs are unrestricted. These tests cover the specified
deterministic tapes. Full host replay and universal device refinement remain open.

### Indexed calendar regression

The indexed five-candidate path uses coefficient draws and a forward
NTT. The optional test store evaluates SplitMix64 at a 2-bit stage,
16-bit invocation and 46-bit word index. This permits a bounded GPU
regression without materializing the full logical tape. The store is
deterministic. These fixtures do not establish a distributional claim.

On the RTX 4080 SUPER, Setup ID 1584 and KeyGen ID 1591 stopped at
the anchor cutoff on row 241 after 1,152.143 s. The five alternatives
apply only to extension draws. A separate run with KeyGen ID 1592
completed in 3,625.178 s excluding compilation. It checked all 256
equations, 512 public and 2,048 online branch visits, 229,555,568,640
deferred Setup checks and 15,515,779,072 deferred Enc checks. All
22,911,254,528 extension draws succeeded on the first candidate.
The sampler can still consume multiple triples within one candidate.

| Enc ID | Date | F | Message | Dec | Phase digest |
| --- | --- | ---: | ---: | ---: | --- |
| 1600 | Feb 29 | 0 | 0 | 0 | `23a17f85921c9f51` |
| 1601 | Feb 29 | 0 | 1 | 1 | `62f022cf3156b714` |
| 1602 | Feb 30 | 1 | 0 | 1 | `695bf5be028f860b` |
| 1603 | Mar 16 | 1 | 1 | 0 | `61ec69da7c9fc2bd` |

Both authorized phase errors were strictly below the same q/4
threshold as the earlier run. The other output bits are unrestricted.
The program exited 0. The external monitor returned 1 after the final
process sample raced with exit. Its recorded child status and the log
agree. At 250 ms sampling, peak RSS was 38,535,804 KiB, peak GPU use
was 11,070,865,408 bytes, temporary files reached 29,910,671,360 bytes,
and free disk remained at least 18,051,198,976 bytes. The PTX audit
at this checkpoint passed 58 entries. Smoke, indexed tape, candidate
and regression tests had identical host and GPU logs. The last test
compared 58,982,400 NTT residues, 1,966,080 encryption errors, 32,768
GPV and 32,768 extension probes. A full CPU run remains separate.

### Calendar whole-column regression

The 23- and 64-attempt schedules reserve 89,924,283,924,480 and
171,807,835,422,720 KeyGen words respectively. Within one row each
candidate receives 7,801,405,440 fresh words for its seed, rounding and
digit draws. The target stays fixed across attempts. The first valid
column is committed. A cutoff or sampler exhaustion can trigger a retry.
Arithmetic, table, equation and store errors propagate. The regression
store reorders the column blocks to preserve attempt zero and packs
two stage bits, two upper address bits, fourteen ID bits and forty-six
lower address bits. External stores use the original logical addresses.

The 64-attempt run on the RTX 4080 SUPER used IDs 1584, 1591 and
1600–1603. The first candidate of row 241 exceeded the cutoff at word
129,126,799,245,312. The next candidate at 129,134,600,650,752 succeeded.
Every other row succeeded on attempt zero. All 256 equations passed.
Four extension fallback candidates were used and reproduced at replay.
The program checked 229,555,568,640 deferred Setup draws, visited 512
public and 2,048 online branches, and checked 15,515,779,072 deferred
Enc draws. Both authorized errors were less than 2 × 10⁻⁴² times the
integer quarter-modulus threshold. The unauthorized bits are unrestricted.

| Enc ID | Date | F | Message | Dec | Phase digest |
| --- | --- | ---: | ---: | ---: | --- |
| 1600 | Feb 29 | 0 | 0 | 0 | `264c176880faee0d` |
| 1601 | Feb 29 | 0 | 1 | 1 | `bfcd6b0dfa4a420e` |
| 1602 | Feb 30 | 1 | 0 | 0 | `d06da5b05611df75` |
| 1603 | Mar 16 | 1 | 1 | 0 | `c041bbc796baa4e6` |

The monitored child and wrapper exited 0. Wall time was 3,530.963 s
excluding compilation. The peak RSS was 38,536,156 KiB. The 250 ms
samples reached 11,070,865,408 GPU bytes and 29,910,654,976 scratch
bytes. The local log `build/calendar-columns64-20261221T173215Z.log`
has SHA-256 `315dbb97692727262aca0b33a716a2de5897235653fbe8fd291fc1c34820100d`.

All five host and device comparisons passed, including both reservation
sizes, forced exhaustion, replay, failures and row isolation. The PTX
scan covered 59 entries with zero forbidden instructions. The full run
above covers 64 attempts on a deterministic store. It provides no
independent fair coin or universal device equivalence guarantee.

### From bytes to all four outputs

[CalendarPolynomial](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarPolynomial.lean)
and the Setup and Enc callers cover the ternary secret, public RNS limbs,
trapdoor and ciphertext errors. Each reservation is in range, including
the deferred draws. The uniform reader proves the reciprocal reduction
and its single correction. The Gaussian reader builds a two-word
cumulative table, does a bounded binary search, checks the acceptance
test on three words, and applies the inclusive cutoff. `Cursor.five`
distinguishes advancing one triple from skipping a cut-off candidate.

[FastWordChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/FastWordChecks.lean)
proves the Q64.64 word and sticky flag bounds through in-place LDL,
packed application and the flat radix-two centers on the stated input
domain. It also checks initialization and the per-tower GPV operations.
[CalendarKey](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarKey.lean)
ties the bytes, flat centers and reachable GPV lookups to the finite KeyGen
draw for all public keys and predicates. The caller reserves every retry
position, even when an earlier trial succeeds.

The following statements refer to the **Lean model of indexed draws**.
The model uses logical coefficient operations for the ring and predicate
evaluation. Its records have four fields including the master output.
It covers the five-candidate layout with one or more column attempts.
It also defines the empty-attempt case.

- [CalendarSession](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarSession.lean)
  proves `Call.original` for arbitrary packets when a returned trapdoor
  satisfies the spectral bound at 21000. A Setup abort is included.
  No authorization premise is needed. The decoder runs on the actual
  key and ciphertext. A failed KeyGen still leaves Enc defined.
- `Call.checked` is unconditional for a separate mathematical policy
  that withholds the key before drawing anchors on an inadmissible input.
  This additional policy is absent from the measured CUDA path.
  [CalendarLaw](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarLaw.lean)
  identifies the joint reference TM law exactly for that policy under
  independent uniform bytes. Its authorized nonempty wrong-bit mass is zero.
  `Call.restart` gives a failure bound of 2⁻¹²⁸ with three fresh whole
  attempts before publication and at least 23 column attempts.
- [CalendarOutcome](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarOutcome.lean)
  proves `observed_failure` for the unfiltered model. With fair bytes
  and at least 23 column attempts, the probability of an excluded
  input **or** an authorized result other than the original bit is at most
  4.391 × 10⁻¹⁵. The proof charges this union once. `charge` permits
  arbitrary behavior off the admitted domain. For any number of trials,
  `observed_wrong` bounds the wrong-bit probability by 4.3906 × 10⁻¹⁵
  and `observed_tv` bounds the distance to the ideal-anchor comparison
  by 3.04 × 10⁻⁵ for authorized and unauthorized queries.

[CalendarDispatch](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarDispatch.lean)
adds the indexed sampler schedule. `Queued.dispatch_eq` holds for every
packet store, including failures. Its proof follows the four-polynomial
page limit (131,072 lanes), in-place compaction of retries, and publication
under the original index. A rejected second GPV draw preserves the first
draw and refreshes just its own triple. The pair proof covers all 491,520
tower and coefficient positions. The perturbation paths cover the 32
groups of eight anchors, active masks and independent singleton redraws.
The eager scans include 295 deferred anchors, 5,642 narrow polynomials,
230,400 wide companion polynomials and 118,376 error polynomials.
A null destination still checks the cutoff. `Queued.exact_tape`,
`Queued.joint`, `Queued.risk` and `Queued.comparison` transfer the same
transcript and probability guarantees.

An external store must preserve the requested bytes. The uniform byte
law is a theorem about independent inputs. The deterministic regression
generator does not satisfy that premise. The queue proof models launch
order, indexed reads and publication as pure operations. The packed
execution proof below composes these operations with ring arithmetic.
CUDA allocations, transfers, failure signaling and compiled kernels
still need separate refinements.

### Exact admission and the packed ring

[ExactCap](../../AdvancedEncryption/PE/ExpLUT/Practical/Source/ExactCap/Profiles.lean)
decides the quantized spectral input condition without a supplied matrix
factorization. At each odd frequency it forms the smaller dual Gram
matrix and tests positive semidefiniteness of its difference from the
squared cap times the identity. A zero pivot is legal exactly when the
rest of its row vanishes and the trailing matrix passes. The executable
test uses cached roots, integer dot products and rational Schur
complements. The Lean equivalences cover all signed inputs obtained by
centering a trapdoor, at 340 for both small profiles and 21000 for
calendar. The sampler itself still uses its proved Q64.64 algorithm.

[CalendarGuard](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarGuard.lean)
uses this Boolean before issuing anchors in the queued model. For every
packet store, the four outputs equal the reference protocol with admission.
Under uniform independent bytes the joint law is identical, the
authorized wrong-bit probability is zero and the total failure bound
is 4.391 × 10⁻¹⁵ at 23 or more column attempts. The ideal-anchor
comparison is at most 3.0374 × 10⁻⁵. The direct decision procedure
is a reference implementation. The measured CUDA runs do not invoke
this extra gate. `make pe-admission-test` exercises 210 Hermitian tests,
the singular boundary, root tables and integer projections, and a full
zero and all-24 input at the small shape. There is no full calendar
timing for the exact rational test.

[PackedRingChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/PackedRingChecks.lean)
covers the 15- and 30-tower calendar layouts, individual word reductions,
root generation, the two ordered NTT passes, host and device transform
schedules, projection, decomposition, dot products and signed two-prime
lifting. Each transform block owns 2,048 words. The proofs require
properly allocated disjoint storage and completion at the specified
barriers. The count product is checked before conversion to a CUDA
block count also for the two-tower lift. [CalendarGrid](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarGrid.lean)
shows that every transform in the 12 GiB tile budget passes, and the
old out-of-budget count of 2²⁸ polynomials is now rejected before any
access. Both passes check their own launch errors. The guard and its
boundary checks passed all five host and sm_89 comparisons and the
59-entry PTX audit.

### Packed Setup and signed anchor storage

[Block.start_eq](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarPackedSetup.lean)
starts from the indexed Setup packets and includes the preflight checks.
The right block accumulates 265 products in order, with the left operand
broadcast over 30 signed polynomials. Each embedding subtracts the
projected polynomial before updating the primary towers. The auxiliary
words stay unchanged. The inverse readback agrees with finite Setup.

[Block.rows_eq](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarColumnBlocks.lean)
uses 32 batches of eight signed anchors. For a successful Setup, an
admitted master, sufficient tape and packed spectra of the specified
targets, it identifies the complete array or abort with the reference
retry sampler. The proof computes the residual, samples paired gadget
digits, reconstructs the signed convolution, and derives the preimage
equation before the device check. The check of all 491,520 words is
equivalent to that equation. The signed host cutoff agrees with the
centered bound including both endpoints. Every stored row satisfies
both checks even without an admission premise.

These are word-level results for the modeled operations. Storage
allocation, external tape semantics and compiled device execution are
separate obligations.

### Packed execution of the calendar program

[PackedEval.calendar_graph](../../AdvancedEncryption/PE/ExpLUT/Practical/PackedEvalChecks.lean)
covers the offline pair and any finite online batch, including the
empty and singleton cases. It constructs the packed evaluation from
the public and encrypted producers. Both public rows and every online
row agree with the two-table finite program.

[Block.issued](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarIssued.lean)
constructs the anchor targets using the public rows, helper and DC
products, corrections, identity entries and output tail. It identifies
the stored rows and replayed extension with the complete finite key on
a successful, admitted Setup with a sufficiently long key tape. The
partition accounts for all 774,716 key polynomials. The decryption
proof [Block.read_disk](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarDecrypt.lean)
takes the issued rows and a finite batch of deferred ciphertexts. It
replays the extension at the same addresses and derives each bit through
packed accumulation, inverse NTT and centered CRT. It uses the slots of
the stored key directly.

[Block.execute](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarRun.lean)
models the driver's early return on abort. Its optional bit is also the
last component of the full observation, which records Enc independently
even when KeyGen aborts. Both policies use packed execution to compute the
bit. The [agreement](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarAgreement.lean)
and [risk](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarAssurance.lean)
theorems have the following scope.

* With the exact spectral input guard, every store agrees pointwise with
  the guarded fast protocol. The joint law for independent uniform packets
  equals the reference TM law for all attributes and both bits. Authorized
  nonempty answers are always correct. The comparison to the transcript
  with ideal anchor draws is at most 0.000030374 in total variation.
* The current unguarded column driver agrees with the unguarded fast
  protocol outside the excluded Setup event. Under independent fair input
  that event costs at most 4.3906 × 10⁻¹⁵. This also bounds wrong nonempty
  authorized outputs. The ideal-anchor comparison is at most 0.0000304.
* For either policy, at least 23 attempts per column suffice to bound the
  union of exclusion and failure to return the correct authorized bit by
  4.391 × 10⁻¹⁵. The concrete predicate is January 15–31, February 1–29
  and March 1–15. The implementation exposes 23 and 64 attempts.
  Three fresh guarded attempts before publication have failure at most
  2⁻¹²⁸. This last protocol and the optional guard are Lean models.

All of these statements concern the explicitly modeled operations. The
proofs do not establish an unconditional CUDA compilation or physical
execution theorem for the streaming engine. Fairness and immutability of
the provider, resource availability, correct I/O and device execution
remain external obligations.

### Calendar packet delivery and packed sampler

The proof in [CalendarChannelResult](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarChannelResult.lean)
includes the source-level transform and the byte provider. In the namespace
`Reliability.CalendarTape` the following results connect those interfaces.

* `Bus.Channel.reads`, `unique` and `stored` identify the exact three arrays
  selected by the stage and invocation IDs. Any valid strided gather agrees
  with their packet view, including repeated reads at different strides.
  The proof covers in-place big-endian conversion, overlapping requests,
  and preserving other handles. The channel contract requires a complete,
  immutable response for each legal request. Range, short-read and provider
  exceptions are distinct from sampling exhaustion in the read model.
* `Bus.Channel.uniforms`, `gaussians`, `extension`, `white`, `rounding` and
  `gpv` share the initial callback tile across its lanes and quantify
  over subsequent compaction destinations. They cover the 128 trials,
  five disjoint extension regions, and the two independently advanced GPV
  counters. `Region.column_ranges` covers every reserved attempt.
* [PackedSamplerChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/PackedSamplerChecks.lean)
  and `Device.issued_bytes` connect the white mask, physical FFT orders,
  128 factor tiles, inverse FFT, actual rounding input and masked download
  to a signed perturbation. This allows arbitrary neighboring scratch and
  resident prefixes. `Device.wave_eq` handles the initial eight-lane launch
  and subsequent single-lane redraws. `cpu_matches` obtains the signed CPU
  master directly from the same Setup bytes.
* `Bus.Channel.pointwise`, `original` and `final_bit` connect the packed
  execution to the machine and its decoded output. The plan may depend on
  the provider. `feasible` realizes the fair law with an explicit callback
  over a jointly uniform packet array. `joint`, `indexed_tv`, `outcome`
  and `private_trials` lift the preceding bounds to any channel with that
  law. Only the selected packet view has to be fair.

`PackedSampler.peak_guards` bounds the Tile payload by 10,534,256,640 bytes
with up to four retained secrets and the modeled schedule. This includes
the overlapping prefetch in KeyGen. The separate `device_budget` accounts
for the queue, ring and tables. External allocations, CUDA overhead, host
scratch space and successful I/O still require independent provision.
The regression generator has a separate deterministic path. The channel
proof does not assume that this generator produces a fair array.

### Deterministic on-device words

[CalendarFixtureReplay](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarFixtureReplay.lean)
uses the same immutable Setup and Enc packet view and computes each KeyGen
test word locally. The counter proofs cover the original format and the
split-address format with 23 or 64 row attempts. They prove disjointness
of counter inputs and preservation of the first trial block for each row
and all five extension intervals. The per-draw theorems cover contiguous
and strided slices, the two separate GPV counters and jumps to a fresh
extension block on a cutoff. In the source model:

* `Fixture.Grid.tasks` gives a bijection between the active threads of
  the chunked launches and the requested jobs. `Grid.publication`
  permits independent linearizations of the atomic flags and disjoint
  output writes. The guard on hard failures and synchronization before
  host inspection are part of this execution model.
* `Fixture.issue_eq` connects the generated white inputs, FFT/LDL staging,
  rounding, paired gadget calls and extension jobs to the packed key.
  The draw proofs distinguish exhausted coordinates and hard errors.
* `Fixture.pointwise` gives the reference transcript with the exact
  optional guard. `Fixture.original` gives the unguarded one when Setup
  succeeds only on an admitted trapdoor. `Fixture.bit` gives the
  authorized result on success in the corresponding domain.

Run `make pe-calendar-vectors` from this directory to compare the C++
include against the literal rows proved in
[CalendarFixtureVectors](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarFixtureVectors.lean).
`make ARCH=sm_89 pe-calendar-regression-compare` checks the counter and
word expressions on the host and device and the MSB byte callback. All
16 vectors passed, including row 241 at offsets 129126799245312 and
129134600650752. The PTX audit including the new probe counted 60 entries.
These tests exercise the actual compiler path on a finite set of inputs.
The source proofs do not certify the compiled optimized kernel instruction
stream or give a fair-coin law for deterministic invocations.

### Fast compiled machines

[CalendarFastMachines](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarFastMachines.lean)
connects the fast transform in
[CircuitFastChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/CircuitFastChecks.lean)
to all four finite machines. It compiles the optional spectral guard
as an exact predicate on the encoded trapdoor. The fixed gate schedule
suppresses the output on rejection. The gates handle malformed input,
empty outcomes, padding on the physical random tapes and the joint law.
`checked_family` includes the guard in the clock and description bound
under polynomial growth of the number of row attempts. These are circuit
existence results. The standalone executable emitter for signed
[center gates](../../AdvancedEncryption/PE/ExpLUT/Practical/CircuitFast/CenterGates.lean)
has a separate input layout.

[VerifiedGate.Radix](verified_gate/VerifiedGate/Radix.lean) and
[VerifiedGate.Packed](verified_gate/VerifiedGate/Packed.lean)
link the selected machines and their packed input to the serialized PTX
implementation. The optimized streaming CUDA program still has its own
instruction-level verification obligations.

### Indexed words and radix-two centers

[CalendarStore](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarStore.lean)
takes an immutable source indexed by stage, word and byte. For every valid
strided gather the read guard is equivalent to fitting the last record.
The word addresses are disjoint, the byte counts fit in 64 bits and the
in-place UInt64 shift and OR loop gives exactly the MSB value in the logical
tape. `stages`, `uniform_at` and `draw` connect those bytes to `Core.coins`,
bounded draws and a three-word CDT attempt. The proofs cover arbitrary bytes.

[CalendarStages](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/CalendarStages.lean)
aligns Setup and Enc regions, all 45 helper ranks, compressed companion
slices, the four extension blocks, seed and rounding orders and the two
GPV events per calendar limb. The KeyGen address map is a bijection for
every row budget. For the 64-attempt run, row 241 starts at word
129126799245312 and its second attempt at 129134600650752. The regression
store permutes the words and packs stage, invocation and word fields with
no address collision on the supported domains. These results assume a store
that returns the bytes it was asked for. They imply no randomness property
of the deterministic fixture.

[FastTransformChecks](../../AdvancedEncryption/PE/ExpLUT/Practical/FastTransformChecks.lean)
proves the integer radix-two transform variant, with separate forward and
inverse matrices. It includes the twist, reversal, span order, integer Gram
assembly, LDL factors, packed storage and inverse real centers. The checked
numerical range of the inputs to the offline and online computations is
derived using the same admission predicate as the direct version. A check
on the output of the sampler is unnecessary.

| Profile | Transform depth parameter | Spectral cap | TV per generated column, including abort |
| --- | ---: | ---: | ---: |
| small | 3 | 340 | 85 / 10^13 |
| smallNoisy | 3 | 340 | 85 / 10^13 |
| calendar | 14 | 21000 | 117 / 10^9 |

Each comparison holds for all public rows and target syndromes on admitted
trapdoors, with the actual finite tables and ideal integer coset law.
The calendar implementation uses the fast transform. Dense small fixtures
use the direct transform. The two finite rounding orders have distinct
specifications. A numerical theorem for integer recurrences does not by
itself prove the CUDA flag behavior or the compiled parallel loop.

[FastProfiles](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/FastProfiles.lean)
and [FastComparison](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/FastComparison.lean)
use the integer radix-two centers inside finite KeyGen. They include
Setup, extension sampling, dependent targets, all row draws, encryption,
decryption and abortion. Every authorized, non-aborted transcript
recovers its input bit for any number of attempts. With five extension
candidates and at least 23 whole-column attempts, the following bounds
hold over fresh fair tapes, with no admission premise.

| Profile | Failure in one protocol | TV for one adaptive target after Setup | Joint TV | Full attempts for failure ≤ 2⁻¹²⁸ |
| --- | ---: | ---: | ---: | ---: |
| small | 1.202 × 10⁻¹¹ | 2⁻³⁵ | 4.65 × 10⁻¹¹ | 4 |
| smallNoisy | 1.26 × 10⁻¹¹ | 2⁻³⁵ | 4.65 × 10⁻¹¹ | 4 |
| calendar | 4.391 × 10⁻¹⁵ | 2⁻²³ | 3.04 × 10⁻⁵ | 3 |

The joint TV comparison replaces raw anchors by exact coset samples,
retaining cutoff, retries, extension sampling and every output including
abort. It holds for any number of column attempts, any extension retry
budget and arbitrary predicates, including unauthorized calls. The failure
bounds require authorization. Full attempts repeat only on upstream abort
before any output is published. The noisy encryption floor of
5.885014697 × 10⁻¹³ applies to the fast protocol too. These statements
concern the finite algorithms and their reference machine semantics.
The four gate circuit witnesses described below use direct transforms.

## What Lean checks

Modules are under [Practical](../../AdvancedEncryption/PE/ExpLUT/Practical/).
The three closed maps in `FiniteInstances` are `FinitePE.smallPE`,
`FinitePE.noisyPE` and `FinitePE.calendarPE`.

* `FiniteProtocol` proves layout bounds and gives coefficient-level
  evaluation for BP tables with public-row omission, radix routing, Dc and
  phase contraction. `Fits` covers storage and elementary bounds. It does
  not entail success of fixed-point arithmetic or a decryption margin.
* `PracticalProfiles` and `PracticalTables` instantiate GPV widths, roots
  and integer tables. `BoxGaussian` constructs a trapdoor-dependent
  perturbation law, with a unit Gaussian fallback when the shape is
  invalid. `Reference` rules out the earlier zero reference and exhibits
  an indefinite covariance for a trapdoor with all coefficients 24.
* `ScalarChecks` proves all three generated table comparisons, and
  `GadgetChecks` proves the ideal conditional gadget comparison and
  every syndrome mass bound. See [Gaussian certificates](GAUSSIAN_CERTIFICATE.md)
  for the numerical scope and the original KeyGen cutoff failure.
* `ConvolutionChecks` proves both pointwise convolution inequalities
  for the full projected integer Gaussian under `Convolution.Domain`.
  The comparison law includes all modular lifts. The finite tape
  computation is independent of this choice of reference. The analytic
  bridge also needs perturbation stability for that reference.
* `FiniteSampler` proves the exact triple, 128-trial, adaptive digit,
  perturbation and complete column laws, including abort. `column_exact`
  proves the equation on successful tapes. `column_tv` uses the existing
  ConcreteTV hypotheses. `FinitePE.keyGen_law`
  splits the extension tape from independent conditional column draws.
* `IndexedCore` gives the alternative fixed-tape `calendarFivePE` and
  proves the exact conditional transcript law for every event implying
  a nonempty key. `AnchorCutoff` proves that testing the raw columns
  before the signed automorphisms gives the same cutoff on all reachable
  extension inputs. Its `finish_event` identifies the remaining failure
  event exactly as the union of column aborts and oversized columns.
* `GeneratedKey.original_sound` and `GeneratedKey.indexed_sound`
  prove the complete evaluated matrix equation and coefficient bound
  on every successful Setup and KeyGen tape. This includes publication
  through the large modulus, inverse automorphisms, all anchors and the
  complete extension. It applies to every retry count without a
  spectral assumption. It gives no probability of success by itself.
* `ConditionalTail` controls oversized coefficients under the full
  conditional Gaussian law. `KeyProbability` transfers this to the
  finite draws with explicit spectral and perturbation hypotheses.
  `ColumnRetry` reserves a fresh block for each retry of a complete
  anchor column and proves the finite tape law, machine replay, joint
  distribution, successful key equation and conditional failure bound.
  See [the tape layout and bounds](GAUSSIAN_CERTIFICATE.md#whole-column-retries).
* `StabilityChecks` rules out a uniform linearization of the Q64.64
  centers at the strict charge on all three profiles. Marginal TV at
  that precision remains unresolved. `MarginRetry` gives a separate
  bound of 2^-128 on KeyGen failure under a 63/64 spectral margin and
  explicit deterministic source estimates. It uses five extension
  attempts and 23 column attempts for the two small profiles or 64
  for calendar.
* `SourceTVChecks` derives tighter generated column bounds from a single
  spectral condition on the trapdoor before factorization. The
  `Reliability` modules establish the signed trapdoor law, comparison
  to a symmetric product, Setup abort bounds and the exact Enc abort
  probabilities. See [the input test and probability statements](GAUSSIAN_CERTIFICATE.md#actual-ldl-and-generated-columns)
  for the precise budgets. `AdmissionRiskChecks` bounds the spectral
  tail of the symmetric product. `Reliability.Admission` includes the
  correction to the signed generator.
* `FiniteCore` defines injective fixed-length encodings of canonical
  coefficients, trapdoors, BP programs and attributes. The empty word
  propagates abort. The predicate is supplied to KeyGen and Dec, and the
  attribute and bit to Enc. Dec recomputes the public cache. Coins are
  MSB-first words. The padded layout reserves 128 words per uniform
  draw and 128 triples per CDT. The coupling lemmas cover fixed address
  permutations. Variable consumption in packed mode is a separate obligation.
* `PracticalMachine` compiles a bounded map into finite control. It reads
  coins, scans the input and emits one bit per transition. The clock is
  coin count + input bound + output bound + 2. This nonuniform construction
  can have an exponential state table. It provides no efficient uniform
  implementation or complexity certificate. `PracticalStages` proves
  halt and output for each tape and PMF equality for the joint transcript,
  including shared setup and independent later draws. The joint transcript
  includes secret outputs and is for verification only.
* `CircuitRecipe` supplies the full encoded Setup circuit. Its
  `ExpLUTSaved.SetupNet.realize` theorem proves exact replay and the PMF
  for the compiled machine, including abort. `SetupNet.family` bounds
  gates and cells by degree 6 and compiled cost by degree 24 when the
  dimensions and CDT shift satisfy `SetupNet.Linear`. The gate emitter
  executes a finite recipe. The common generator described below produces
  all four stages from a layout packet.
* `EncNet.core_enc` and `DecNet.core_dec` supply the full Enc and Dec
  circuits for `FinitePE.core`. They check the length and canonical
  encoding, including BP padding, and return an empty word on malformed
  input. `EncNet.allLaw` and `DecNet.law` cover all input words,
  including sampler abort in Enc. Dec uses both evaluations and the
  actual phase decision. With `Fits` and a degree d bound on the
  encryption CDT shift or on padded depth respectively, the compiled
  cost bounds have degrees 24d for Enc and 8d for Dec.
* [`CircuitKeyComplete`](../../AdvancedEncryption/PE/ExpLUT/Practical/CircuitKeyComplete.lean)
  supplies KeyGen for generated tables with Q64 grid roots. The
  original, indexed and whole-column retry circuits implement parsing,
  evaluation, fixed-point covariance and LDL, adaptive digit sampling,
  all retries, assembly, cutoff and encoding. The same circuit works
  on every input word including malformed data. Its machine halts with
  the empty word on rejection. A separate audit checked all 270 public
  theorems in the 37 KeyGen modules.
* `FiniteEvaluation` proves that the public projection is independent of the
  ciphertext and agrees with `Compact.evalPK` for the one-step query. It
  connects the actual KeyGen machine to the conditional column law through
  `tm_columns`.
* `FinitePE.reduction` transfers a bound under
  `Alignment`. It leaves adaptive simulation and the endpoint estimates
  open. No PE security theorem is claimed.
* `Host.lean` links to the shared scheduling source. `PracticalDispatch`
  and `FinitePE.device_law` require pointwise device agreement, including
  abort, on every reachable input and tape under a permutation. The
  Lachesis launch graph has a separate per-action simulation hypothesis.
  Neither hypothesis has been proved for this executable.

## Authorized correctness of the finite protocol

[`Correctness.Verdict`](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/Verdict.lean)
proves `small_verified`, `noisy_verified` and `calendar_verified`. For
every representable predicate and attribute with result zero and either
input bit, the final word is empty exactly when Setup, KeyGen or Enc
aborts. Otherwise it is the singleton containing the input bit. The
statement holds on each logical tape and on the entire support of the
reference machine joint law. Incorrect nonempty output has mass zero.
[`Reliability.Closed`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/Closed.lean)
also bounds the probability of an empty output over all independent fair
tapes. For five extension attempts and 23 attempts per column the upper
bounds are 1.202 × 10⁻¹¹, 1.26 × 10⁻¹¹ and 4.391 × 10⁻¹⁵ in profile order.
The last bound holds for any calendar column cap of at least 23.
`Reliability.certified` supplies the compiled machines, replay and cost
bounds together with these unconditional estimates, including the
64-attempt case. The original calendar core fails with probability
strictly above 1/2. See [the full transcript estimates](GAUSSIAN_CERTIFICATE.md#authorized-transcript-failure).

When the caller can discard a complete transaction **before publication**,
[`Reliability.Restart`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/Restart.lean)
gives a separate option. Each trial uses a disjoint fair tape for a fresh
Setup and all dependent stages. The caller retains the first trial with
nonempty Setup, KeyGen and Enc words, without testing the decoded bit.
For authorized inputs, `Restart.guarantees` proves that exhaustion has
probability exactly the single-trial failure probability raised to the
trial count. It is at most 2⁻¹²⁸ for four trials of small23 or noisy23,
and three of calendar23 or calendar64. `Restart.conditional` preserves
the conditional joint distribution of all four words on success. This
policy cannot be applied to a master that has already been distributed.

[`Reliability.ConcreteJoint`](../../AdvancedEncryption/PE/ExpLUT/Practical/Reliability/ConcreteJoint.lean)
also compares all four output words to a reference changing only the raw
anchor sampler to the ideal Gaussian on its coset. The joint statistical
distance is at most 3.96 × 10⁻¹¹ for both small profiles and 2.95 × 10⁻⁵
for calendar. The proof includes unauthorized inputs and all aborts.
See [the comparison and the separate perturbation lower bound](GAUSSIAN_CERTIFICATE.md#actual-ldl-and-generated-columns).

The closed cases cover the original three profiles, the five-extension
calendar variant, the 23-column-attempt variants of all three profiles
and the 64-column-attempt calendar variant. `Correctness.saved` covers
the full physical replay with arbitrary padding of the specified lengths.
[`Correctness.Assembly`](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/Assembly.lean)
proves `small_machines`, `noisy_machines` and `calendar_machines` for
the same eight cores. Four compiled gate machines reproduce the entire
reference transcript on every shared tape with arbitrary physical
padding, and the exact joint PMF, including aborts. These two equalities
hold for both authorized and unauthorized inputs. Authorization is
needed for the guarantee on the recovered bit.

[`Correctness.Family`](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/Family.lean)
bounds total gates and cells by degree `6 * max 1 d` and the sum of
all four clocks and description lengths by degree `24 * max 1 d`.
The witnesses are the machines in the replay and joint proofs.
The family uses `Fits`, the decryption margin, the specified trapdoor
width, fresh width zero or 3.19, initialized generated tables and grid
roots. The degree d bounds apply to padded depth and `profileBits`,
plus retry count and the bit lengths of the extension step and cutoff
where applicable. The conservative `3^mBar` width factor is constant
under the hardware cap in `Fits`. These nonuniform existence theorems
give no efficient generator for growing unbounded dimensions.

The proof derives the row identities and residual estimate required by
`FinitePE.tm_authorized`. It follows the compressed companion, the two
products, radix switches, LUT and final transition for every supported
depth. It then contracts the anchor, helper, compressed, identity and
evaluated blocks with the generated key. Only the last `2*tau` columns
incur the evaluation bound. The kernel checked each strict inequality
`factor * budget < (q+2)/4` with integer division.

| Profile | Ordinary columns | Evaluated columns | Factor |
| --- | ---: | ---: | ---: |
| small | 1,180 | 42 | 98,116 |
| smallNoisy | 1,180 | 42 | 23,683 |
| calendar | 774,656 | 60 | 11 |

The deterministic result requires no sampler-distance, spectral or
independent-coin assumption. It does not transfer to a concrete binary
until the device refinement premise is established.

### One machine for all four program files

[Listing.single_machine](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/FourPrograms.lean)
selects a single deterministic transition table and clock polynomial
before selecting the parameters, schedule or stage. Its input is the
reusable arithmetic layout paired with the numerical data and stage.
Its output is a bit string containing the coin count, cell bound and
addressed gate commands. The four requests contain no final gate list.
For a fixed installed layout the controller accepts the numerical payload
alone. [Compilation](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/Compilation.lean)
provides the executable request builder `supply` and file emitter `emit`.
The erasure of the complex-valued profile leaves the integer table data
in the implementation.

[ProfileFiles](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/ProfileFiles.lean)
specializes generation to the three original, two small retry and three
indexed calendar configurations. Each `*_generated` theorem gives the
joint point mass on the four files and a contract for their decoded
machines. The machines share the actual Setup output. The contract covers
every input word at each stage, all valid protocol wirings, every logical
coin tape with arbitrary physical padding of the specified lengths, and
the full joint law including abort. [FileReliability](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/FileReliability.lean)
transfers the authorized failure bounds to those exact files.

[Deliver](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/Deliver.lean)
checks the full generator-to-loader round trip. The decoder accepts only
payloads that serialize back to exactly the original four files.
The [PTX file driver](verified_gate/VerifiedGate/FileSuite.lean)
consumes those files. Its `one_generator` theorem includes uniqueness
of the output function and the joint law after generation and execution.
The canonical format check alone gives no provenance guarantee.

[Listing.family](../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/ListingCost.lean)
uses `Tables.RawGrowth` of degree `g`, `Fits` and the correctness margins.
With generator clock exponent `e`, total request length has degree `6*g`,
gates and cells have degree `14*g`, and total generation and execution
cost has degree `max (6*g*e) (4*(14*g))`. The bound includes four
generator invocations. It assumes the layout is supplied. Constructing
a varying layout in polynomial time from scalar dimensions is a separate
obligation. These results cover direct transforms. The fast FFT witnesses
have the separate scope described above. No full PE gate stream was
materialized in these tests.

## Remaining trust boundary

Lachesis proves the separate serialized gate path and selected production
kernels under the contracts in [the PTX report](LACHESIS_VERIFICATION.md).
The parallel engine still needs refinement for the remaining active loops,
barriers, allocation and transfer behavior, cache lifetime and CUDA failure
handling. The modeled fixed-point flag bounds apply on the admitted input
domain. The production source-to-PTX compiler, assembly, CUDA runtime,
driver and hardware remain trusted for execution. No proof identifies the
distribution of the deterministic test generator with fair bits.
