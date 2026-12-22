# ExpLUT predicate encryption

The standalone C++17/CUDA path uses no mxx library at build or run time.
See [equivalence verification](EQUIVALENCE_VERIFICATION.md) for measured
results and the scope of the Lean and Lachesis proofs.

The [typed intermediate language](ir/README.md) describes all four PE
stages. Run `make pe-ir` to check the same graph in both Lean projects,
link the file generators and derive the dense launch schedules.

## Standalone PE

Run from this directory. Both N = 16 profiles use seven primes per basis,
21 digits and 147 anchor columns. Only `smallNoisy` adds fresh encryption
error. Compact expansion still rounds on `small`. The historical four-prime
failure can be reproduced with `build/pe-check --legacy-four-prime`.

```sh
ARCH=sm_89 ./run.sh pe-cuda small run
ARCH=sm_89 ./run.sh pe-cuda calendar check
# Full run with streamed Enc timing
CALENDAR_SPILL=1 ARCH=sm_89 ./run.sh pe-cuda calendar run

# Individual checks and untimed full run
make ARCH=sm_89 pe-test pe-cuda pe-ptx pe-compare pe-stress
make ARCH=sm_89 pe-calendar-test pe-calendar-cuda pe-calendar-ptx
make ARCH=sm_89 pe-calendar-compare
build/calendar-sm_89 --calendar-edge
build/calendar-sm_89 --calendar-sample
make ARCH=sm_89 pe-calendar-run
```

`--calendar-check` tests the full date truth table, one embedded Q anchor,
NTT contraction, an encryption tile, an FFT and one spectral factor.
`pe-calendar-compare` compares its complete host and GPU logs. The edge
check runs an entire switching package with public and ciphertext rows.
The sample check generates the dense trapdoor and factors all frequencies
before solving one target. Neither check runs the entire two-step program.

`--calendar-run` selects Setup, KeyGen, then Enc and Dec for both messages
on February 29, followed by February 30 (invalid) and March 16 (outside
the inclusive January 15 through March 15 window). The two authorized
cases must decode correctly with absolute centered constant-coefficient
error strictly below floor(q/4). Dec returns an unrestricted bit on rejection.
The same flags work with `build/calendar-host` (GCC with OpenMP).
`pe-calendar-compare-run` runs both full schedules sequentially and checks
their output, including the anchor, master, message-block and phase digests.
Allow for a long run. One evaluation visits 512 branches, and the full
fixture evaluates once during KeyGen and once per ciphertext. All four
online evaluations share the public rows and replay the same key. The
driver reports wall times with `CALENDAR_TIMING=1`. Subtract the four
streamed producer times from the inclusive Dec time for exclusive Dec.
Leave that variable unset when comparing deterministic output.

On the RTX 4080 SUPER with CUDA 13.1, the file-backed driver completed
all 2,560 branch visits and verified 256 key equations in a full run of
56 min 23.15 s including the build. Setup took 1.885509 s, KeyGen
1,124.518571 s, four streamed encryptions 108.843362409 s and the Dec
batch 2,133.838572591 s excluding Enc. Both authorized bits passed the
strict margin check and both unauthorized cases completed. Peak sampled
GPU memory was 10,548 MiB and peak host RSS was 24,061,428 KiB. See
[exact errors, digests and timing scope](EQUIVALENCE_VERIFICATION.md#full-calendar-run-on-the-rtx-4080-super).

The original calendar path uses deterministic replay for testing. It
draws public samples in NTT order. Enc retains its private state in a tile producer
for the lifetime of Dec. The predicate key stores the sampled anchor
coordinates and a replay seed for its extension. This is an in-process
test interface. Never distribute these closures or use the test seeds as
cryptographic randomness. No mxx storage, hash expansion or serialized
ciphertext is used.

The PE tile allocator caps live requests at 12 GiB. Spectral staging uses
separate device allocations, including an eight-sample batch of 3,711,959,040
bytes, plus a pinned host tile. Without spill, budget at least 80 GiB
of available host RAM for a full run. The packed trap and lower triangle
consume 45,293,240,320 bytes and the 256 signed anchor rows consume
19,797,114,880 bytes. Setting `CALENDAR_SPILL` to any value stores the
lower triangles and key rows in temporary files. Allow 56,754,176,000
bytes plus filesystem overhead in the C runtime's temporary directory
(/tmp on the test machine). This mode still keeps both sets of 16 online
parents and children in memory during switching. Allow 32 GiB free RAM
in addition to other jobs. Use private scratch for these deterministic
test artifacts. Allocation, I/O, invalid factor, CDT, cutoff and preimage
failures abort the run.

### Indexed calendar tapes

`Engine::runIndexed` reads big-endian 64-bit words supplied by a
caller-owned immutable `tape::Store`. Addresses separate Setup, KeyGen
and Enc, invocations, coefficient slots and trials. Public polynomials
are transformed from coefficients. `Engine::runIndexedFive` appends
four independent extension reservations for the same invocation.
Neither method supplies fairness or manages exported key handles.

```sh
make ARCH=sm_89 pe-calendar-tape-compare pe-calendar-five-compare
make ARCH=sm_89 pe-calendar-regression-compare pe-calendar-ptx
make ARCH=sm_89 pe-calendar-five-run
```

The last target uses a deterministic SplitMix64 regression store on
the device and checks every deferred draw. It selects KeyGen ID 1592.
For the earlier cutoff outcome run
`CALENDAR_SPLIT=1 build/calendar-sm_89 --calendar-five-run 1591`.
Split scratch keeps 25 GiB of the triangle in memory, with 29,910,630,400
bytes of logical temporary storage for the remainder and the anchor rows.
Allow filesystem overhead and at least 40 GiB of available RAM. The
observed resource use and both outcomes are recorded in the
[indexed run report](EQUIVALENCE_VERIFICATION.md#indexed-calendar-regression).

### Whole-column retries

`Engine::runIndexedColumns` uses five extension candidates and 23 or 64
complete anchor candidates per row. Pass `tape::Input::columnCandidates`
to the separate KeyGen API for the same layout. The 64-attempt test uses
KeyGen ID 1591, including the row that exceeded the original cutoff.

```sh
make ARCH=sm_89 pe-calendar-columns-compare pe-calendar-ptx
make ARCH=sm_89 pe-calendar-columns-run
# Select 23 instead of 64 reserved attempts
CALENDAR_SPLIT=1 CALENDAR_TIMING=1 build/calendar-sm_89 --calendar-columns-run 23
```

The full runs use the same scratch policy as the five-candidate case.
The deterministic store preserves the first attempt and uses 14-bit
invocation IDs in these two modes. External stores see the unpermuted
[logical offsets](GAUSSIAN_CERTIFICATE.md#whole-column-retries). See the
[64-attempt results](EQUIVALENCE_VERIFICATION.md#calendar-whole-column-regression).

## Verified serialized PTX

The [gate backend](verified_gate/README.md) has a complete Lean proof
from the parsed PTX of one gate through four compiled PE stages. Run
`make verified-gate` for the proof audit and `make verified-gate-gpu` for
the device tests. This reference path executes one launch per gate. The
dense and calendar engines have their own verification and benchmarks.

## Rust driver and independent arithmetic checks

This directory contains a Rust PE driver, a CUDA backend adaptation, and
independent host/device arithmetic checks. It is separate from Lake. The PE
implementation depends on mxx at commit
`1ddf8d93ce471bb9fec31de179604b6c613d8115`. The launcher exports that
revision from a local Git checkout into an ignored directory, patches the
private copy and builds against it. The original checkout is never edited.
See [driver prerequisites and storage](driver/README.md). Use one launcher
at a time. Linux, Git, GNU patch, coreutils and Bash are required.

```sh
cd gpu/explut_pe
export MXX_ROOT=/home/sora/codes/mxx
export CUDA_ARCH=80
make -j2 test cuda
./run.sh cpu date check
python3 profiles.py  # after building AdvancedEncryption
OMP_NUM_THREADS=1 RAYON_NUM_THREADS=1 ./run.sh cpu smallNoisy run
./run.sh cuda date check
# With an NVIDIA device and sufficient scratch space
make gpu-test
./run.sh cuda smallNoisy run
TMPDIR=/path/to/private/scratch ./run.sh cuda date run
```

The date check runs the mxx parameter selector, noise simulation, layout
checks and clear predicate boundary cases. It does not execute PE.
The date run evaluates the two-symbol date program with W = 256, B = 16,
two rounds, 30 switching packages and 45 helpers. It uses the mxx checked
15-by-24-bit export, with a 15-prime auxiliary basis. This is a separate
configuration from the paper's measured Table 1. No benchmark or security
estimate is implied. The Rust driver's legacy `small` alias selects
`smallNoisy`. This run checks both encrypted payload bits on
an authorized input using fresh randomness and nonzero error.

## Execution and layout

* The driver calls mxx-pe setup, keygen, encrypt and decrypt in order on
  the same store. The stage graphs include EvalPK and EvalCT. The date
  store is file-backed. Both q and q || p are registered with the backend.
  The upstream PE graph and RNS BGG lowering handle the public first rows
  of input and switching packages, digit companions for the private rows,
  asymmetric Mul, key switching in Aut and radix-B LUT accumulation.
  See mxx crates/pe/src and crates/exponent-lut/src/rns_bgg.
* The GPU backend uses physical matrix views with one limb per prime.
  MatrixDecompose and MatrixCrt implement balanced digits and compact
  expansion. The driver keeps the upstream NTT, automorphism, and product
  kernels. `keygen.patch` fuses the `targets` parallel family directly into
  the `anchors` parallel loop in `crates/pe/src/keygen.rs`, avoiding a
  GPU wave-replay rebinding bug when a `FamilyGet` target feeds
  `sample_preimage` inside a `parallel` loop while remaining mathematically
  identical.
* `ring.cuh` and `slots.cuh` implement the independent integer reference
  kernels (including the NTT-domain slot permutation `sourceSlot(s, n, k)`
  proved in `AdvancedEncryption/PE/ExpLUT/Practical/SlotsNTT.lean`). Arrays
  are contiguous [polynomial][tower][coefficient]. One thread owns a
  butterfly pair, a permutation output, a product slot, or a disjoint
  coefficient slice. The harness synchronizes between NTT spans.
  Decompose emits [source tower][digit][target tower][coefficient].
  Dc processes one centered CRT weight and one coefficient per thread,
  dropping auxiliary primes by exact centered division. It requires
  kept < total <= MaxLimbs. Callers supply valid roots, inverses, odd
  indices, non-overlapping outputs and buffers of the stated dimensions.
  These reference kernels prioritize simple semantics over speed.
* make test uses C++17 and Python 3.8+ integer vectors derived from the
  Lean calendar basis. It compares every Dc digit with direct big-integer
  rounding, checks balanced reconstruction in all towers, compares NTT
  products with schoolbook convolution, and checks a two-round radix path
  against signed coefficient permutations. make gpu-test runs the same
  checks on device. Override ARCH=sm_XX for make, CUDA_ARCH=XX for Cargo.

## Fixed-point preimage sampler

The Rust launcher selects a standalone C++17 or CUDA sampler with
`fixed` or `fixed-cuda`. These actions share the same integer arithmetic
and leave the pinned mxx PE backends unchanged. Neither action invokes mxx
key generation. Use Python 3.8+, Rust edition 2024 for the launcher, and
nvcc for CUDA. Run from this directory.

```sh
make preimage-test
make -j2 ARCH=sm_89 preimage-cuda preimage-ptx
./run.sh fixed small check
./run.sh fixed calendar check
./run.sh fixed small run
./run.sh fixed calendar run   # full structured draw, several minutes on one CPU
# Requires a visible CUDA device
make ARCH=sm_89 preimage-gpu-test
ARCH=sm_89 ./run.sh fixed-cuda calendar run
```

The host driver checks integer vectors generated by Python, a negacyclic
embedding round trip, LDL and square-root residuals, invalid pivots, CDT
moments, exhausted tapes and two RNS systems. One has two target rows,
the other uses two 30-bit primes and three radix-1024 digits. The GPU test
compares a complete tiny draw against the host. The PTX audit checks for
the direct fixture and streamed kernels for both profiles and scans all emitted
device functions. Its instruction exclusions apply only to that PTX build.

The profile check validates both prime lists, a full FFT round trip, three
direct evaluations, two distinct LDL blocks, their application at the last
two slots, the grid total, shifted rounding and gadget samples from every q
tower. The generated width words come from the exact rational Lean records.
The Rust wrapper requires the expected layout record and a successful exit.
Here `D` counts all digits over q. Calendar has 15 evaluation primes and
15 auxiliary primes, two radix-4096 digits per evaluation prime, and
265 + 30 = 295 anchor columns. The LUT radix 16 and W = 256 describe the
program. The auxiliary primes do not contribute gadget digits.

The run action additionally samples every coordinate for the structured
one-row fixture T = [I; 0] with the first column of Abar equal to 1 and
all others zero. It checks every coefficient of A x = u over q. The CUDA
variant dispatches transforms, factorization, factor application, shifted
rounding and gadget draws on device. Root and white-grid generation,
syndrome arithmetic, the final lift and equation checks run on the host.
Inputs and tapes are deterministic tests. This mode neither generates a
random dense calendar trapdoor nor runs an encrypted PE round trip.

### Interface and algorithm

* Instantiate `explut::pre::Sampler<N,M,H,P,D,B>` from `preimage.cuh`.
  Provide `Input` with a valid trapdoor T and matching public matrix
  [Abar | G - Abar T], using canonical residues and distinct odd primes
  below 2^31. The caller ensures primality, B^D covers each tower, and
  A[T;I] = G. Layout is specified next to `Input`. N is a power of two
  between 2 and 32768. Offsets and tape lengths use unsigned 64-bit words.
* Widths s, r, g are standard deviations for the output, rounding and
  gadget respectively. With b = s² - r² and d = b - g² positive, `setup`
  forms b I - (g² + g⁴/d) T T* at each odd root. It computes a square-root-free
  LDL by Schur elimination and scales columns by integer square roots of D.
  For independent white vectors x,y the continuous model has top block
  L sqrt(D) x - (g² / sqrt(d)) T y and bottom block sqrt(d) y.
  Its covariance is b I - g² [T;I][T;I]* in exact arithmetic.
  The implementation draws white inputs on a 2^-48 grid, uses a direct
  canonical transform and applies shifted integer Gaussian rounding after
  inversion. Reuse `Offline` only with unchanged trapdoor and widths.
* `samplePre` computes v = u - A p. Per tower and coefficient it chooses
  an integer lift of v and samples the high radix digits backwards by
  the GPV conditional Gaussian rule in `sampleG`. The low digit takes the
  remaining lift exactly. The returned signed vector is p + [T;I] z.
* Arithmetic is sign-magnitude Q64.64 with truncation toward zero after
  each real product or division. The shifted CDT uses integer ranks from
  uniform 64-bit words. Generate the 70 weight factors with
  `preimage_tables.py` and supply them through the weights pointer.
  For widths under eight each bin has one integer. Wider distributions
  use a dyadic block CDT followed by a uniform offset and rejection.
  Widths must be in [1, 2^54) and absolute centers below 2^60 for every
  call, including the conditional gadget draws. The mass calculation cuts
  off at ten normalized units, with further quantization to integer
  weights. There is no key-coordinate clipping.
* Supply a new `Tape` of independent uniform words per draw. The driver
  uses deterministic test data only. On any false return discard all
  partial outputs. Causes include nonpositive pivots, range errors,
  insufficient tape and the 128-attempt rejection cap. Timing and tape
  usage depend on samples. No side-channel protection is provided.

### Streaming and storage

The dense reference uses direct transforms and materializes the entire
offline factor array. Reserve it for small fixtures. For larger inputs
use `transform<N>` on each polynomial and stage spectral blocks with
`Sampler::FactorTile` and `Sampler::ApplyTile`. A tile of c slots uses
c (M K + M²) complex entries for its trapdoor and factor, in slot-major
order. The caller supplies decoded spectral T entries. The noise array
has (M + K) N complex entries in polynomial-major order and is updated
in place. With `constant=false`, stage the next group of T entries,
factor and apply before reusing the buffers. Only use `constant=true`
when the same spectral matrix applies to every slot.

For calendar each complex entry occupies 48 bytes on the tested ABI.
Two matrix slots take 7,504,800 bytes and the noise array takes
463,994,880 bytes. The fixture reuses one frequency-independent factor
and applies it in groups of up to 1,024 slots, then rounds in groups of
65,536 and samples one tower at a time. It avoids the roughly 123 GB
dense offline allocation. The FFT uses a twist and radix-two butterflies.
Rounding points differ from direct evaluation. Equivalence of the two
implementations at the bit level is neither required nor claimed.

## Lean boundary

Run `make pe-admission-test` for the executable exact spectral test
on the small input shape and its boundary cases. The indexed sampler
schedule, preflight scans and scope of the optional reference guard
are described in [the equivalence report](EQUIVALENCE_VERIFICATION.md#exact-admission-and-the-packed-ring).

Build with `lake build` at repository root, then `cd AdvancedEncryption && lake build`.
Import PE.ExpLUT.Practical. Params defines AlgOK, calendar, small (the
zero-fresh-error fixture), and smallNoisy (the driver run). AlgOK specifies
algebraic constraints. Proofs certifies all three records and Width
certifies the trapdoor-only cutoff for all three profiles. Run
`MXX_ROOT=/path/to/mxx python3 gpu/explut_pe/profiles.py` from the repository
root to compare the two noisy records with the driver.

CompactSecurity bundles the two fixed profiles with the Appendix B
programmer and one unauthorized predicate. This policy reads the first
symbol. The calendar profile uses the date dimensions with this test
policy. The actual date window and arbitrary adaptive policies are outside
that instantiation. CompactSecurity uses ideal conditional laws.
Run `python3 -B gpu/explut_pe/audit_equivalence.py` from the repository
root to audit all Practical theorem constants, including nested modules.
SpectralSampler and BlockSampler model fixed-point sampling and bound
the change in those laws under explicit analytic assumptions. See the
[preimage verification report](PREIMAGE_VERIFICATION.md) for the scope
of the proofs and host/device checks.

Reduction proves the hybrid bound and the PE attribute-hiding requirement
conditional on the practical assumptions, endpoint estimates, a circular
simulation and costed transcript compilers for all admissible adversaries.
A frozen profile supplies no growing hardness claim or such compiler.
LayerFamily.registry is unchanged. See [PE equivalence](EQUIVALENCE_VERIFICATION.md),
[Gaussian certificates](GAUSSIAN_CERTIFICATE.md) and the separate
[Lachesis PTX project](LACHESIS_VERIFICATION.md) for the proved statements
and the remaining assumptions.
