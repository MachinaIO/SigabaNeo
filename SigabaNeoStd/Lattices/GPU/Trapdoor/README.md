# GPU gadget trapdoors and Gaussian preimages

Import `SigabaNeoStd.Lattices.GPU.Trapdoor` for both circuits and their
execution and distribution theorems in `SigabaNeo.Lattices.GPU.Trapdoor`.
The [C++ API](cuda/sampler.cuh) uses one [PTX module](cuda/generated/mp12.ptx)
for every supported degree, ordered prime basis, radix, digit count and
sampling budget.

| IR operation | Fixed circuit | Controller | Host method |
| --- | --- | --- | --- |
| `lattice.trapdoor_sample` | `trapdoorSample` | `trapdoorSampleGPU` | `Sampler::trap_gen` |
| `lattice.preimage_sample` | `preimageSample` | `preimageSampleGPU` | `Sampler::sample_pre` |

## What is proved

The [interface](Circuit/Interface.lean) fixes public parameters and an
initial byte store. Key generation takes a tape. Preimage sampling takes
the complete key record, a target and a tape. Every input bit pattern is
covered, including malformed keys and out-of-range target words. The
[output](Controller/Streams.lean) consists of the exact device record
followed by a 32-bit status, a 32-bit proposal count and a 64-bit
refinement count, in little-endian order. This encoding is injective.

The two [controllers](Circuit/Controller.lean) use 20 distinct kernels,
including four shared transform and matrix entries. The proof composes
the actual launch sequences for [key generation](Controller/Prepare.lean)
and [preimage sampling](Controller/Host.lean). It covers the memory
placements in [`Driver.Setup`](Controller/Pool.lean), arbitrary initial
contents, and all schedules admitted by the decoded execution model.
Relocation preserves the result as buffers move between disjoint addresses.

[Key generation](Circuit/Key.lean) and [preimage sampling](Circuit/Sample.lean)
build NAND nets from arithmetic on words, the same public transform stages
and [shared memory updates](Circuit/Pass.lean). The equation pages follow the
same wiring. Each key draw scans its allotted words for the first success.
[Key generation](Circuit/Uniform.lean) records the value and failure flag
of each secret draw once for the entire CRT basis. With `S` secret
coefficients and `T` trials there are `S T` candidate checks. Each tower
has its own public draw and residue conversion. The [write circuit](Circuit/Edit.lean)
binds each computed word before routing its bytes in the original write order.
For regular arrays, `Ram.storeArray` binds one value per selected field.
`Ram.storeWord` does the same for a single bound or status field. The
regressions cover projection, correction, Gram updates and status reduction.

The [ordinary transform](Circuit/Butterfly.lean) computes one pair of
outputs per butterfly. The [compact transform](Circuit/Radix.lean) also
binds both intermediate pairs of a radix-four group. Each direction uses
one twiddle multiplication per butterfly. The inverse direction shares
the twisted input between the sum and difference. Each Shoup product
binds its operand before forming the product and quotient estimate.
For primes below `2^31`, a 32-bit operand needs only the compact
multiplication, including in the ordinary kernel. A wider operand can
select either reduction at run time. Both reductions reuse the same
product, even for noncanonical words supplied by the caller.
Both transforms use `N log₂ N / 2` butterflies for a row of length `N`,
in addition to the initial or final scaling.

The [matrix circuit](Circuit/RawDot.lean) keeps the PTX batch boundaries
and 128-bit wraparound, even on noncanonical inputs. For a batch capacity
of `b` and inner dimension `m`, the four thread rows perform
`4 ⌊m / (4 b)⌋ + min(4, m mod (4 b))` reductions in total. The separate
unbatched path reduces each product. Neither empty rows nor an already
reduced final batch need a further division.

The [proposal norm](Circuit/Norm.lean) reconstructs each component of
each coefficient once. A bias of `2^63` lets the vector, squares and cross
products reuse the same 64-bit fields. [Tickets](Circuit/Offers.lean)
share the first-set-bit search across all consumers and the offset
between sign branches. A power-of-two step uses a shift.
[The ordered draw proof](Circuit/Serial.lean) allows a single scan of the
candidate positions per gadget digit, including draws that need extra tie
words. White-noise ballots operate in fixed-size batches. The
[retry circuit](Circuit/Retry.lean) uses the public proposal and refinement
budgets. It selects the final state before applying the online stage once.

The exact comparison uses wide arithmetic, including 224 successive
448-bit squares on the fallback path. Fixed circuits pay for that path
even if a particular ticket settles early on the GPU. Each square uses
the previous product once. See the [review checklist](../../../../docs/GPU.md#reviewing-nand-implementations)
for the distinction between functional proofs and gate costs.

For each of `trapdoorSample` and `preimageSample` the following theorem
suffixes describe the same circuit.

| Suffix | Conclusion |
| --- | --- |
| `_refines` | The functional word model agrees with the circuit on every input and tape. |
| `_correct` | `Controller.Correct` identifies the byte tape with the circuit's coins and proves refinement. |
| `_device` | `Device.Correct` also verifies the registered image list and a nonempty execution. |
| `_execution` | The PTX launch plan executes with the circuit result. |
| `_distribution` | Uniform finite byte tapes and uniform circuit bits give equal joint output laws. |

[`samplers_correct`](Circuit/Law.lean) supplies both device certificates for
a valid shape when each simultaneously live allocation fits the modeled
address space. The more general theorems take a layout directly.
The [regression tests](../../../../tests/MP12Proofs.lean) check the entry
lists, theorem types and allowed axioms.

The key tape contains `keyWords` 64-bit words. The preimage tape contains
`proposals` blocks of `perturbWords` words followed by one block of
`onlineWords` words. Every proposal includes three words for the 192-bit
comparison. A refinement uses that same comparison and proposal. A retry
starts a fresh block. Only an accepted proposal reaches the online block.
Unused suffixes, exhaustion and unsuccessful returns stay in the law.
[`Segments.law`](Circuit/Segments.lean) splits the uniform tape into
independent uniform blocks. `preimageSample_blocks` proves the same
output law under that product distribution.

These equalities concern finite word algorithms. They do not assert an
unbounded ideal Gaussian law or a successful preimage for a malformed key.
The separate [mathematical library](../../Trapdoor/MP12) develops
distribution and support bounds with its own hypotheses. The CUDA
compiler and driver, the C++ implementation of launch planning,
availability of storage and independent entropy from the caller remain
outside the execution theorem. CUDA errors and a missing callback tape
are host failures.

## Runtime parameters

Use [`Parameters`](cuda/mp12.cuh) and [`Shape.Valid`](Parameters.lean) for
the exact layout and validity conditions. The public ring is
`(ℤ/Qℤ)[X]/(X^N+1)`, with `Q` the product of the ordered public primes.
Each tower stores evaluations at the odd powers of a primitive `2N`-th
root in bit-reversed order.

* Choose a positive power-of-two degree `N` and 1–64 distinct odd primes
  `pᵢ < 2^64` with `pᵢ ≡ 1 mod 2N`. The two internal transform primes
  2013265921 and 1811939329 also require primitive `2N`-th roots, limiting
  this implementation to `N ≤ 2^25`. They enter the public basis only if
  the caller includes them.
* Choose `2 ≤ B < 2^32` and 1–64 digits per tower with
  `B^digits ≥ max pᵢ`. There are `W = P × digits` gadget columns for
  `P` public towers. The public left block has `M = sampling.columns`
  columns. Require `M > 0`, `M + W < 2^32` and `sampling.radius < 2^16`.
  The constructor checks the allocation and tape sizes before use. The
  two Gram tables alone occupy `8 N W²` bytes.
* The ten `Sampling` fields control the left width and secret radius,
  public and secret trial counts, proposal and refinement limits, and
  white and gadget draw budgets. Pass these as the fifth constructor
  argument. The defaults are listed in [the header](cuda/mp12.cuh).

The construction follows [Micciancio and Peikert](https://eprint.iacr.org/2011/501.pdf).
See also [Genise and Micciancio](https://eprint.iacr.org/2017/308.pdf).
TrapGen constructs a row `A = [A₀ | g − A₀ T]`. The short matrix `T`
has `M` rows and `W` columns. Each public tower has its own block of gadget
powers. SamplePre uses a perturbation proposal on all `M + W` coordinates,
followed by the per-tower gadget correction. For a tower with minimum
covering digit count `K`, the sampler draws the extra `digits − K` digits,
subtracts their contributions and processes the remaining digits from high
to low. The final digit is the residual.

## Calling and building

Compile [`mp12.cu`](cuda/mp12.cu) once and include `sampler.cuh` in the
caller. Keep IEEE rounding enabled.

```sh
nvcc -std=c++17 -O3 -arch=sm_89 -c cuda/mp12.cu -o /tmp/mp12.o
```

This example uses a 1024-ary gadget and two public primes.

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
   `cfg.x(out)` contains the `M` left polynomials followed by the `W` gadget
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
The callback supplies only the tapes actually requested on the execution path.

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
lake build SigabaNeoStd.Lattices.GPU.Trapdoor SigabaNeo.Trusted.Check
lake env lean -s 131072 tests/MP12Proofs.lean
python3 -B SigabaNeoStd/Lattices/GPU/Trapdoor/cuda/check_mp12_gpu.py --lean
```

Add `--upstream /path/to/upstream` to compare the preserved source fragments.
Add `--ptx --arch sm_89` to compile the translation unit once, assemble it,
decode all 20 kernels with Lachesis and compare the module byte for byte
with `cuda/generated/mp12.ptx`. The shape record occupies 160 bytes and
each additional tower record occupies 80 bytes. The tests check host rejection of invalid
parameters and compare the serialized arguments, allocation sizes and
tape lengths with Lean. Use `--write-ptx` with CUDA 13.1 to refresh the
module and its dependency stamp after an intentional source change.

Add `--device --arch sm_89 --samples 3` for device tests. Deterministic
test tapes exercise the public equations, signed coefficients, both
Gram widths, exhaustion, buffer reuse, retries and refinements.
Cases include 64 towers, a 64-bit prime and redundant digits.
[`MP12Device.lean`](../../../../tests/MP12Device.lean) checks the
preimage equation on the successful records in the device log.
`--device --lean` also checks the decision vectors against
`Double.PTX.test`. Test entropy is for reproducibility only.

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
