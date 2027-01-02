# GPU implementation and verification

Follow these rules when implementing or reviewing GPU code. Check ownership,
asynchronous execution and memory growth on the production path even when
the tests pass.
See [the certificate guide](#certifying-a-submission)
for the Lean and CUDA checks in this repository.

## Principles for GPU implementation

Keep the original CUDA functions and launch geometry. Extend the
decoder and proofs when a kernel uses a new instruction or execution
pattern. Never serialize or simplify a kernel to make a proof easier.

1. Minimize both the volume and the frequency of host/device transfers.
2. Minimize synchronization. Never use device-wide waits such as
   `cudaDeviceSynchronize`, `hipDeviceSynchronize` or `cuCtxSynchronize`.
   Use per-stream events. Keep `cudaStreamSynchronize` and
   `hipStreamSynchronize` out of asynchronous wrappers. Use stream-ordered
   allocation and release and asynchronous copies through `GpuPlatform.h`
   in upstream, or the corresponding CUDA driver operations here.
3. Give independent computations separate streams whenever possible.
   Avoid unnecessary blocking between device threads.
4. A wrapper that performs no device-to-host transfer must return without
   waiting for the work it submitted.
5. Minimize launches. Batch independent inputs into a single launch and
   distribute the data across threads. Avoid a host loop that launches
   the same kernel once per input.
6. Have threads compute the addresses of their data. Avoid host loops
   used only to construct pointer arrays or similar descriptors.
7. Reduce host loops and kernel launches unless that would entail
   excessive redundant computation on the device.
8. Use the simplest design that satisfies the preceding requirements.
9. Put GPU-only code in non-device languages in files whose names include
   `gpu`, including feature-gated functions, modules and tests. Keep the
   Lean proofs in their corresponding `GPU` module hierarchy.

## Reviewing NAND implementations

1. Follow the certificate to the circuit actually charged. For a fixed
   circuit inspect its `Net` and its [NAND count](../SigabaNeoStd/Circuit/FixedCount.lean).
   For an interactive submission inspect the submitted plan and its component
   bounds. A correctness theorem alone places no limit on the circuit size.
2. Reject enumeration of all assignments to data, coins or transcripts, even
   to choose a width. A data-dependent read may select among the entries
   of a public array. Its size must follow the array length. In particular
   [`readOrZero_work`](../SigabaNeoStd/Circuit/Unsigned/Lookup.lean) counts
   the key and data once, one bounds test and at most `max 1 (2*n)`
   word multiplexers for an array of length `n`.
3. For each loop identify its bound and the wires shared across iterations.
   Reusing a Lean expression in both branches can copy its entire network.
   [`Word.share`](../SigabaNeoStd/Circuit/Unsigned/Share.lean) binds a result
   to pins. [`Word.iterate`](../SigabaNeoStd/Circuit/Unsigned/Iterate.lean)
   connects one transition per round and charges every copy. Trace the
   callers too. Building the first `d` stages again for each output `d`
   makes a linear loop quadratic. A scalar reduction used in two sign
   branches or at several coefficients must feed them through pins.
   Trace both inputs of a matrix product and both outputs of each butterfly.
   Check each implementation separately. For example, the generic transform
   and the [MP12 transform](../SigabaNeoStd/Lattices/GPU/Trapdoor/Circuit/Transform.lean)
   put the twist on opposite sides of the butterfly. Test both directions
   and the intermediate pairs of a fused radix-four pass. Vary storage
   width, prime size and degree independently through the kernel selector.
   A public width bound can eliminate a branch even when a private operand
   would otherwise require a test. For batched reductions, count empty
   slices and test the sizes immediately before, at and after each batch
   boundary. In a sampler,
   trace each reconstructed coefficient into the returned vector and its
   norm, and each ticket into both the acceptance test and the result.
   Projecting bytes from a computed expression can repeat the computation for
   every byte. Bind the word first, then project the pins.
   Vary input lengths and destination counts independently in the cost tests.
4. Run the [growth checks](../tests/GPUCircuitCosts.lean) with
   `lake env lean -s 131072 --run tests/GPUCircuitCosts.lean` after a build.
   The checks exercise several sizes. They supplement the parametric bounds
   and code review. They do not establish a global bound for every entry.

## Dataflow and memory

- Treat GPU failures as errors. Never use CPU fallback to mask a failed path.
- Batch allocations and launches across inputs and limbs. Avoid implicit
  synchronization in hot paths, including `to_compact_bytes`.
- Discover logical devices with `detected_gpu_device_ids` from
  `backend::poly_gpu::fleet` in upstream. Avoid a fixed `gpu_id` in parameters.
  Balance work across devices, keep every limb of a matrix together, and
  upload shared data once per device before entering a loop. Use copy nodes
  for inter-device transfers. Select the device explicitly before submitting work.
- Keep matrices in evaluation form by default. Align NTT formats before
  comparing or concatenating matrices.
- Bound peak VRAM and RAM by configured parallelism, independently of
  `num_slots` and total gate count. Allow matrices of order `d × m_b` or
  `d × m_g`. Avoid `m_b²`, `m_g²` and `m_b × m_g` storage. Chunk and stream
  data, spill to disk, release large objects promptly and overlap loading,
  computation and storage.
- Reserve shared GPU `.h` headers for cross-file and Rust-facing declarations.
  Put implementations in `.cu` files under `crates/backends/gpu/src/` in upstream.

## Runtime validation

- Use the approved mechanism for device tests outside the sandbox. If access
  is denied, honor the decision, complete available checks and report that
  runtime validation is blocked. A successful build alone gives no device
  evidence.
- For multi-device changes, include repeated logical IDs to exercise
  scheduling on one physical GPU. Claims about multiple physical
  devices, memory capacity, peer access and forced host staging require
  separate device evidence, including on AMD.
- For synchronization changes, compile once per selected backend and repeat
  the same built binary, test filter, parameters and command. Use 300 runs
  for synchronization bugs and 3–5 for round-trip smoke checks. Choose a
  repetition count that addresses the intermittent risk for other changes.
  Continue after failures to obtain the count unless the user cancels or a
  resource or permission limit intervenes. Rebuild and repeat the affected
  checks after changes. Repeat a successful set only for a new reason.
- A HIP control region may read a small device-produced predicate or retry
  record at an explicit device-to-host boundary, wait for that copy's event,
  and submit the selected region. Keep the arithmetic and predicate
  generation on the GPU. Include the transfer, event wait and resubmission
  in planning trials, profiles and production measurements.
- Record source identity, SDK, compiler and driver versions, architecture,
  relevant environment, exact command, exit status, repetitions completed
  and failures.

This Lean package uses the [local reproduction commands](#reproduction) below.

## Runtime lattice operations

The [runtime planner](../SigabaNeoStd/Lattices/GPU/cuda/gpu_runtime.py)
uses [one PTX module](../SigabaNeoStd/Lattices/GPU/cuda/generated/runtime.ptx)
for the matrix, polynomial, CRT and sampling operations. Its
[Lean artifacts](../SigabaNeoStd/Lattices/GPU/Runtime/Images.lean)
use the same bytes, either directly or through exact entry extraction.
The two MP12 operations use the
[trapdoor implementation](../SigabaNeoStd/Lattices/GPU/Trapdoor/README.md).
Both modules have the same submission audit requirements.

Run the following from the CUDA directory or a new export.

```python
from gpu_runtime import Ring, plan
from gpu_driver import Driver

ring = Ring(8, (97, 193, 257))
multiply = plan("matrix_mul", ring, rows=2, inner=3, cols=4, form="ntt")
sample = plan("gaussian_sample", ring, rows=2, cols=3, sigma=3.2, bound=19)
print(multiply.input_bytes, multiply.output_bytes, sample.coin_bytes)

gpu = Driver(device_id=0)
try:
    a = gpu.sample("gaussian_sample", ring, rows=2, cols=3, sigma=3.2, bound=19)
    b = gpu.sample("gaussian_sample", ring, rows=3, cols=4, sigma=3.2, bound=19)
    c = gpu.execute(multiply, [a, b])
finally:
    gpu.close()
```

Matrices are little-endian arrays in row, column, CRT limb, coefficient
order. An evaluation array uses bit-reversed odd-root slots for the last
axis. A `Ring` specifies a positive degree, an ordered sequence of moduli,
the storage width in bytes (4 or 8), and optional primitive roots. A
modulus can range from 2 through the storage radix. The 64-bit parameter
word for 2⁶⁴ is zero. Coefficient operations can use other degrees and
composite moduli. The radix-two NTT requires a power-of-two degree N and
primes congruent to 1 modulo 2N. CRT reconstruction requires the indicated
modular inverses. The planner checks sizes and addresses in 64-bit words.

| Operation | Runtime choices |
| --- | --- |
| Matrix arithmetic and selection | Rows, columns, degree, ordered moduli, scalar residues or signed multiword scalar, flag count |
| Matrix multiplication | Inner dimension, evaluation slots, coefficient convolution, on-device NTT, compact signed right operands, strided windows or gadget columns |
| Dot products | Matrix dimensions, scalar or polynomial factors, shared right vector |
| Ring actions | Signed monomial power, automorphism exponent, coefficient or evaluation representation, transpose with optional adjoint |
| Layout | Row, column and coefficient windows, row, column or diagonal concatenation, extraction indices, optional CRT reconstruction |
| Lifting and packing | Shared or per-polynomial integer, input word count, message bit count, packing and binary codewords |
| CRT conversion | Source and destination bases, digit size, normalization, scaling, plaintext correction, optional addend and representation |
| Rounding and decoding | Ring or integer output, plaintext modulus, coefficient window and optional boolean result |
| Gadget decomposition | Radix, digit count, retained limbs, rounding shift, balanced digits, output ring, compact or per-limb output |
| Sampling | Signed interval, uniform residues, centered binomial parameter, Gaussian width and cutoff, tape and attempt budgets |
| Wide arithmetic | Raw word counts, comparison width, independent groups, window count and contraction length |

In evaluation form use `evaluation=True` when projecting or switching
the basis. Projection preserves slots when the retained prime and root
pairs match, even after reordering towers. If any retained root changes,
the planner converts to coefficients and transforms the projected result
with the destination roots.

Gadget radices can be any integer at least two. Gadget columns use the
radix modulo each limb. In decomposition, a radix of at least 2⁶⁴ already
fits each residue into a single digit. A rounding shift of at least 65
maps each residue to zero. The caller may still request any positive digit
count that fits the output buffer.

For `rns_mod_up` the output is group-major, including the last partial
group. By default, mod-up and mod-down center the weighted contributions
separately. Set `exact=True` for centered reconstruction of each whole
group. The planner accepts operation names with or without `lattice.`.
Its `input_bytes`, `output_bytes` and `coin_bytes` describe a complete call.

For device-resident work, call `plan.bind(inputs, output, workspace, coins=...)`
with (address, byte count) pairs. Use eight-byte aligned views, reserve
`plan.workspace_bytes` bytes and upload `binding.metadata` once to
`binding.metadata_address`. Submit `gpu.enqueue(binding, stream=stream)`.
Keep the exclusive output and workspace alive until stream completion.
Read the four-byte status at `binding.status_address` before accepting the
output. Immutable input views can be shared. `Driver.execute` is the guarded
host round-trip interface for tests.

### Execution proofs for the runtime entries

Import [Runtime.Execution](../SigabaNeoStd/Lattices/GPU/Runtime/Execution.lean)
to use the proofs. The [regression theorem](../tests/GPURuntimeProofs.lean)
lists the precise types of the 24 generic entry proofs and four distribution
proofs. The other five entries implement the [array tiles](../SigabaNeoStd/Lattices/GPU/Runtime/Tile.lean)
used by [ExpLUT](#explut-on-runtime-ptx).

Each generic `correct` theorem takes any valid input and a proof that the
call fits the ABI address space. The [shape](../SigabaNeoStd/Lattices/GPU/Runtime/Shape.lean)
specifies the runtime dimensions, limb widths, moduli and reciprocal table.
[`Invocation.Correct`](../SigabaNeoStd/Lattices/GPU/Runtime/Ports.lean)
requires successful decoding of the selected image and termination with
the specified status and every output byte. It covers all admissible
placements, initial contents of writable storage and schedules in the
[interleaving model](../SigabaNeoStd/GPU/PTX/Block/Semantics.lean).

| Entries after `lattice_rt_` | Theorems in `SigabaNeo.Lattices.GPU.Runtime` |
| --- | --- |
| `matrix_add`, `matrix_sub`, `matrix_neg`, `matrix_scale` | `Arithmetic.correct` for each operation, `Scale.correct` |
| `expand_signed`, `matrix_mul`, `dot` | `ExpandSigned.correct`, `MatrixMul.correct` for all forms, `Dot.correct` |
| `multiply_monomial`, `ring_automorphism`, `transpose` | `Monomial.correct`, `Automorphism.correct` including invalid index status 2, `Transpose.correct` |
| `slice`, `concat`, `extract_coefficient` | `Slice.correct`, `Concat.correct`, `Extract.correct` |
| `lift_to_const_poly`, `pack_poly_coeffs` | `Lift.correct`, `Pack.correct` |
| `ntt`, `project`, `integers`, `basis`, `gadget_decompose` | `Ntt.correct` for both directions, `Project.correct`, `Integers.correct`, `Basis.correct`, `Decompose.correct` |
| `uniform_residue_sample`, `uniform_interval_sample`, `cbd_sample`, `gaussian_sample` | `correct` and `distribution` in `UniformResidue`, `UniformInterval`, `Cbd`, `GaussianSample` |

For fixed public parameters, `kernel_correct` proves
[`Kernel.Correct`](../SigabaNeoStd/GPU/Certificate.lean) in the interleaved
model. These proofs cover every bit string at the input ports of a single
[`Fixed.Subcircuit`](FIXED.md) and every tape.

- The [arithmetic](../SigabaNeoStd/Lattices/GPU/Runtime/ArithmeticCircuits.lean)
  and [conversion](../SigabaNeoStd/Lattices/GPU/Runtime/ConversionCircuits.lean)
  circuits take one unsigned port. It contains the concatenated input
  buffers in ABI order. Byte zero of the first input occupies the low bits.
  The [operator](../SigabaNeoStd/Lattices/GPU/Runtime/Operator.lean) splits
  the port at the buffer boundary and consumes zero coin bytes.
- The four [samplers](../SigabaNeoStd/Lattices/GPU/Runtime/Distributions.lean)
  use a uniform tape. They have no data inputs. The coin budget is eight
  bytes per allocated word. Every lane receives its full allocation even
  when it only needs the first few bits.
- The [reply encoding](../SigabaNeoStd/GPU/ReplyCodec.lean) places the raw
  output bytes below the 32-bit status. `exact_reply` and `faithful` give
  the two directions of the correspondence, including failures.

For example, `Scale.kernel_correct v h fit` relates the compiled
`lattice_rt_matrix_scale` entry to `(Scale.operator v).circuit` for all
scalar and matrix inputs. `GaussianSample.kernel_correct v h fit` does the
same for the finite Gaussian circuit. Use `.execution` for the PTX result
on the circuit tape, `.deterministic rfl` for an empty tape, and
`.distribution`, `.readbackLaw` or `.pageLaw` for the corresponding joint
laws of typed results, ABI replies or displayed results. The
[agreement](../SigabaNeoStd/GPU/CoinTape.lean) contains the exact tape
length and `Subcircuit.Refines`.

Each operator provides a gate builder and a proof that its wires give
the specified reply. The PTX execution theorem connects that reply to the
decoded image. The same wires generate the circuit and its equation page.

* Arithmetic uses adders, word products and
  [restoring division](../SigabaNeoStd/Circuit/Unsigned/PublicDivision.lean).
  For an `n`-bit dividend and a positive public divisor of `w` bits,
  `divide_work` charges at most `max 0 (n-w+1)` rows of `13*w+14` NANDs
  each, plus the dividend once. Shifts implement power-of-two reduction.
  The [equation](../SigabaNeoStd/Circuit/Unsigned/Term.lean) for a slice
  binds a half-length operation once and calls it twice. Its expression
  size grows logarithmically with the input width. This affects generation
  of the mathematical page, with no change to the charged wires.
* [Scale](../SigabaNeoStd/Lattices/GPU/Runtime/Pointwise.lean) and
  [Lift](../SigabaNeoStd/Lattices/GPU/Runtime/LayoutCircuits.lean) reduce a
  multiword scalar once per scalar index and limb, before selecting the sign.
  Each step reads one 64-bit word and carries a residue to the next step.
  For `S` scalars of `W` words and `L` limbs the circuit uses `S L W` steps.
  `Lift.gates_work` proves that broadcasting those residues costs no NANDs,
  including in evaluation form. Scale also multiplies once per coefficient.
* [Dense products](../SigabaNeoStd/Lattices/GPU/Runtime/MatrixCircuits.lean)
  with inner dimension `K`, `C` output columns, `L` limbs and degree `N`
  have `K C L N` right operand slots. The signed reduction of a compact
  word happens once per slot, independent of the output row count and
  the convolution offset. Both sides of the multiplier use the bit width
  of the largest residue. Inputs already fitting that width can use the
  product's final reduction. The direct convolution has `N²` terms per
  polynomial product, evaluation form has `N`.
* A [transform](../SigabaNeoStd/Lattices/GPU/Runtime/TransformCircuit.lean)
  of degree `N` uses shared arrays at each of `log₂ N` levels. A forward
  butterfly feeds a single twisted value to both outputs. An inverse
  butterfly multiplies only its difference by the twist. Both directions
  use `O(N log N)` word operations per polynomial and limb.
* [Multiplication by a monomial](../SigabaNeoStd/Lattices/GPU/Runtime/MonomialCircuit.lean)
  in coefficient form shifts a window of signed fields by a variable
  offset. Each layer drops unreachable fields. The exact cost in
  [`window_work`](../SigabaNeoStd/Circuit/Unsigned/Barrel.lean) gives
  `O(N log N)` word selectors per polynomial and limb. In evaluation
  form each limb's `N` powers feed all polynomials.
  [Automorphisms](../SigabaNeoStd/Lattices/GPU/Runtime/AutomorphismCircuit.lean)
  compute `N` address and sign records once for all polynomials and limbs.
  Each output then selects from `N` coefficients in its own limb. These
  selectors cost `O(N²)` word multiplexers per polynomial and limb.
* [Gadget decomposition](../SigabaNeoStd/Lattices/GPU/Runtime/DigitCircuit.lean)
  advances one quotient per digit of each retained coefficient. Each step
  produces a signed digit and the next quotient from one division. The
  `rounds_work` theorem charges one transition per digit. With `S` retained
  coefficients and `D` digits, the circuit uses `S D` transitions. Broadcast
  to `L` target limbs adds `S D L` conversions. Unsigned byte splitting of
  a full 64-bit word into a compact result uses only wires.
* [Basis conversion](../SigabaNeoStd/Lattices/GPU/Runtime/BasisCircuit.lean)
  shares one mixed-radix representative per source group and coefficient
  across the target limbs. Weighted conversion shares the normalized input
  words and computes the target-specific weighted sums separately.
* Uniform sampling selects the first successful word before reduction.
  The centered binomial sampler adds bit counts in a balanced tree.
  In the [Gaussian sampler](../SigabaNeoStd/Lattices/GPU/Runtime/GaussianCircuit.lean)
  the proof bounds the clock of each rejection loop in terms of the tape
  length. A proposal uses a linear number of ticks in the word budget
  `W + 1`. A tick can read from any of `W` words. With fixed register
  widths this gives `O(A (W+1)²)` gates per draw at `A` attempts.
  [`clock_work`](../SigabaNeoStd/Lattices/GPU/Runtime/GaussianCircuit/Clock.lean)
  counts the transition once per tick, including ticks after termination.

These theorems describe a launch with the parameters encoded by the Lean
specification. For example, the transform uses the supplied roots and
scales and basis conversion uses the supplied source and target tables.
The Python planner's selection of those values and composition of multiple
launches are tested separately. A submission needs its own family proof.

### Randomness and failure

Uniform residues use independent 64-bit rejection draws per coefficient
and limb. Signed interval, binomial and Gaussian draws use one integer per
coefficient shared by all limbs. `cbd_sample` subtracts two independent
population counts of length `eta`. `gaussian_sample` is an integer rejection
sampler with mass proportional to exp(−x²/(2σ²)) on the allowed signed
64-bit values. Its positive width is an integer or binary64 value through
2⁶³, so twice the squared numerator and each doubled remainder fit in
128 bits. It accepts a magnitude bound or a bound on centered residues. Set
`compact=True` for signed 64-bit outputs.

The [sampler](../SigabaNeoStd/Lattices/GPU/cuda/runtime/sampling.cuh)
uses a geometric proposal with a uniform remainder, or a uniform box for
short intervals. It compares fresh bits to rational probabilities. The
[Lean law](../SigabaNeoStd/Lattices/GPU/Runtime/Gaussian.lean) proves the
exponential acceptance identity. Its `extended` theorem sums the mass of
first accepting a value after each possible number of failed proposals.
For independent random draws, `distribution` identifies the mass at every
integer with the standard library's `gaussZ` conditioned by `PMF.filter`
on the signed 64-bit support and the chosen cutoff. `normalize_parameters`
proves that lowering an arbitrarily large CRT modulus or cutoff to the
device arguments preserves this law.

The [four distribution proofs](../SigabaNeoStd/Lattices/GPU/Runtime/Distributions.lean)
describe a single launch with a finite uniform tape. [`Sample.Law`](../SigabaNeoStd/Lattices/GPU/Runtime/SampleLaw.lean)
relates any observation of the ABI coin bytes, status and output to the
same observation of the Lean algorithm on uniform bits. It uses
[uniqueness of readback](../SigabaNeoStd/GPU/Readback.lean) and the exact
little-endian packing, including unused suffixes. The finite Gaussian
specification models the [proposal and acceptance loop](../SigabaNeoStd/Lattices/GPU/Runtime/GaussianSpec.lean)
with its bit and attempt budgets. The ideal law above assumes an unlimited
supply of independent draws. The finite theorem retains the probability of
exhaustion and makes no claim about the host retry loop.

A fixed tape can run out. An exhausted lane sets status 1 and the caller
must discard the result. For Gaussian and uniform rejection sampling, `Driver.sample`
extends every lane's original bit prefix and increases the attempt budget.
Redrawing short tapes on failure can bias the distribution.

### Certifying a submission

The caller chooses the submission, device implementation and image list.
[The audit](../tests/GPU.lean) binds the submission to its owner with
`SigabaNeo.Check.bindSubmission`. It reconstructs the entire expected
theorem type from the checked submission data. The only permitted goals
are in [the family interface](../SigabaNeoStd/GPU/Family.lean).

* `FixedCorrect u.data backend images` requires the implementation of
  `u.data.algorithm κ i` for every κ and algorithm index. The execution
  theorem covers every input and every tape. `fixed_deterministic` gives
  execution on an empty tape for deterministic signatures. `fixed_distribution` proves
  equality of the joint output law under the uniform byte convention.
* `GrowingCorrect u.data backend images` requires `u.data.Realized` and the
  complete interaction of the submitted NAND network for every κ, name
  and input. For every history the launch plan must return the exact
  next event of `u.data.network`. `growing_execution` also covers every
  framed bit string. `growing_read` links valid frames to each event.
  `growing_joint` gives equality of the output and final
  state for every common oracle handler. The contract leaves the external
  handler itself outside the implementation claim.

The theorem must be closed. Extra premises, checks at the problem's preview
index, a custom circuit with the same dimensions and a proof of the
submission's cost do not satisfy the goal. Every actual launch must use a
selected image. A controller must perform a launch on each path.
`images` is a nonempty explicit list of named artifacts with distinct
symbols. The audit compares their bytes against the current PTX module or
its extracted entry and dependencies, replays the submitted proof closure
and checks the standard axiom policy. This proves a statement about the
Lean backend and decoded PTX. CUDA compilation, the Python launcher and the
physical device remain outside the Lean kernel.

The source and runtime tests, the Gaussian weight calculation and the
individual subcircuit proofs above are separate results. They supply no
GPU certificate for ExpLUT or any other submission on their own.

### ExpLUT on runtime PTX

The [submission certificate](../AdvancedCryptography/PE/ExpLUT/GPU.lean)
binds `correct` to `AdvancedCryptography.ExpLUT.data`. It covers every κ,
algorithm name, input and external reply, including rejected inputs. The
submitted program supplies `setup`, `enc`, `keyGen`, `dec` and `Sim`.
Its original dimensions, modulus, tape lengths and NAND costs are unchanged.

The [staged interpreter](../SigabaNeoStd/Circuit/Staged/Program.lean)
uses the program's guards and buffer operations. Coverage is checked
before inlining. The [single-pass runner](../SigabaNeoStd/GPU/Staged/Controller.lean)
requests one block of bits per randomized component. It checks the exact
length before starting the component. Deterministic calls consume no
randomness. The [projection](../SigabaNeoStd/Circuit/Staged/Commands.lean)
expands each block into the original ordered fair draws for the proof.
Each call must resolve to its component meaning for
**every** parameter list, input and tape. Six host components handle
layout, constants and framing. The submission owns its table parser.
The [18 arithmetic and sampling components](../SigabaNeoStd/Lattices/GPU/Runtime/Components.lean)
use five entries extracted from `runtime.ptx`.

| PTX entry | Role |
| --- | --- |
| `lattice_rt_widen_add` | Add unsigned 32-bit limbs with the carry, including the event header and payload |
| `lattice_rt_window_dot` | Compute overlapping sums of 16-bit products for groups of independent negacyclic products |
| `lattice_rt_wide_lt` | Compare multiword integers, including the Gaussian acceptance tests |
| `lattice_rt_select` | Select words for signed routing, lookup coefficients, masks and residue conversion |
| `lattice_rt_bit_count` | Count packed tape bits for the centered binomial component |

Each [tile](../SigabaNeoStd/Lattices/GPU/Runtime/Tile.lean) has a proof
of admissible storage and execution of the decoded grid in the interleaved
model. The 2²⁰-element page size bounds transfers. A partial page, a
product with no terms, a carry past a word boundary and a width larger
than one page all have defined semantics. The host packs, aligns and
reconstructs limbs. It combines partial sums and reduces modulo 2ᴷ − 1.
This avoids assuming a factorization of the submitted modulus. The
[window layout](../SigabaNeoStd/Lattices/GPU/Runtime/Windows.lean)
packs multiple matrix entries in one grid and shares overlapping operand
windows. The host does not materialize the quadratic table of digit pairs.

The [finite Gaussian](../SigabaNeoStd/Lattices/GPU/Runtime/GaussianTape.lean)
uses the exact dyadic tape of the submitted component. Each coefficient
owns 8X² proposals. Its first accepted value wins and exhaustion gives
zero. A batch can stop once every coefficient has a value. It indexes the
supplied tape once, reads just the current proposals with the full stride
between coefficients, and keeps the earliest success in a compact array.
The tape allocation stays the same. The extensible `gaussian_sample` interface
described above is separate. Using it here would change the experiment.

* `event` proves execution of the next response directly from the variable-length
  history. `execution` and `read` cover the framed device interface.
  Both use the [submitted NAND plan](../SigabaNeo/Trusted/Circuit/Plan.lean)
  as the reference. Framing parses the supplied history and the device
  returns the full event code. There is no second circuit for replay and
  no maximum over possible histories.
* `online` proves equality of the full interaction trees for the single-pass
  interpreter with the modeled transport. `joint` specializes this result
  to the joint law of the output and the final oracle state.
* The certificate concerns these five entries. The [other 24 entries](#execution-proofs-for-the-runtime-entries)
  have their own execution proofs. The generic double CRT planner and the
  MP12 module are independent APIs.

The proof uses unbounded host storage. Even at κ = 0 and the smallest
positive width, the circuit gives b ≥ 8, K ≥ 589824 and N ≥ 512. The
`A^aut` tensor alone has 16 b K³ ring elements, or at least
991470287811447751905902592 bytes at the submitted encoding. Hardware
tests exercise the component calls on feasible inputs. They cannot run
a complete instance of that submitted setup on today's hardware.

## Reproduction

Run the entry regressions and the catalog checks from the project root.

```sh
python3 -B python/check_layout.py
lake build SigabaNeoStd.Lattices.GPU SigabaNeo.Trusted.Check
lake env lean -s 131072 tests/GPURuntimeProofs.lean
lake env lean -s 131072 tests/MP12Proofs.lean
gpu=SigabaNeoStd/Lattices/GPU/cuda
python3 -B "$gpu/check_gpu.py"
```

The normal test suite requires the GPU certificate for
`AdvancedCryptography.ExpLUT`. It checks that
`AdvancedCryptography/PE/ExpLUT/GPU.lean` exists before building, so a
deleted module's cached object cannot satisfy the test. In that module
the required closed theorem has the following type, with names relative to
`AdvancedCryptography.ExpLUT.GPU`.

```lean
theorem correct : SigabaNeo.Hardware.GrowingCorrect
    AdvancedCryptography.ExpLUT.data backend images
```

A missing source, missing theorem or failed GPU audit makes
`./tests/run.sh` fail. The [runtime entry tests](../tests/GPURuntimeProofs.lean)
and [MP12 tests](../tests/MP12Proofs.lean) separately check the public
theorem types, entry lists and allowed axioms.

For an implementation verdict, build the submission and its GPU proof
module, then pass all six fully qualified names. The owner and proof
module are Lake module names. The submission and certificate are theorem
names. The backend and image list are closed definitions.

```sh
lake -d "$project" build "$proof_module"
LEAN_PATH="$project/.lake/build/lib/lean" \
  python3 -B "$gpu/check_gpu.py" --lean --submission \
    "$owner" "$submission" "$proof_module" "$backend" "$images" "$theorem"
```

`--lean` without a target fails. No catalog flag can relax the requested
goal. The [audit](../tests/GPU.lean) uses `SigabaNeo.Check.replayModules`
on a disjoint import base and `proofAxioms` on the replayed declarations.
Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The
submission verdict from `sigaba verify` and approval of a problem reference
are separate checks. Rebuild modules using `include_str` if their literals
are stale after changing an artifact.

### Running the ExpLUT component tests

The [test](../tests/GPURuntime.lean) calls the same service as the
certificate. The standard suite runs all component tests on the default
kernel model and separately audits the family proof. Use `--protocol`
for framing, requests, tape validation and readback alone. Use `--cuda`
to run the complete component tests on the device. The
[transport](../SigabaNeoStd/Lattices/GPU/Runtime/CUDA.lean)
registers the selected image bytes once per process. The Python driver
checks them against the isolated entries, checks each launch against the
planner, and returns the raw bytes. The Lean continuation reads those
bytes. The driver does not implement a second copy of the arithmetic.

```sh
python3 -B python/check_layout.py
lake -d AdvancedCryptography build PE.ExpLUT.GPU SigabaNeoStd.Lattices.GPU.Runtime.CUDA
export LEAN_PATH="$PWD/AdvancedCryptography/.lake/build/lib/lean"
lake env lean -s 131072 --run tests/GPURuntime.lean
lake env lean -s 131072 --run tests/GPURuntime.lean --cuda
```

An optional argument after `--cuda` selects the exported
`gpu_driver.py`. The test covers all 25 component names, independent
matrix outputs in one grid, widths on both sides of 64 bits, exact
Gaussian tapes, early termination across three independent coefficient
tapes totaling 143,424 bits, rejection of short and long tapes, and the
output, draw and oracle encodings.

### CUDA and source audit

The pinned compiler is CUDA 13.1, nvcc V13.1.80. The optional
`--upstream` check reads the shared IR identifiers at revision
`3f183da88` in a local Git checkout. It skips scheme-specific names.
The [catalog](../SigabaNeoStd/Lattices/GPU/cuda/catalog.json) checks that
each of the 32 shared operations has one driver. Thirty use the generic
runtime and two use the [MP12 controllers](../SigabaNeoStd/Lattices/GPU/Trapdoor/README.md).
Several operations share a kernel and differ in their arguments or launch
sequence. The runtime also provides auxiliary operations.

```sh
gpu=SigabaNeoStd/Lattices/GPU/cuda
python3 -B "$gpu/check_gpu.py" --upstream /path/to/upstream --rebuild
python3 -B "$gpu/check_gpu.py" --export /tmp/sigaba-ptx
python3 -B "$gpu/test_runtime_gpu.py" --repeat 3
for tool in memcheck synccheck racecheck
do
  compute-sanitizer --tool "$tool" --target-processes application-only \
    --error-exitcode 91 python3 -B "$gpu/test_runtime_gpu.py"
done
```

`--rebuild` recompiles the runtime in a temporary directory, compares
the PTX bytes and assembles the module and all 29 isolated entries.
Use `--update-runtime` after an intentional runtime source change, then
rebuild the Lean bindings. `--export` writes `ptx/runtime.ptx`,
`kernels.json`, `gpu_runtime.py` and `gpu_driver.py`. The exported driver
checks the PTX digest and the complete dispatch table.

The [runtime tests](../SigabaNeoStd/Lattices/GPU/cuda/test_runtime_gpu.py)
compare against independent integer and random-tape calculations. The
[driver](../SigabaNeoStd/Lattices/GPU/cuda/gpu_driver.py) checks status,
guards and immutable inputs. It uses asynchronous copies on a nonblocking
stream and waits for an event at readback. Resident buffers can stay on
the device across submissions. The driver restores the caller's CUDA
context after initialization, execution and cleanup. Wrap any raw CUDA
calls on its resources in `with gpu.context():`. The MP12 module has its own
[build and device checks](../SigabaNeoStd/Lattices/GPU/Trapdoor/README.md#checks).

### Provenance

- The [runtime CUDA sources](../SigabaNeoStd/Lattices/GPU/cuda) and
  [MP12 sources](../SigabaNeoStd/Lattices/GPU/Trapdoor/cuda) each produce
  a single PTX module independent of the runtime arguments. Both modules
  are checked in so Lean can build without nvcc. For the generic runtime,
  [entry extraction](../SigabaNeoStd/GPU/PTX/EntryText.lean) retains the
  target header, shared declarations and reachable device functions.
  The decoder proofs establish ordinary Lean equalities for those literals.
- [The PTX adapter](../SigabaNeoStd/GPU/PTX.lean) imports `Front.Prog` from the
  [Lachesis fork](https://github.com/MachinaIO/Lachesis/tree/6accf87c32bc8a0a18c333435df9778cd9040dc9).
  Its root Lake package builds the front end and model on the same Lean and
  Mathlib versions as SigabaNeo. It imports FloatLib for the floating-point
  formats. [The pins](M0.md#pins) identify all three revisions.
  The fork extends [upstream bf40794](https://github.com/builtin-pb/Lachesis/tree/bf40794a187f21ede9e3550bc983d5f448fa6117)
  with carry and borrow, extended multiply-add, call-local storage and
  signed 64-bit conversions. These are the semantics previously carried by
  SigabaNeo. The optional GPU replay includes the imported model and formats.
- [The symbolic execution lemmas](../SigabaNeoStd/GPU/PTX) include upstream code
  under [its MIT license](../SigabaNeoStd/GPU/CUDA-LICENSE).
