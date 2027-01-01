# GPU implementation and verification

Follow these rules when implementing or reviewing GPU code. Check ownership,
asynchronous execution and memory growth on the production path even when
the tests pass. The rules follow [mxx GPU.md](https://github.com/MachinaIO/mxx/blob/3f183da88fa25da2e48ae7aa663cdf12973c315c/GPU.md).
See [the certificate guide](#verified-cuda-implementations-of-lattice-primitives)
for the Lean and CUDA checks in this repository.

## Principles for GPU implementation

mxx owns the CUDA and HIP runtime, wrappers and native sources in
`mxx-backends` under `crates/backends/gpu/` and `crates/backends/src/`.
Application graphs use the public backend API. A higher-level crate may
own a native kernel for one of its named subgraphs (`gpu_subgraph_kernel`)
using only `crates/backends/gpu/include/SubgraphKernel.h` from the backend.
Apply the same rules to such kernels.

In SigabaNeo, keep generic execution semantics under `SigabaNeoStd/GPU`
and reusable lattice operations under `SigabaNeoStd/Lattices/GPU`.
Keep application-specific CUDA sources, generated PTX, host code, circuits
and proofs in the application package.
Keep the original mxx CUDA functions and launch geometry. Extend the
decoder and proofs when a kernel uses a new instruction or execution
pattern. Never serialize or simplify a kernel to make a proof easier.

1. Minimize both the volume and the frequency of host/device transfers.
2. Minimize synchronization. Never use device-wide waits such as
   `cudaDeviceSynchronize`, `hipDeviceSynchronize` or `cuCtxSynchronize`.
   Use per-stream events. Keep `cudaStreamSynchronize` and
   `hipStreamSynchronize` out of asynchronous wrappers. Use stream-ordered
   allocation and release and asynchronous copies through `GpuPlatform.h`
   in mxx, or the corresponding CUDA driver operations here.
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

## Dataflow and memory

- Treat GPU failures as errors. Never use CPU fallback to mask a failed path.
- Batch allocations and launches across inputs and limbs. Avoid implicit
  synchronization in hot paths, including `to_compact_bytes`.
- Discover logical devices with `detected_gpu_device_ids` from
  `backend::poly_gpu::fleet` in mxx. Avoid a fixed `gpu_id` in parameters.
  Balance work across devices, keep every limb of a matrix together, and
  upload shared data once per device before entering a loop. Use copy nodes
  for inter-device transfers. Use `mxx_set_device` for native device selection.
- Keep matrices in evaluation form by default. Align NTT formats before
  comparing or concatenating matrices.
- Bound peak VRAM and RAM by configured parallelism, independently of
  `num_slots` and total gate count. Allow matrices of order `d × m_b` or
  `d × m_g`. Avoid `m_b²`, `m_g²` and `m_b × m_g` storage. Chunk and stream
  data, spill to disk, release large objects promptly and overlap loading,
  computation and storage.
- Reserve shared GPU `.h` headers for cross-file and Rust-facing declarations.
  Put implementations in `.cu` files under `crates/backends/gpu/src/` in mxx.

## Runtime validation

- Use the approved mechanism for device tests outside the sandbox. If access
  is denied, honor the decision, complete available checks and report that
  runtime validation is blocked. A successful build alone gives no device
  evidence.
- For multi-device changes in mxx, run the affected cases with
  `MXX_GPU_LOGICAL_DEVICES` unset, set to `0,0` and set to `0,0,0`. Repeated
  IDs exercise scheduling on one physical GPU. Claims about multiple physical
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

For mxx, select `MXX_GPU_BACKEND=cuda` or `MXX_GPU_BACKEND=hip` and build
with `cargo test -r --workspace --lib --features gpu --no-run`.
`scripts/run_tests.sh --gpu-compile` builds the selected backend.
`--gpu-run` runs the conditional ignored GPU unit checks for edited paths.
On a clean mxx checkout use
`PYTHONPATH=scripts/lib python3 -m repo_validation maybe-run-gpu-repeat --force`.
`GPU_TEST_FILTER` narrows the filter and `GPU_REPEAT_COUNT` defaults to 300.
Those commands grant no permission for device execution or integration tests.
This Lean package uses the [local reproduction commands](#reproduction) below.

## Verified CUDA implementations of lattice primitives

Import [`SigabaNeoStd.Lattices.GPU`](../SigabaNeoStd/Lattices/GPU.lean) or one of
the [circuit modules](../SigabaNeoStd/Lattices/GPU/Circuit). For instance, the
following file checks the two kinds of conclusion for a randomized primitive.

```lean
import SigabaNeoStd.Lattices.GPU.Circuit.BinomialLaw

open SigabaNeo.Lattices.GPU.WordOps

#check gaussianSample_correct
#check gaussianSample_distribution
#check gaussianSample_coeffLaw
#check SigabaNeo.Hardware.Kernel.Correct.execution
#check SigabaNeo.Hardware.Kernel.Correct.deterministic
```

The [catalog](../SigabaNeoStd/Lattices/GPU/cuda/mxx.json) records the exact
source revisions, compilation flags, kernel symbols, aliases, and theorem names.
All 32 shared IR identifiers from [mxx PR 181](https://github.com/MachinaIO/mxx/pull/181)
are registered once in `proofs.shared`. The standard library owns the two
[MP12 samplers](../SigabaNeoStd/Lattices/GPU/Trapdoor/README.md), including
their key format, controller, CUDA kernels and circuit proofs. Both operations
are available by importing `SigabaNeoStd.Lattices.GPU.Trapdoor`.
The [key-generation proof](../SigabaNeoStd/Lattices/GPU/Trapdoor/Compiled/KeyGeneration.lean)
and the [preimage proof](../SigabaNeoStd/Lattices/GPU/Trapdoor/Compiled/Sampler.lean)
compose the specialized launches for all supported radices and digit counts.
The preimage result covers all proposal retries, refinements, accepted
columns and exhaustion. It includes the complete signed output and status.
Use `check_mp12_gpu.py --certify-key BASE DIGITS` and
`check_mp12_gpu.py --certify-preimage BASE DIGITS` to match a fresh sm_89
build to the programs used by these proofs.
The [Fixed key generator](../SigabaNeoStd/Lattices/GPU/Trapdoor/Circuit/Key.lean)
has a `Hardware.Agreement` proof and a joint law for the decoded keys and
failure. The [Fixed preimage circuit](../SigabaNeoStd/Lattices/GPU/Trapdoor/Circuit/Preimage.lean)
accepts the key generator's output and a canonical target. Its [law](../SigabaNeoStd/Lattices/GPU/Trapdoor/Circuit/Law.lean)
includes the entire failure port and allows on-demand requests for independent
random bytes. [Reusing the key](../SigabaNeoStd/Lattices/GPU/Trapdoor/Circuit/Session.lean)
for up to `2^20` adaptive queries gives distance at most `2^-128` from
the public simulation.

For these two IR rows, `tapeModel`, `agreement` and `distribution` identify
the general circuit equations. The `compiled` field names the default build,
the parameterized execution theorem, joint readback law, reachable CUDA
entries and the compiler variants used as templates.
[The audit](../tests/GPU.lean) follows the execution definitions to the
decoded bodies and checks the symbols and bytes against their artifacts.
It also checks that each controller's `archived` theorem selects the
registered entries in order for the default build.
[The launch contracts](../SigabaNeoStd/Lattices/GPU/Trapdoor/README.md#composing-the-launches)
assume legal placement, preservation of the named bytes between launches
and a prepared key for sampling. They model the host control flow and
failure clears. These calls use the native sampler API. The other 30 shared
rows use kernel or controller certificates as described below.
The five scheme-specific IDs and the separate decryption and blind rotation
kernels are excluded. Some original CUDA symbols and files retain scheme prefixes.
The entry `mxx_bgv_ks_mul_rns64` supplies two ordinary dot products in one
launch. Only `mxx.row_dot_product` is registered for that entry.

## What the theorem checks

The public names are relative to `SigabaNeo.Lattices.GPU`. For a name `f`
in the table below, `f` is a [Fixed subcircuit](FIXED.md), `fGPU` is its
implementation, and `f_correct` relates them. The subcircuit includes the
NAND network, a plan and a checked equation page. Widths, dimensions, tables
and address bounds are parameters of the theorem. Every bit string at each
port of that instance is covered, including noncanonical words.

[`Kernel.Correct`](../SigabaNeoStd/GPU/Certificate.lean) and
[`NativeCorrect`](../SigabaNeoStd/GPU/Native.lean) share
[`Agreement`](../SigabaNeoStd/GPU/CoinTape.lean) with the controller.
A single-kernel certificate packages three facts.

1. The literal PTX decodes and the launch fits the ABI address space. For every
   admissible layout, input and tape the execution terminates with the specified
   status and output bytes. The result encoding is injective.
2. The number of bits consumed by the circuit equals eight times the number of
   coin bytes. Deterministic calls use the empty tape.
3. `Subcircuit.Refines` equates the typed result with the circuit on **every**
   input and tape. Applying `.execution` gives the machine statement with
   the circuit result directly in the readback. For a zero-byte tape,
   `.deterministic rfl` specializes this statement to the empty buffer.

The `_distribution` theorems use the little-endian
[byte permutation](../SigabaNeoStd/GPU/CoinTape.lean) from uniform finite bit
tapes to uniform byte strings. The PMF is over the **whole output tuple**.
Rejection, correlations between limbs and any unused high bits are included.
`.readbackLaw` and `.pageLaw` also give the encoded and displayed result laws.

[`NativeCorrect`](../SigabaNeoStd/GPU/Native.lean) uses the original by-value
descriptors for copy, projection and gather kernels. It includes the argument
layout and any required output initialization.
[`Controller.Correct`](../SigabaNeoStd/GPU/Controller.lean) composes launches
and pure host functions. Each device invocation carries a proof for its
specific image. Batches are indexed families of independent calls. A bind
waits for the previous result. The controller's execution theorem includes
all launches. The Python driver is a test harness for these calling conventions.

### Reading the result as a mathematical value

The word projections use [`wordResult`](../SigabaNeoStd/Lattices/GPU/Circuit/Result.lean).
For each public, valid parameter choice they refer to the same typed
subcircuit as the machine certificate. They state separately any additional
bounds needed to interpret a machine word as a canonical residue.

- [Arithmetic](../SigabaNeoStd/Lattices/GPU/Circuit/Arithmetic.lean) covers
  modular addition, subtraction, negation, scaling, both row products, base
  and centered lifts, transpose, rounding and base-four digits. The centered
  lift sends a tie at half the source modulus to the negative representative.
- [`WordOps.matrixMul_mod`](../SigabaNeoStd/Lattices/GPU/Circuit/Strided.lean)
  identifies the positive-length path with a signed convolution in `ZMod`.
  With binary selectors and reduced coefficients, up to 1,024 terms, a
  modulus of at most 2¹⁹ and a ceiling reciprocal, the sum is at most 2⁴⁵.
  The proof checks the reciprocal error.
  [`WordOps.matrixMul_gadget`](../SigabaNeoStd/Lattices/GPU/Circuit/Gadget.lean)
  identifies the zero-length path with the selected powers of 64.
- [`Rns.negacyclicMul_ring`](../SigabaNeoStd/Lattices/GPU/Circuit/Negacyclic.lean)
  computes the coefficients of multiplication on `Cslib.Negacyclic (ZMod q) N`.
  [`packResidues`](../SigabaNeoStd/Lattices/GPU/Buffers.lean) uses the ABI's
  little-endian vector encoding.
- [Uniform laws](../SigabaNeoStd/Lattices/GPU/Circuit/UniformLaw.lean)
  identify the byte interval and both finite rejection profiles. For a
  uniform candidate below `N`, modulus `q` and `t` draws, the probability
  of exhaustion is `((N % q) / N)^t`. Each successful residue has the
  same mass, given by [`Rejection.law_some`](../SigabaNeoStd/Lattices/Algo/Rejection.lean).
  The 33-bit profile packs two residues from the same successful candidate.
  The 64-bit profile retains every successful coefficient even if the shared
  failure bit is set.
- [Binomial laws](../SigabaNeoStd/Lattices/GPU/Circuit/BinomialLaw.lean)
  give the independent product of `ModuleLWE.coeffLaw` over all coefficients,
  for both the bit-packed and byte-aligned coin formats.

### Execution models

All three models use the same decoded instruction bodies. The order is
explicit in the certificate.

- `.lachesis` is the default for the single-lane mxx word and RNS kernels.
  It uses [the adapter to the Lachesis package](../SigabaNeoStd/GPU/PTX.lean).
- `.grounded` is used for the independent matrix and row-product lanes.
  [The order predicate](../SigabaNeoStd/GPU/PTX/Grid/Order.lean) adds an
  acyclicity requirement on reads from writes and earlier instructions.
  The proof constructs an admitted execution and checks all grounded
  admitted executions. This extra condition matters because the model's
  dependency relation can omit address and register dependencies.
- `.interleaved` and native launches use
  [an instruction interleaving model](../SigabaNeoStd/GPU/PTX/Block/Semantics.lean).
  Every enabled schedule must make progress, preserve read-only memory and
  finish with the same bytes. The model includes shared memory, collective
  barriers, device-scope acquire/release additions and successful acquire
  polls. Failed spins are stuttering steps. Cooperative launch requires
  concurrent residency. The test driver queries occupancy before launch.

These are functional correctness statements for decoded PTX under the
indicated execution models. They do not verify the CUDA compiler, PTX JIT,
driver, host test code, weak-memory refinement of the interleaving model,
randomness source, latency or side-channel properties.

## Shared IR profiles

An IR ID gives the operand types. The concrete **profile** specifies the
packing and calculation. For example, the mxx `transpose` reverses and
negates polynomial coefficients. Applying a dense matrix transpose to that
buffer would give a different function. The following profiles belong to the
standard library. The table omits the `mxx.` prefix.

| IR ID | Subcircuit | Profile |
| --- | --- | --- |
| `matrix_add` | `Matrix.matrixAdd` | RNS sum, one conditional subtraction |
| `matrix_sub` | `Matrix.matrixSub` | RNS difference, one conditional addition |
| `matrix_neg` | `Matrix.matrixNegate` | RNS negation with zero preserved |
| `matrix_scale` | `Rns.matrixScale` | Runtime scalar and one coefficient limb, normalized 128-by-64 reduction |
| `matrix_mul` | `WordOps.matrixMul` | Both mxx paths, a strided negacyclic sum or a gadget column when the term count is zero |
| `ring_automorphism` | `Automorphism.ringAutomorphism` | Bit-reversed evaluation slots, runtime exponent, power-of-two degree |
| `multiply_monomial` | `WordOps.multiplyMonomial` | Exponent and sign, the fixed two-limb degree-1024 profile |
| `modulus_switch` | `WordOps.modulusSwitch` | Rounded scaling of a word by 2048 over 2³² |
| `modulus_reduce` | `Project.modulusReduce` | Unscaled projection onto selected RNS limbs, 32- or 64-bit CUDA specialization |
| `rns_mod_up` | `Switching.rnsModUp` | Cooperative basis extension with a runtime table |
| `rns_mod_down` | `Switching.rnsModDown` | Cooperative basis reduction with a runtime table and optional base addition |
| `rns_mod_up_unary` | `Switching.rnsModUpUnary` | Extension with a fixed table |
| `rns_mod_down_unary` | `Switching.rnsModDownUnary` | Alias of the fixed-table block switch |
| `block_mod_switch` | `Switching.blockModSwitch` | Fixed-table reduction without the base addition |
| `transpose` | `WordOps.transpose` | Constant pair preserved, reversed tail negated with the two mxx moduli |
| `slice` | `Gather.slice` | Prefix of length `n` with `0 < n ≤ m < 2³²`, both word sizes |
| `concat` | `Concat.concat` | Rows, columns or block diagonal, 1–8 limbs per copy batch |
| `gadget_decompose` | `WordOps.gadgetDecompose` | Base-four digits of the rounded upper 16 bits, including a partial last group |
| `extract_coefficient` | `Gather.extractCoefficient` | Runtime index with zero for out-of-range access, both word sizes |
| `lift_to_const_poly` | `WordOps.liftToConstPoly` | Byte view of the constant coefficient |
| `pack_poly_coeffs` | `WordOps.packPolyCoeffs` | One message word encoded as a signed eighth of the torus |
| `threshold_decode` | `WordOps.thresholdDecode` | One bit from the first and last bytes |
| `select` | `Rns.select` | A byte flag and two limb arrays |
| `inner_product` | `WordOps.innerProduct` | One row of the batch product |
| `batch_inner_product` | `WordOps.batchInnerProduct` | The same row circuit as `row_select_sum`, with 630 columns |
| `row_select_sum` | `WordOps.rowSelectSum` | Runtime row and column bounds, low 32 bits of the row sum |
| `row_dot_product` | `Product.rowDotProduct` | Two rows of RNS dot products over evaluation slots |
| `uniform_residue_sample` | `WordOps.uniformResidueSample` | First accepted 33-bit candidate in 128 trials, two limbs and failure flag |
| `uniform_interval_sample` | `WordOps.uniformIntervalSample` | Uniform byte from the coin tile |
| `gaussian_sample` | `WordOps.gaussianSample` | mxx's difference of two 129-bit population counts modulo `q` |
| `trapdoor_sample` | `Trapdoor.trapdoorSample` | No inputs. Returns the public row and secret matrix in one key port with an abort bit. |
| `preimage_sample` | `Trapdoor.preimageSample` | A key port and a canonical target polynomial. Returns a signed preimage with a failure flag. |

Matrix addition, subtraction and negation use the 256-thread PR 181 grid,
including its final partial block. No serial versions of these operations
are registered. The row product uses 256 lanes and 8,192 slots per limb.
[`Product.row_dot`](../SigabaNeoStd/Lattices/GPU/Run/Product/Dot.lean) gives
the modular sum for reduced operands, `2⁵¹ ≤ q < 2⁵⁷` and reciprocal
`⌊2¹¹⁴/q⌋`. The word-level certificate itself does not need these restrictions.

The `WordOps` rows and the coefficient operations `Rns.matrixScale` and
`Rns.select` retain the single-thread ABI registered by mxx. In particular,
`matrix_mul` computes the strided sum or gadget column described above.
The native dense matrix kernels in mxx have different interfaces and
are outside these profiles.

The table conversions operate on 8,192 slots with 49,168 words per table,
256 lanes per block and 16,896 bytes of dynamic shared memory. For the runtime
port, a zero divisor is encoded as one. [`RuntimeTable.raw`](../SigabaNeoStd/Lattices/GPU/Circuit/RuntimeTable.lean)
proves that valid inputs reach the kernel unchanged. The four split-phase
entries for each conversion are retained from mxx as GPU regression references.
The certificates and exports use the cooperative entries.

For native projection a call covers up to 64 source limbs and 65,535 groups of
128 coefficients. Each input of a copy batch has at most 65,535 polynomials.
Indexed gather clears the result before the launch so an out-of-range index
reads back as zero. A prefix slice writes all of its result directly.

All five shared samplers have distribution theorems. The name `gaussian_sample` denotes a centered binomial sampler in
this ABI. The proof concerns this exact finite law. A continuous or ideal
discrete Gaussian would have a different law.

`proofs.additional` contains constituent RNS operations, a batched
coefficient-basis change and the original two-limb word profiles for
extraction and slicing. The word profiles reuse one CUDA entry. They are
separate from the runtime-indexed gather.

## Reproduction

From the SigabaNeo project root, with the pinned Lake dependencies available,
run the following checks. Lean builds and checks the saved compiler output
without a CUDA toolkit or an mxx checkout.

```sh
python3 -B python/check_layout.py
lake build SigabaNeoStd.Lattices.GPU SigabaNeo.Trusted.Check
gpu=SigabaNeoStd/Lattices/GPU/cuda
python3 -B "$gpu/check_gpu.py" --lean
```

[`check_gpu.py`](../SigabaNeoStd/Lattices/GPU/cuda/check_gpu.py) checks source
and PTX hashes, symbol sets, entry selection, opcodes and aliases. With
`--lean` it compares the PTX bytes with the built Lean literals. For each
catalog entry the test checks that the conclusion names the implementation
and subcircuit. For a tape model it checks the agreement statement and
the law of the output on uniform bytes. For PTX certificates it checks
that the artifact holds the registered symbol and bytes.
For a single entry it checks definitional equality of the selected image in
the Lean kernel. For controllers and the two-width projection it follows the
implementation definitions to check the set of images.
A stale build can survive a change to an `include_str` input. If this
happens, rebuild its importing file in `Artifacts` before retrying.

For an independent kernel replay, allow substantial time, memory and stack
space.

```sh
ulimit -s 131072
LEAN_NUM_THREADS=3 lake env lean -s 131072 --run tests/GPU.lean
```

[The replay test](../tests/GPU.lean) uses `SigabaNeo.Check.replayModules`
on a disjoint import base and `proofAxioms` on the replayed results. The
only allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.
These are library theorems. A `sigaba verify` submission verdict requires an
actual problem and submission, and approval of a problem reference is a
separate step.

### CUDA and source audit

The compiler used for the pinned artifacts is CUDA 13.1, nvcc V13.1.80.
For an independent source comparison the mxx checkout must contain all the
Git objects recorded in the catalog. Its working tree may be on any branch.
Each option is usable separately.

```sh
gpu=SigabaNeoStd/Lattices/GPU/cuda
python3 -B "$gpu/check_gpu.py" --mxx /path/to/mxx --rebuild --lean
python3 -B "$gpu/check_gpu.py" --export /tmp/sigaba-ptx
python3 -B "$gpu/test_gpu.py" --repeat 3
for tool in memcheck synccheck racecheck
do
  compute-sanitizer --tool "$tool" --target-processes application-only \
    --error-exitcode 91 python3 -B "$gpu/test_gpu.py"
done
```

`--rebuild` regenerates every module and assembles each certified entry with
`ptxas` in a temporary directory. After all requested checks pass,
`--export` writes a `kernels.json` and the actual single-entry bytes for
the ABI-v1 bindings. In this export,
`mxx.extract_coefficient` and `mxx.slice` select the two-limb `tfhe_extract`
profiles. The native gather entries in the table use their own descriptors
and are excluded from the ABI-v1 export.

[The device tests](../SigabaNeoStd/Lattices/GPU/cuda/test_gpu.py)
compare output bytes, status, guards and read-only data. They exercise
both the complete nvcc module and the certified entry for multi-entry modules.
The [test driver](../SigabaNeoStd/Lattices/GPU/cuda/gpu_driver.py) reuses
pinned staging memory and a stream-ordered device allocation. It submits
asynchronous transfers on a nonblocking stream and waits for an event at
the readback boundary. The transfer includes guards and read-only views
to check for stray writes. Independent calls can share immutable inputs
and have separate output and status views. Each split RNS phase reads
the preceding output on the same stream. All four outputs are checked
after one download.

Tests report kernel invocations, host submissions and readbacks
separately. The driver uses `ptxas` for all PTX 9.1 images so that drivers
limited to PTX 9.0 can load them as cubins.
The GPU must support the recorded targets, memory pools and cooperative launch.

### Provenance

- [The CUDA sources](../SigabaNeoStd/Lattices/GPU/cuda) are the implementation.
  [Generated PTX](../SigabaNeoStd/Lattices/GPU/cuda/generated) is checked in
  to make proofs reproducible without running nvcc. Multi-entry modules
  are stored once. [The extractor](../SigabaNeoStd/GPU/PTX/EntryText.lean)
  keeps the target header, referenced shared declarations and original entry.
  The proof generator builds ordinary Lean equalities for decoding that literal.
- mxx `3f183da88` supplies the shared IR, parallel matrix operations,
  paired row product and cooperative RNS kernels. The manifest selects
  unmodified ranges of `lattice_ir_abi_v1.cu`. Removing unrelated entries
  changes the nvcc function number in local branch labels. The audit checks
  byte equality against the original PTX after consistently normalizing
  only that number within each function. It also checks the original
  module hash against the mxx registry. The automorphism entry uses the
  original slot permutation and dispatch loop with a six-argument ABI
  adapter. Its source ranges select only the required functions from
  the upstream headers.
- mxx `4e37b9c3c` supplies the word and coefficient kernels. Their original
  single-thread launch is part of their ABI. The build follows mxx's
  header-version adjustment and comment stripping where the original
  artifact uses them. The original symbol names survive compilation.
- mxx `474fd52a4` supplies the native CUDA matrix operations. The catalog
  records the source ranges and the two template instantiations.
- [The PTX adapter](../SigabaNeoStd/GPU/PTX.lean) imports `Front.Prog` from the
  [Lachesis fork](https://github.com/MachinaIO/Lachesis/tree/6accf87c32bc8a0a18c333435df9778cd9040dc9).
  Its root Lake package builds the front end and model on the same Lean and
  Mathlib versions as SigabaNeo. It imports FloatLib for the floating-point
  formats. [The pins](M0.md#pins) identify all three revisions.
  The fork extends [upstream bf40794](https://github.com/builtin-pb/Lachesis/tree/bf40794a187f21ede9e3550bc983d5f448fa6117)
  with carry and borrow, extended multiply-add, call-local storage and
  signed 64-bit conversions. These are the semantics previously carried by
  SigabaNeo. The optional GPU replay includes the imported model and formats.
- [The symbolic execution lemmas](../SigabaNeoStd/GPU/PTX) include mxx code
  under [its MIT license](../SigabaNeoStd/GPU/MXX-LICENSE).
