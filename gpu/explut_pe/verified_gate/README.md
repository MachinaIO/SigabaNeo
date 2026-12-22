# Serialized PTX execution of finite PE gates

This backend makes each PE circuit operation one synchronized invocation of
[gate.ptx](gate.ptx). A transition can read an accumulator, an input symbol
and a memory cell. Two 54-bit words hold all eighteen possible answers.
A single thread selects one six-bit answer and stores it in a private,
aligned eight-byte allocation. The host runs the same stage and pipeline
functions in [Dispatch](VerifiedGate/Dispatch.lean) with either a CUDA
request callback or the relational semantics of all allowed executions.

## Build and test

Use the pinned AdvancedEncryption toolchain in this directory. First
materialize the sources with the sibling [Lachesis bootstrap](../LACHESIS_VERIFICATION.md)
and build the AdvancedEncryption project. Then run from `gpu/explut_pe`

```sh
make verified-gate
make verified-gate-gpu
```

The first target builds the joint Lean project, tests the host transport,
decodes the physical file, compares it to the embedded bytes and checks the
axioms of every theorem in every local module. The second target assembles
the source for sm_89, checks its digest and runs the transport tests on a
CUDA device. Set `CUDA_HOME` if needed. The driver uses the CUDA Driver API
and loads the PTX itself through `cuModuleLoadData`. The assembler check
does not substitute its output for the tested source.

Lachesis is pinned at `bf40794a187f21ede9e3550bc983d5f448fa6117`.
The joint project recompiles the same parser, model and FloatLib sources
on Lean 4.36.0-rc2. [prepare.py](prepare.py) copies the dependent existence
and program proofs into the local build directory, adjusts induction case
names and set notation, and exposes five private helper lemmas. The
original Lean 4.35 checkout remains unchanged.

## Proof routes

* [Binding](VerifiedGate/Binding.lean) proves `decoded` from the literal
  703 bytes. The kernel checks the lexer, target, syntax tree, register
  allocation, each body step and code generation. Intermediate term
  generators compute statements and congruence proofs. The unmodified
  `decodeKernelText` is the left side of the final equality. Native decoding
  in [Inspect](Inspect.lean) is a separate regression test.
* [Source](VerifiedGate/Source.lean) defines `fromText` by name selection,
  complete Lachesis runs, admitted executions and the last observable store.
  `source_packet` establishes launch admission, safety and an if-and-only-if
  for the output. The reverse direction gives existence. The forward
  direction fixes all eight bytes. No accepted-execution witness or
  per-launch simulation hypothesis is supplied by the caller.
* [Stream](VerifiedGate/Stream.lean) composes those executions in order,
  resetting the result word between kernels. [Frame](VerifiedGate/Frame.lean)
  relates the executable state to the circuit interpreter. `source_execution`
  identifies the resulting Setup, KeyGen, Enc and Dec transcript for every
  legal tape, including intermediate aborts. [Concrete](VerifiedGate/Concrete.lean)
  instantiates the gate and machine witnesses for small, smallNoisy, their
  23-attempt variants and the four calendar layouts. Both authorized and
  unauthorized predicates are covered by equivalence. Only the former have
  a guarantee on the recovered bit.
* [FileSuite](VerifiedGate/FileSuite.lean) proves `FileDriver.one_generator`.
  One fixed transition function and clock polynomial handle all eight
  direct-transform configurations. For each configuration and every
  predicate and input, there is a unique output function of the raw bytes
  for the parsed PTX. [Files](VerifiedGate/Files.lean) proves agreement
  with physical replay, the joint PMF after generation and reload, and
  exact transfer of failure probabilities. The generator receives a
  reusable layout in its request. The [cost assumptions](../EQUIVALENCE_VERIFICATION.md#one-machine-for-all-four-program-files)
  state which dimensions may vary.
* [Radix](VerifiedGate/Radix.lean) covers the fast fixed-point FFT on
  all three profiles and the optional exact spectral test on calendar.
  One set of circuits per profile and number of attempts works for every
  predicate and tape. With at least 23 row attempts and five extension
  candidates, the authorized failure bounds are 1.202e-11 for small,
  1.26e-11 for smallNoisy and 4.391e-15 for calendar, using fair coins.
* [Packed](VerifiedGate/Packed.lean) compares the parsed gate source
  against the packed calendar source model on the same three byte
  arrays. `Radix.channel` and `Radix.generated` cover every observed
  transcript, including aborts, for general immutable providers and
  the deterministic test generator respectively. The version with no
  spectral guard requires admissible Setup on success. For the guarded
  version `Radix.scheduled` gives existence and uniqueness and
  `Radix.channel_law` gives the joint law under a fair selected view.
  The proof covers all gate lists implementing those stage contracts.
* [Store](VerifiedGate/Store.lean) identifies the three independent stage
  reservations with the byte tape in [Entropy](VerifiedGate/Entropy.lean).
  `Indexed.key_read` also covers noncontiguous reads. `source_joint` gives
  the exact joint PMF for a uniform byte source. `Entropy.transfer` carries a
  bound on the distance of an external source to the transcript law.
  [Trials](VerifiedGate/Trials.lean) verifies the optional fresh-tape
  restart before publication. A transport error is separate from an abort.

## Execution boundary

Use `runStage`, `runPipeline`, `runTrials`, `Entropy.run` or
`Entropy.runFrom` with a driver path and a program image or bundle.
`Entropy.run` checks the byte array length. `runFrom` consumes precisely
one reservation, leaving a stream suffix for the caller. The host sends
the embedded source to the driver first. The driver refuses different PTX
bytes. A 28-byte little-endian request carries three 32-bit fields and two
64-bit tables, and an eight-byte reply carries the result. PE tapes have
MSB-first bit order independently of that transport.

## Running generated files

[FileDriver.run](VerifiedGate/FileDriver.lean) accepts a driver path,
a function from stage ID to file path, the input wiring and the raw
coin bytes. Each program file uses one byte per Boolean, 0 or 1. The
coin tape is packed MSB first. The reader checks that decoding and
re-encoding all four files preserves every byte and that Dec asks for
zero coins. The other three coin counts and all four cell bounds come
from the file headers. Rejecting the input issues no PTX packet.
File I/O failures raise exceptions. A valid program that aborts has a
transcript with empty output words.

[Listing.put](../../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/FileBytes.lean)
converts the generator output to this format. Use
[Listing.*Files](../../../AdvancedEncryption/PE/ExpLUT/Practical/Correctness/ProfileFiles.lean)
for the four files of a particular configuration. The source of the
files matters. A different canonical program can pass the format check.
The proof uses the exact bytes emitted by the certified generator.

## Regression coverage

The tests on host and RTX 4080 SUPER include 256 mixed requests, ten
negative controls, 1,152 packed cases, four dependent example stages,
empty input, valid and invalid tape reservations, retry exhaustion and
early success. The real one-symbol ternary sampler ran on four tapes
through all 33,030 gates per tape, covering all three residues and abort.
The file tests write four short arithmetic programs, check eight
dependent executions, six rejections before dispatch and one disk replay.
The audit checked 567 theorem constants across 29 modules with dependencies
limited to propext, Classical.choice and Quot.sound.

The serialized design has one launch per gate. The large PE programs are
mathematical witnesses and their full GPU execution has not been measured.
The optimized dense and tiled CUDA engines have different programs. Their
proof coverage is tracked [separately](../LACHESIS_VERIFICATION.md).
The claim here is relative to the Lean kernel, standard axioms and Lachesis
semantics. File I/O, Lean compilation, C++ host code, result copies,
allocation and synchronization by the driver, the PTX JIT, hardware and
external randomness remain operational trust boundaries. There is no
claim about timing leakage, a deterministic generator being fair, or
cryptographic security of the parameter family.
