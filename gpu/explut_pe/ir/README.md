# Typed ExpLUT graphs

The same graph describes the PE stages for both proof toolchains. It borrows
three ideas from the mxx DSL at revision `1ddf8d93c` in
`crates/dsl/SPEC.md` and `crates/ir-core/LEAN-SPEC.md`. A node defines a
value once, ring elements carry an ordered CRT basis, and the profile fixes
shapes and coin reservations before a caller supplies data. The grammar and
Lean implementations here are specific to ExpLUT. Building this directory
requires no mxx checkout.

## Run

From `gpu/explut_pe`, first set up the two Lean projects as in
[the verification guide](../EQUIVALENCE_VERIFICATION.md). Then run

```sh
make pe-ir
(cd lachesis_verify && lake env lean --run ../ir/Graph.lean check ../ir/protocol.peir)
(cd lachesis_verify && lake env lean --run ../ir/Graph.lean emit) > /tmp/protocol.peir
cmp /tmp/protocol.peir ir/protocol.peir
```

Both toolchains parse [protocol.peir](protocol.peir). The Make target checks
the generated source, exercises rejection, derives the two dense schedules
for each width and links eight sets of generator requests and lazy emitters.
It also injects a failure at each of the 29 node visits, checks the order of
the ten sampler commands and tests all 520 paths for the two field choices
at radix 2 and 16. Input values in the failure-injection test are unit tokens.
It does not materialize the full gate lists or launch the GPU. The expanded
gate implementation is large. Use `make verified-gate` for its proof audit and
driver tests and `make verified-gate-gpu` for the GPU driver tests.

## Reading the program

The header is `ExpLUT 1`. The four sections are Setup, KeyGen, Enc and Dec.
Each section starts with one typed input. Each line has an operation and
a postfix expression. On success the line publishes its result. A return
ends the section. Spaces separate tokens and LF separates lines.

| Expression | Effect |
|---|---|
| `unit` | Push the empty input. |
| `ref n` | Read the handle at distance n. The newest result is 0. |
| `fst`, `snd` | Select one field of the pair on top. |
| `pair` | Pop the right and left values, then push their ordered pair. |

For example, the first three Setup lines are

```text
trap unit
left unit
lift ref 0 ref 1 pair
```

The lift receives the left vector and the trapdoor matrix in that order.
Later references to the matrix reuse the same draw. Encryption has no
trapdoor input. Its two ciphertext operations share one ternary secret.

The compiler checks every handle, product field, result type and draw site.
It distinguishes a malformed graph, an unsupported well-typed program and
a valid run that aborts. The general interpreter can evaluate well-typed
variants. Specialized lowering recognizes the exact four canonical bodies.
Swapping independent random instructions requires a separate schedule
equivalence proof before specialization can accept that optimization.

## What is proved

The shared [Lean sources](../../../AdvancedEncryption/PE/ExpLUT/Practical/IR)
contain no backend callbacks in the syntax. The Std-only modules compile on
both Lean 4.35 and 4.36. The mathematical interpretation uses 4.36.

* `ExpLUTIR.source_eq` binds the repository file through `include_str`.
  `ExpLUTIR.roundtrip` recovers every bundle from printed characters.
  `Expr.inferred`, `Graph.checked` and `no_redraw` cover reconstruction and
  typed draw-site checks. `Graph.congr` lifts per-operation equality, including
  aborts, to the whole graph.
* `Graph.traced` gives the executed prefix up to and including an abort.
  `IR.local_read` and `IR.masked` prove that each draw can see only its
  reserved tape addresses. Clearing every other bit preserves the result,
  even on short tapes. This concerns information flow in the semantics.
  It does not bound timing or physical memory accesses.
* `IR.Sampler.one_preparation` hoists trap-dependent FFT and LDL out of
  the column and retry loops. `IR.Sampler.execute_dense` and
  `IR.Sampler.execute_fast` interpret the same typed commands with two
  arithmetic implementations. The LDL program computes each pivot and
  Schur update. No candidate factor is supplied as an input. Adaptive
  gadget centers are recomputed after each digit write.
* `IR.Eval.separated` and `IR.Eval.reuse` prove that the public route
  and product matrices stored at each edge can be read by an arbitrary
  sequence of ciphertext passes. The branch layout uses two radix positions.
  A parent index is a `Fin` bounded by the current edge number.
  `IR.Backend.agrees` identifies all four encoded stages including invalid
  inputs. `IR.Accelerator.fft` adds the packed NTT representation of the
  extended vector and phase in calendar decryption.
* `IR.machine_eq`, `IR.suite` and `IR.fast_eq` identify the encoded finite
  protocol, including the classical, indexed, column-retry and fast calendar
  policies. `IR.law` relates the joint observations to the reference machines.
* `IR.fromText` maps supported text to the four generator inputs and four
  files. `IR.uniform` uses one clocked generator with a public layout packet.
  `VerifiedGate.Frontend.execution` and `distribution` link the text to the
  parsed [gate PTX](../verified_gate/gate.ptx) and to the tape-machine law.
  `Frontend.file_program` and `file_law` compare the lowered program to
  gate execution with serialized files. `Frontend.fast_program` relates
  the fast calendar program, packed channel and gate execution for a
  supplied correct gate listing with the stated guard.
* [IRBranch.lean](../lachesis_verify/ExpLUT/IRBranch.lean) expands each
  edge to switch, digits, multiply, product and save or helper. The launch
  order is independent of the runtime field. `ir_multiply` uses the field
  read from key memory and requires its value to be below two.
  `ir_switch`, `ir_digit`, `ir_helper` and `ir_lut` identify the argument
  bytes' addresses in the dense launch packets.
* [IRSchedule.lean](../lachesis_verify/ExpLUT/IRSchedule.lean) expands fused
  operations and the per-step evaluation loop. `ir_jobs` proves exact host
  and kernel order for any dense shape. `ir_history` transfers a successful
  instrumented run to the original heap history and arbitrary lane orders.
  It requires the dense shape condition and successful execution.

A schedule equality does not prove the arithmetic inside a fused kernel.
The optimized dense and streamed CUDA implementations need their own
instruction and memory proofs. Driver, hardware and external coin-source
assumptions also remain distinct from the graph semantics.

## Direct transform and LDL preparation

The [word program](../../../AdvancedEncryption/PE/ExpLUT/Practical/IR/ScalarCode.lean)
is shared source between both Lean toolchains. It exposes each signed
Q64.64 operation, including division, square root and sticky errors.
`Parameters.batch` constructs the scales and roots once, transforms the
trap, forms the lower Gram triangle, runs the pivot and Schur update loops
and scales the factors. Only a fully successful bank is published.
The initial matrix scratch can have arbitrary contents.

* [LDL.lean](../lachesis_verify/ExpLUT/LDL.lean) proves existence of a
  modular PTX probe trace for this program. `ldl_batch_probes` characterizes
  publication in terms of the success of each pivot sweep. Probe calls use
  separate scalar executions. The fused instruction stream requires a
  further refinement.
* [WordBatch.lean](../../../AdvancedEncryption/PE/ExpLUT/Practical/IR/WordBatch.lean)
  proves that every successfully published cell, including the upper
  triangle and the transformed trap, agrees with the direct finite
  sampler. The format assumptions cover the root table, scale bytes and
  dimension. `small_batch`, `noisy_batch` and `calendar_batch` also prove
  success from the corresponding spectral admission bounds of 340,
  340 and 21000. The calendar theorem here concerns direct summation.
  Its radix-two implementation has a separate numerical proof.

Run `make pe-ir-words` here for a byte comparison of the CPU and both Lean
evaluators. `make ARCH=sm_89 pe-ir-words-gpu` includes the device. The
regression vectors exercise 720 scalar outputs and 21 frequency slots
with four rows at length 16, including initialization and pivot failures.
Four additional draws exercise the in-place application and inverse
transform, including two injected failures. These are bounded differential
tests.

## Online use of the direct bank

[Panel.lean](../../../AdvancedEncryption/PE/ExpLUT/Practical/IR/Panel.lean)
describes an offline factor bank shared between draws. The application
visits top rows in descending order, then visits bottom rows in ascending
order. A failed draw leaves the bank available for later attempts.
`ldl_panel_probes` connects this program to individual arithmetic probes.

[WordRelease.lean](../../../AdvancedEncryption/PE/ExpLUT/Practical/IR/WordRelease.lean)
connects the direct word operations through the final center division to
the parsed PEIR program. Rounding, residuals, gadget draws and the final
cutoff use the finite operators. The guarded interpreter rejects an
inadmissible trapdoor. On admitted setups its transcript agrees with the
original template on the same tape, including unauthorized calls.

[WordReliability.lean](../../../AdvancedEncryption/PE/ExpLUT/Practical/IR/WordReliability.lean)
charges admission failures in the full authorized failure budget. With
independent fair bits, five extension candidates and at least 23 attempts
per column, the bounds for one run are as follows.

| Profile | Upper bound | Independent prepublication trials for a bound of 2⁻¹²⁸ |
| --- | ---: | ---: |
| `small` | 1.202 × 10⁻¹¹ | 4 |
| `smallNoisy` | 1.26 × 10⁻¹¹ | 4 |
| `calendar` | 4.391 × 10⁻¹⁵ | 3 |

The restart law discards an entire aborted run before publication. It
never tests the plaintext to decide whether to retry. The direct proofs
do not establish the execution of the fused CUDA kernels, the presence
of the admission test in a particular binary or the fairness of the
deterministic regression store.
