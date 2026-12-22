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

* `ExpLUTIR.roundtrip` recovers every bundle from printed characters.
  `Expr.inferred`, `Graph.checked` and `no_redraw` cover reconstruction and
  typed draw-site checks. `Graph.congr` lifts per-operation equality, including
  aborts, to the whole graph.
* `IR.machine_eq`, `IR.suite` and `IR.fast_eq` identify the encoded finite
  protocol, including the classical, indexed, column-retry and fast calendar
  policies. `IR.law` relates the joint observations to the reference machines.
* `IR.fromText` maps supported text to the four generator inputs and four
  files. `IR.uniform` uses one clocked generator with a public layout packet.
  `VerifiedGate.Frontend.execution` and `distribution` link the text to the
  parsed [gate PTX](../verified_gate/gate.ptx) and to the tape-machine law.
  `Frontend.packed` also relates the fast calendar interpretation to the
  indexed packed model under its stated guard.
* [IRSchedule.lean](../lachesis_verify/ExpLUT/IRSchedule.lean) expands fused
  operations and the per-step evaluation loop. `ir_jobs` proves exact host
  and kernel order for any dense shape. `ir_history` transfers a successful
  instrumented run to the original heap history and arbitrary lane orders.
  It requires the dense shape condition and successful execution.

A schedule equality does not prove the arithmetic inside a fused kernel.
The optimized dense and streamed CUDA implementations need their own
instruction and memory proofs. Driver, hardware and external coin-source
assumptions also remain distinct from the graph semantics.
