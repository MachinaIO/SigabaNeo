# Circuits and cost

Every submitted algorithm must have a NAND circuit. Fixed interfaces use
[`Fixed.Circuit`](FIXED.md) directly. Registry problems, including Regev and
ExpLUT, also need named buffers and a protocol for interactions. Their
`Circuit.Implementation` describes the algorithm and its ports. Its components
supply the machine witnesses used by the existing reduction cost bounds.
The submission supplies physical circuits through `Submission.controllers`.
`Spec` checks both parts for every algorithm and index.

## Interactive NAND circuits

A controller takes the tuple encoding of the input followed by every reply so
far. Its output encodes the next event, one of the following.

- Finish with a word.
- Request a fresh uniform sample from a specified range.
- Send a word on a specified oracle channel.

The environment supplies the reply. The next evaluation sees the extended
history. For each public history length the controller is a deterministic
`Fixed.Circuit`. Its only logic gate is two-input NAND. The certificate
`Controller.Executes` checks the event and every continuation. In particular,
the same certificate cannot describe two different interactions
(`Executes.unique`). The theorem `Controller.joint` gives equality of the
joint output and final state distributions for any stateful handler.

The output port uses a two-bit tag. A word stores its bits in list order,
least significant first, and a high delimiter bit. An n-bit return value
therefore needs exactly n + 3 bits. A draw carries the range parameter.
A query places its channel number in a fixed field before the word.
`eventCode_injective` proves that the event is uniquely determined and
`output_width` gives both width bounds. The encoding is independent of the
registry's input framing.

The DSL only infers a zero-gate controller when Lean can prove that the
program returns the same word on every input without making any requests.
Other programs must provide both `controllers` and `realized`. See the
[constant example](../tests/Quiet.lean). The [first-bit example](../tests/FirstBit.lean)
proves a nonconstant submission directly from the wiring of a block. For
interactive algorithms, `Driver.ask` also requires a proof for every reply.

[Requests](../SigabaNeoStd/Circuit/Direct/Requests.lean) supplies direct
sample and query circuits. Adding a query channel and event tag to a
payload costs zero gates. For a single request the length of the framed
input is odd and the length with the reply is even. The circuit can
specialize on this public parity. To extract a reply of width w, the
second circuit scans candidate delimiters in reverse order. At each
candidate it selects a new word or retains the previous word. The first
delimiter wins, including for an empty reply. The exact cost for n input
bits is `4 * w * floor(n / 2)`. The theorems `query_return` and
`draw_return` cover all replies of their respective protocols.

## Direct NAND circuits

To count the gates of an open assembly at a concrete index, run

```sh
bin/sigaba circuit cost --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --kappa 128 --nand --json
```

The input to this command is the implementation bound to the submission.
It expands named subcircuits and maps leaves to direct blocks. Each block
uses only NAND, public constants and wiring. A bit permutation, fanout or
view uses zero gates. An addition with a carry output costs five gates in
the first column and nine in each subsequent column, hence 68 gates for
eight bits. The empty adder costs zero. Operand checks in modular arithmetic
are separate circuits and count toward the total.

`Direct.run` executes the blocks with a handler for random bits and external
calls. `Direct.assemble` wires a static algorithm into a single open net.
Its input word contains the arguments followed by fresh bits and oracle
replies in execution order. Its output starts with the result, followed by
individual validity bits and query payloads. `PortMap` gives their locations.
The caller must respect the validity bits and supply the matching replies.
The cost excludes the external handler, serialization of events and any
external aggregation of validity flags. It includes all installed gates,
even when an invalid input would stop a run early.

`Block.toNet_correct` and `Block.toCircuit_correct` prove preservation of every
output bit. The corresponding `_exact` theorems prove preservation of the
NAND count. `Assembly.exact` ties each successful assembly to the compact
counter. The report can also run alone, multiplying the count of an
index-independent loop body by the public iteration count. This avoids
allocating all gates or wires. Unsupported components and data-dependent
stopping times produce errors. The `evaluatedSizes` field records the
actual sizes used, including any fixed parameters.

### Verification boundary

ExpLUT, Schoolbook and Transform register controllers from the
[structural compiler](../SigabaNeoStd/Circuit/Direct/Compiler/Program.lean).
`Compiler.driver_correct` covers every input word and every prefix of
random replies. The compiler expands subcircuits and public loop bounds.
It routes the buffers and builds NAND blocks for calls, conditions, length
checks and output framing. A missing kernel leaves an unsolved
`HasKernel` goal. Unsupported node forms cannot obtain a
`SupportedProgram` proof. The compiler never enumerates input words.
`Compiler.driver_gates` equates the controller count to the generated
packet's exact NAND count for each transcript length. The
[two-sample regression](../tests/DirectPrograms.lean) checks the controller
before every one-bit reply and after the last reply, for both orientations
of the random-bit encoding. It also checks that the generated circuit for a
255-bit transcript has 74,938 NAND gates.

[ExpLUT's coverage theorem](../AdvancedCryptography/PE/ExpLUT/Direct/Program.lean)
checks all six subcircuits, the four public algorithms and the simulator
at every state width. Field parsing scans the input once to record the
selected field's endpoints, then shifts and masks its data. Table parsing
reconstructs the canonical transition and output tables, checks the length
and all padding, and routes the entries to the requested output width.
[Schoolbook and Transform](../SigabaNeoStd/Circuit/Examples/PolyMulDirect.lean)
use the same compiler with certified scalar arithmetic kernels.

All three Regev algorithms use direct NAND controllers in the submission.
[`keyDriver_correct`](../SigabaNeoStd/Lattices/PKE/Regev/DirectKey.lean),
[`encDriver_correct`](../SigabaNeoStd/Lattices/PKE/Regev/DirectEnc.lean) and
[`decDriver_correct`](../SigabaNeoStd/Lattices/PKE/Regev/DirectDec.lean)
prove the event and answer laws at every index, for arbitrary inputs and
oracle replies. The word decoder counts tag bits up to the first terminator,
masks the unused payload and barrel shifts the remainder. No transcript
values enter the generator. `Driver.gates` gives the exact installed gate
count for each transcript length. The
[copy example](../experiments/nanoclimb/EchoCopy.lean) also has a direct
certificate.

[Regev protocols](../SigabaNeoStd/Lattices/PKE/Regev/DirectProtocol.lean)
proves the complete request order and output formulas of KeyGen and Enc
on arbitrary input words. [Draws](../SigabaNeoStd/Circuit/Direct/Draws.lean)
accounts for every possible reply to each individual coin request.
[Frames](../SigabaNeoStd/Circuit/Direct/Frames.lean) counts the words in
a transcript of length n with one scan. With a positive counter width w,
the cost of this block is exactly `n * (12 + 9 * (w - 1))` NAND gates.
The selector uses `w = floor(log2 n) + 1` when n is positive.

[DirectPhases](../SigabaNeoStd/Lattices/PKE/Regev/DirectPhases.lean)
proves the dispatch and query payloads for both randomized algorithms.
The proofs use the enumeration in the probability library. The physical
circuit takes its orientation as a public Boolean. [Matrix](../SigabaNeoStd/Circuit/Direct/Matrix.lean)
proves the individual output bits of the row and column products and
the message mask for all dimensions and word widths.
[DirectNoise](../SigabaNeoStd/Lattices/PKE/Regev/DirectNoise.lean) certifies
the centered binomial sampler against the component definition, including
overflow of either population count. The input and output proofs for both
[terminal circuits](../SigabaNeoStd/Lattices/PKE/Regev/DirectDrivers.lean)
discharge the phase hypotheses. Run `lake env lean --run tests/DirectDrivers.lean`
for the longer gate-level comparisons, including both orientations.

The open circuit used by the separate counter has its own interface and
proof obligation. A proof of
`Direct.Implements` for each such program remains necessary to transfer the
interaction guarantee to the direct implementation. The JSON report marks
this with `backend = direct` and `equivalence = unchecked`. Component tests
and whole-program comparisons provide regression coverage only.

Without `--nand`, registry costs use `programSteps` for the machine model
in reduction proofs. The [fixed interface](FIXED.md) counts its submitted
NAND circuit directly. For the separate controller certificate,
`Controller.traceWork` counts one invocation before the first reply and
one after each reply. Its equality to the flattened gate list is
`traceWork_exact` in [Interaction](../SigabaNeoStd/Circuit/Interaction.lean).

## Modules

| module | content |
| --- | --- |
| [Controller](../SigabaNeo/Trusted/Circuit/Controller.lean) | controller interface, traces and the joint law |
| [Constant](../SigabaNeoDSL/Constant.lean) | zero-gate controller and constancy proof obligation |
| [Compiler](../SigabaNeoStd/Circuit/Direct/Compiler/Program.lean) | structural compilation to NAND controllers and correctness for every reply prefix |
| [ExpLUT](../AdvancedCryptography/PE/ExpLUT/Direct/Program.lean) | direct kernels for every call in all six subcircuits and all five algorithms |
| [Direct blocks](../SigabaNeoStd/Circuit/Direct/Basic.lean) | primitive operations, evaluation and gate schedules |
| [Arithmetic](../SigabaNeoStd/Circuit/Direct/Arithmetic.lean) | arbitrary widths, extended subtraction, multiplication and restoring remainder |
| [Products](../SigabaNeoStd/Circuit/Direct/Products.lean) | dot product and decryption data path |
| [Regev decryption](../SigabaNeoStd/Lattices/PKE/Regev/DirectDec.lean) | closed certificate for every input word |
| [Lowering](../SigabaNeoStd/Circuit/Direct/Lower.lean) | bit and gate preservation for typed nets and circuits |
| [Block library](../SigabaNeoStd/Circuit/Direct/Library.lean) | arithmetic, ring operations, logic, framing and parsing |
| [Terminal ports](../SigabaNeoStd/Circuit/Direct/Terminal.lean) | wire a fixed-width output into an event with no extra gates |
| [Copy](../SigabaNeoStd/Circuit/Direct/Copy.lean) | certify the direct implementation of repeated copies at any width |
| [Direct controllers](../SigabaNeoStd/Circuit/Direct/Controller.lean) | physical controller, exact work and next-event proofs |
| [Component proofs](../SigabaNeoStd/Circuit/Direct/Correct.lean) | correctness of constants, bit logic and increment, including the port encoding |
| [Program](../SigabaNeoStd/Circuit/Direct/Program.lean) | wiring, calls, effects and the interaction equality to prove |
| [Assembly](../SigabaNeoStd/Circuit/Direct/Assemble.lean) | whole-algorithm net and external port locations |
| [Count](../SigabaNeoStd/Circuit/Direct/Count.lean) | compact static NAND counts |
| [`Trusted/Circuit/Size`](../SigabaNeo/Trusted/Circuit/Size.lean) | size expressions, `Rate = (d, e)` for `Θ(κ^d log^e κ)`, `Size.order` and its soundness proof `Size.order_sound` |
| [`Trusted/Circuit/Component`](../SigabaNeo/Trusted/Circuit/Component.lean) | `Component`, `ComponentMachine`, `ComponentMachine.Implements`, `Impl` |
| [`Trusted/Circuit/Circuit`](../SigabaNeo/Trusted/Circuit/Circuit.lean) | nodes, subcircuit expansion, the meaning over a `Handler` and the computable `Implementation.runWith` |
| [`Trusted/Circuit/Cost`](../SigabaNeo/Trusted/Circuit/Cost.lean) | glue, `W`, `L`, `S`, `Implementation.report`, and `pack` for single-number harnesses |
| [`Trusted/Circuit/Check`](../SigabaNeo/Trusted/Circuit/Check.lean) | the generic rules, `Implementation.Valid`, decided by `decide` |
| [`Trusted/Circuit/Print`](../SigabaNeo/Trusted/Circuit/Print.lean) | one printed form of circuits, rendered as LaTeX and MathML |
| [`Trusted/Program`](../SigabaNeo/Trusted/Program.lean) | `Program ops`: one algorithm of a circuit at one `κ`; its law, `cost`, `costWith`, `Deterministic` |
| [`Trusted/Submission`](../SigabaNeo/Trusted/Submission.lean) | `Submission {uses, circuit, deps, paper, controllers}` and the statement `Spec` |
| [`DSL/Syntax/Circuit`](../SigabaNeoDSL/Syntax/Circuit.lean) | the readable `circuit` term (not trusted) |
| [Std/Circuit/Ops](../SigabaNeoStd/Circuit/Ops.lean) | Sampling, bit strings, logic and port operations shared by Regev and ExpLUT |
| [Std/Circuit/Ports](../SigabaNeoStd/Circuit/Ports.lean) | Certified operations and proofs for reading and writing circuit regions |
| [Std/Circuit/OracleXf](../SigabaNeoStd/Circuit/OracleXf/Basic.lean) | Replace oracle nodes in a circuit and reason about expansion, simulation and cost |
| [`Std/Circuit/WordComponent`](../SigabaNeoStd/Circuit/WordComponent.lean) | word Components: `AddMod`, `SubMod`, `MulMod`, `MulAddMod`, two butterflies |
| [`Std/Circuit/WordImpl`](../SigabaNeoStd/Circuit/WordImpl.lean) | the `columns` machine implementations of the word Components and their proofs |
| [`Std/Circuit/Examples/PolyMul`](../SigabaNeoStd/Circuit/Examples/PolyMul.lean) | the BGV polynomial product, schoolbook and NTT |
| [`Std/Circuit/Report`](../SigabaNeoStd/Circuit/Report.lean) | `#circuit_report` produces structured JSON and Component hashes |
| [`Std/Circuit/ExactWork`](../SigabaNeoStd/Circuit/ExactWork.lean) | exact work functions, evaluation and equality to the program model |
| [`Std/Circuit/ExactReport`](../SigabaNeoStd/Circuit/ExactReport.lean) | `#circuit_cost` and `#submission_cost` extract functions and optional integer evaluations |
| [`Trusted/Paper`](../SigabaNeo/Trusted/Paper.lean) | typed terms, parameter equations, run laws and the shared mathematical notation |
| [`SigabaNeoLatex`](../SigabaNeoLatex.lean) | formula rendering, paragraph layout and the binding appendix |
| [`python/sigaba_circuit.py`](../python/sigaba_circuit.py) | `sigaba circuit cost`, `report`, `check-tex`, `diff` and `score`, including the single document compositor |

## Components

A Component is the unit of computation a circuit calls. **A submission defines Components freely; they need no
approval.** Neither the problem nor the submission lists the Components it uses: a `call` node carries
the implementation it chooses, and with it the Component, and `Implementation.ops` collects them from
the circuit. A Component is a plain Lean value:

```lean
structure Component where
  name : String
  params : List String                 -- size parameters, never κ
  inputs : List Port                   -- each: a name, a count and a bit width, in the parameters
  outputs : List Port
  rand : Size := 0                     -- the number of uniform random bits
  require : List ℕ → List (List ℕ) → Bool := fun _ _ => true
  meaning : List ℕ → List (List ℕ) → List Bool → List (List ℕ)
```

**The meaning is Lean code.** `require` and `meaning` are arbitrary Lean functions. The meaning
maps the parameters, the inputs (port by port, each a list of elements) and `rand` uniform random
bits to the outputs; the law of the Component is the image of the uniform bits (`Component.law`). An
implementation must be correct on the inputs of the right shape that satisfy `require`
(`Component.Admissible`). Ordinary Lean definitions serve as helpers:

```lean
def MulMod : Component := residueComponent "MulMod" ["a", "b", "q"] ["r"] fun
  | [a, b, q] => [a * b % q]
  | _ => [0]
```

### Implementations

**An implementation** (`Impl component`) is one real machine for all parameters together with its
proofs, in one structure: there is no implementation without its proofs.

```lean
structure Impl (component : Component) where
  label : String                       -- tells the implementations of one Component apart
  cost : Size                          -- the order of the number of steps, in the parameters
  steps : List ℕ → ℕ                   -- the exact number of steps
  size : ℕ                             -- a bound on the description length of the machine
  machine : ∃ A : ComponentMachine, A.Implements component steps ∧ component.requiredTapes ≤ A.tapes ∧ A.descLen ≤ size
  shaped : component.OutputsShaped
  tight : ∃ C, 0 < C ∧ ∀ ps, …  steps ps ≤ C (cost + 1) ∧ cost ≤ C steps ps
```

An `ComponentMachine` is a cslib-frontier multi-tape machine with fair coins, no oracle channel and no
clock (`MultiTapePTM`). `A.Implements component steps` says that on every admissible input `A` halts
after exactly `steps ps` steps on every coin sequence and not before (`halts`), and that the law
of its output tapes is the law of the meaning (`correct`). `A.descLen` is the length of the
canonical encoding of its transition table. `tight` makes `cost` a tight `Θ` bound on `steps`.
The same witness needs a tape per parameter plus enough tapes for the larger of the input and
output port lists. For each admissible input and every coin string of the prescribed length,
`shaped` proves the output port count, each element count and every element's width before
encoding. This rules out truncation even if the circuit writes into a wider buffer.

The machine is the explicit witness of `machine`. It sits in a proposition because machines
compiled by cslib-frontier are not computable, and circuits and reports must evaluate. Inputs start
one word per tape (the parameters in binary, then one word per input port, elements in fixed
width, big-endian). The parameter tapes are inputs only: their final contents are free, so a
machine need not read or erase a parameter it does not use. Outputs end one word per tape on the
tapes after the parameter tapes, every other tape after them blank (`ComponentMachine.outView`).

For a deterministic tape program, choose the lemma in
[`ComponentMachine/Prog.lean`](../SigabaNeoStd/Machines/ComponentMachine/Prog.lean) that matches its final layout.
`implements_prog` moves results from the first tapes into their output positions and charges
the relay's steps. If the program already produces `Component.outputStore`, `implements_prog_direct`
uses its exact running time directly. Both proofs require the same input independence of time.

Rules:

- The number of steps depends only on the size parameters, never on input values. Upper and lower
  bounds are then one expression, and running time does not depend on secrets.
- Randomness is a fixed number of uniform bits. Processing with a random number of rounds
  (rejection sampling) is not a Component: write an `until` node with a maximum number of rounds.
- A Component machine has no oracle channel, so only `oracle` nodes call oracles.
- Component granularity is steered by the metrics: a large Component worsens `S` and `L`, so independent work
  should appear as parallel loops in the circuit.
- Word length is a parameter: `w = Θ(log κ)` words for lattices, `w = 1` for bit-level code.

### Several implementations of one Component

A Component may have any number of implementations, each a separate `Impl component` value with its own
machine, cost and proofs, told apart by its label. AIs add and improve implementations per Component; a
call in the circuit names the one it uses, so one circuit can choose a latency-oriented
implementation in one place and a work-oriented one in another. The Component table shows the Component once
with all its implementations, and calls of a Component with several implementations show the label
(`MulMod^{columns}_w(a, b, q)`). Implementations do not change the Component's hash, so adding,
removing or re-costing one is an "implementation only" change in the diff. `Check` rejects two
different implementations of one Component name with one label, and two Components of one name with different
ports. The report rejects two Components of one name with different meanings. Report generation fails
if an operation lacks a meaning hash, a Component definition or an implementation definition.

## Circuit language version

A problem declares the version of the circuit language (the nodes, the glue and the cost rules) in
which its implementations are written; a circuit records it as `vocabulary`. Version 1, the default,
is the language described here.

```lean
sigaba primitive Toy where
  types
    K
  given (unary κ)
  vocabulary 1
  algorithms
    Gen () → (k : K) randomized
```

## Circuits

An `Implementation` has named sizes, buffers, subcircuits and algorithms. It may also carry
assumption labels. A submission report reads proof premises from the submission declaration.

| node | meaning |
| --- | --- |
| `call op sizes ins outs` | call one implementation of a Component once; `op` carries the Component and the chosen `Impl` |
| `seq` | in order |
| `parallel i n` | independently for `i < n`; each iteration writes only places other iterations never access |
| `loop i n` | sequentially for `i < n` |
| `until i m stop` | at most `m` rounds, stopping after the first round whose `stop` element is nonzero; failing to stop is an error probability in the correctness proof |
| `copy`, `select`, `gather` | data movement, conditional choice, data-dependent read |
| `oracle` | an oracle of the problem |
| `invoke` | a named subcircuit, expanded before the meaning and the costs |

There is no reduction node: a parallel sum is a `loop` of `parallel` rounds, and an NTT is
`log N` rounds of `N/2` parallel butterflies.

**Sizes** (loop counts, Component sizes, buffer lengths, widths) use constants, `+`, `*`, `⌈log₂ ·⌉` and
`2^·` over `κ`, named sizes (functions of `κ`) and loop variables. **Indices** are
`base + Σ coef · var` with size expressions as coefficients, so `j + 2^s k` is an index.

**Meaning.** A circuit runs in any monad that can fail, given a `Handler`: where coins come from and
how oracles answer. Every call of a randomized Component takes the next `rand` coins, every buffer that is
not an input starts at zero, and a violated precondition fails. `Implementation.runWith` is the
computable run on a list of coins, used for test vectors; `Program.runOracle` is the run against
fair coins and oracle channels.

### Syntax

```lean
def schoolbook : Implementation := circuit "PolyMul (schoolbook)"
  sizes
    L := ⌈log₂ κ⌉
    N := 2 ^ (L + 1)
    w := 2 * L + 8
  buffers
    a b c : N × w            -- N elements of w bits
    q : w
    acc : 2 * N × w
  algorithm Mul (a b q) → (c)
    loop i < N
      parallel j < N
        acc[i + j] ← MulAddMod.columns⟨w⟩(acc[i + j], a[i], b[j], q)
    parallel k < N
      c[k] ← SubMod.columns⟨w⟩(acc[k], acc[N + k], q)
```

| node | syntax |
| --- | --- |
| call | `outs ← X⟨sizes⟩(ins)`, where `X` is a Lean constant of type `Impl component` |
| `loop`, `parallel` | `loop i < n` or `parallel i < n`, then an indented block |
| `until` | `until i < m stop x[e]`, then an indented block |
| copy | `x[e] ← y[f]`, or `x[e +: n] ← y[f +: n]` for `n` elements |
| select, gather | `x ← if c then y else z`, `x ← gather buf at y` |
| oracle | `outs ← oracle O(ins)`, ports with `+: n` |
| subcircuit | declared by `subcircuit S (X T) …`, invoked by `S(A, T)` |

The elaborator splits each index into a base and coefficients of the loop variables in scope:
`tw[p * (L + 1) + s]` becomes base `0` and coefficients `L + 1` for `p` and `1` for `s`. Indices
that are not affine are kept whole, and charged the whole buffer per round. The syntax is a
front end (`SigabaNeoDSL`): `circuit` is an ordinary Lean term that produces the same
`Implementation` data, and nothing in it is trusted.

## Programs and their cost

`Program ops` (`SigabaNeo.Trusted.Program`) is one algorithm of a circuit at one index `κ`, with
`ops` oracle channels; an `oracle` node named `"i"` queries channel `i`. Algorithms of primitives
(`Impl.program`), attackers in assumptions and reductions are all programs. A family of programs,
one per `κ`, is non-uniform: an attacker may use a different circuit at every index. A program
exchanges words through word ports (a buffer region, optionally followed by a length element).

**The cost of a program is defined from its circuit.** There is no compiled machine and no compiler
theorem:

```
Program.cost P = 1 + descLen P.circuit + inputBits + exactWork
Program.costWith P c = Program.cost P + Program.queryCost P c
```

- `descLen` is the description length of the circuit: its sizes, buffers, subcircuits and algorithms,
  and for every call the bound `Impl.size` on the description length of the chosen machine.
  Counting descriptions excludes attackers with a hard-wired table that exist non-constructively at
  fixed parameters.
- `inputBits` charges the bits written to all input regions by `wordIn`, including padding
  and length words.
- `exactWork` evaluates the algorithm at `κ`: every call costs `Impl.steps` at the evaluated sizes
  (proved exact) plus its glue, every other node its glue, every loop is summed over its full
  count, and `until` over its maximum number of rounds. Every executed node that is not a loop or
  a sequence costs at least one step. The glue reads every size expression unresolved, in the
  environment of the node, exactly as the run evaluates it (`Program.raw`), so cost and run agree
  even when a loop variable has the name of a named size. `Program.shapes` does the same.
- `queryCost c` charges every oracle node the largest charge `c` of a query of at most its number
  of input bits, every loop at its full count.

`Program.Deterministic` says the algorithm calls no randomized Component; it is decidable.

## Exact work functions

Run `sigaba circuit cost` on a circuit or a closed submission. Without an index it
prints the named sizes and each algorithm's work and program cost as functions
of κ. The expressions retain constants, lower-order terms and calls to the
chosen implementation's `steps` function. The command builds the selected
modules in the local Lake project. Use `sigaba verify` for a proof verdict.

```sh
./bin/sigaba circuit cost --module SigabaNeoStd.Circuit.Examples.PolyMul \
  --implementation SigabaNeo.Circuit.Examples.PolyMul.schoolbook
./bin/sigaba circuit cost --module SigabaNeoStd.Tests.Submission.Schoolbook \
  --submission SigabaNeo.Tests.Submission.Schoolbook --kappa 4 --json
```

The second command gives 425,496 work steps at κ = 4. Program cost adds
204 input bits, the description length and one initial step. External oracle
charges belong to `Program.queryCost`. These counts use the full-round
model, including the upper bound of each `until`. They do not measure elapsed
time or predict the stopping round of a particular execution.

`ExactWork.work_eq` proves equality to `Program.exactWork` for every circuit,
algorithm and κ. A round independent of its index becomes a multiplication.
Otherwise evaluation sums over the actual indices from zero to the count
minus one. `ExactWork.inputSize_eq` and `ExactWork.program_cost` relate
input preparation and the full program cost to the same model.

Some `steps` definitions simulate a tape. Use `--kappa N --defer-steps` to
compute all sizes, circuit overhead and Component call multiplicities without running
those functions. At κ = 4 the same example gives the exact expression

```text
Mul.work(4) = 10136
  + 64 * SigabaNeo.Circuit.Word.MulAddMod.columns.steps([12])
  + 8 * SigabaNeo.Circuit.Word.SubMod.columns.steps([12])
```

`ExactWork.deferSteps_eq` proves that evaluating the deferred terms gives
the original work. The report groups identical calls by Component, implementation
and arguments. The JSON schema `sigaba-exact-cost/1` uses `workExpr` and
`inputBitsExpr` for functions, `work`, `inputBits` and `programCost` for
numeric evaluations, and `deferred.glue` and `deferred.calls` for unevaluated
terms. Read counts as arbitrary-precision integers.

The [NanoClimb adapter](../experiments/nanoclimb/README.md) ranks complete
integer work evaluations at the chosen κ in the caller's `--order`. Its
optional `uniqueComponent` field sums the maximum single-call step count for each
Component definition hash across all expanded algorithms, including any simulator.
The numeric report lists these contributions in `uniqueComponents`. A body executed
zero times contributes nothing. This objective is separate from the circuit's
asymptotic Component sum below.

## Asymptotic metrics

The three metrics of a submission are size expressions in `κ` computed from the circuit
(`Implementation.report`); their orders `Θ(κ^d (log κ)^e)` are computed by `Size.order`, which is
proved sound. Keeping the `log` exponent separates `N²` from `N log N`. The metrics use the `cost`
of each implementation; `Program.cost` uses the exact `steps`, which `tight` bounds by the same
order.

An isolated `log log κ` has no order of this form. If a direct classification fails,
`Size.order` computes lower and upper expressions. For example, the cost
`κ + ⌈log₂ (⌈log₂ κ⌉)⌉` lies between `κ` and `κ + ⌈log₂ κ⌉`. Both bounds have order
`(1, 0)`, which certifies that order for the whole cost. If the bounds disagree the metric
remains uncertified. This rule changes no steps or numeric cost expressions.

| node | work `W` | latency `L` |
| --- | --- | --- |
| `call` | implementation cost + glue | implementation cost + glue |
| `seq` | sum | sum |
| `parallel i n` | `n` · (body + round glue) | body + round glue |
| `loop i n`, `until i n` | `n` · (body + round glue) | `n` · (body + round glue) |
| `copy`, `select`, `gather`, `oracle` | glue | glue |

`S`, the Component sum, adds the cost of the chosen implementation at every call site **at the sizes
actually passed**, so a Component that looks cheap but receives a huge input is charged for it. A body
depending on its loop variable is charged at its worst round.

**Glue** is the work outside the Components. It is charged in `W`, `L` and `Program.cost` alike, so that
work cannot move into it for free. It models a machine with one tape per buffer.

| glue | cost |
| --- | --- |
| Component call | bits of its ports |
| `copy`, `select` | bits moved |
| `gather` | the whole buffer |
| `oracle` | bits of the query and the answer |
| a loop round | `1` for the counter (amortized binary counter), plus the head moves of each reference in the body: `2 · coef · width`, or the whole buffer if the loop variable is not linear in the index |

The description length of Component machines is not part of `W`, `L` or `S`: one machine reads its sizes
from its input, so its table is a constant. It is part of `Program.cost`.

**Priority is the user's choice.** The existing standings (`SigabaNeo.Standings`,
`Submission.score`) and `sigaba circuit score` compare asymptotic orders
lexicographically. They sort algorithms by name so changes in declaration
order leave scores unchanged. `pack` uses two digits per exponent, capped at
`99`. An uncertified order packs as `9999`. The default priorities are work,
latency and Component sum.

### Example: schoolbook versus NTT

[`PolyMul`](../SigabaNeoStd/Circuit/Examples/PolyMul.lean) writes the product in
`Z_q[X]/(X^N + 1)` twice with `N = 2^{⌈log₂ κ⌉+1}` and `w = 2⌈log₂ κ⌉ + 8`. Both are proved valid
and their orders proved by `decide`; [`tests/Circuit.lean`](../tests/Circuit.lean) checks that both
compute the negacyclic product at `N = 8, 16, 32`.

| | `W` | `L` | `S` |
| --- | --- | --- | --- |
| schoolbook | `Θ(κ² log² κ)` | `Θ(κ log² κ)` | `Θ(log² κ)` |
| NTT | `Θ(κ log³ κ)` | `Θ(log³ κ)` | `Θ(log² κ)` |

## Generic rules

There are no per-problem prohibition lists. `Implementation.errors` lists the violations, and
`Implementation.Valid` (no errors) is decidable:

- names are unique and resolve; arities match; a subcircuit only invokes earlier ones;
- sizes mention only `κ`, earlier named sizes and variables in scope; Component sizes and implementation
  costs only their parameters, never `κ`;
- one Component name and label name one implementation, and one Component name has one shape of ports;
- no iteration of a `parallel` node reads or writes a location written by another iteration.
  The check uses polynomial bounds on index ranges and repeats after substituting subcircuit
  arguments. In-place updates within one iteration are allowed. A gather can read its entire
  source buffer, so that buffer must be read-only across parallel iterations.

Value-independent step counts and correctness are part of `Impl`; the absence of oracle channels
in Component machines holds by construction.

## Submissions

A submission (`SigabaNeo.Trusted.Submission`) gives the oracles it uses, one circuit with an
algorithm named after each algorithm of the primitive, and the premises of each requirement. At
index `κ`, algorithm `a` is the program `⟨circuit, a, κ⟩`. Its statement is

```lean
Spec P R u := (u.circuit.Valid ∧ u.Matches) ∧ ∃ h : u.Deterministic, ∀ i, premises → ∀ I, oracle properties →
  P.prop i u.oracle (u.impl h) I
```

The DSL checks `u.Matches` automatically. The circuit must use the problem's vocabulary version
and contain every required algorithm by name. It may include additional algorithms such as a simulator.
In the DSL, `implementation := G` gives the circuit, and the proof block may give `circuit :=` and
`deterministic :=` (both `by decide` by default). The costs are not part of the statement and are
never declared: they are the metrics of the circuit, compared outside Lean (docs/DSL.md, §9).

## Reports, pages and diffs

```sh
sigaba circuit report --module SigabaNeoStd.Circuit.Examples.PolyMul \
  --implementation SigabaNeo.Circuit.Examples.PolyMul.ntt --out out/ntt \
  [--previous out/schoolbook/report.json] [--pdf]
sigaba circuit report --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --out out/regev \
  [--verdict verify.json] [--pdf]
sigaba circuit check-tex --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev out/regev/document.tex [--verdict verify.json]
sigaba circuit diff out/schoolbook/report.json out/ntt/report.json
sigaba circuit score out/ntt/report.json --order work,latency
```

`report` runs `#circuit_report I` or `#submission_report U` in the caller's Lake project without the isolation of
`sigaba verify`. It gives no proof verdict. It writes `report.json`, `document.tex`,
`index.html` and `component-diff.json`, and exits with `1` for circuit or Component hash errors.

Use `--submission` with the closed DSL theorem and its declaring module. The command reads
the named circuit, problem, selected oracles and each requirement's premises from the Lean
declarations. Inline circuit expressions need a named definition. A circuit wrapped in a
`noncomputable` definition can be reported if unfolding and projecting its data produces
an executable expression. Lean checks definitional equality with the original circuit.

An optional `paper :=` field adds a [construction](PAPER.md) before the exact circuit trace.
The schema `sigaba-circuit-report/3` carries the paper mode and ordered equations. The CLI
composes the complete TeX source once from these rows. `check-tex` regenerates that
source and checks the supplied bytes, including the preamble and appendix.
It never typesets the supplied file. Both commands run Lean in the selected local project.

`--verdict` displays an existing verification result. In submission mode the theorem and
module must match. For a successful result the problem, its module and the ordered paper
formulas and domains must also match. The displayed
source digest identifies the checked version. Report generation does not authenticate the file
or establish that the current source tree still has that digest.

The CI artifact `circuit-review` contains the Regev and ExpLUT pages, PDFs, LaTeX sources,
JSON reports and Component diffs. CI runs `check-tex` on both documents. Pull requests compare
against the report cached by the main-branch build for the exact base commit. If that report is unavailable, the job
summary says so and lists all Components as new.

`--pdf` also writes `document.pdf` using XeLaTeX or, if unavailable, LuaLaTeX with shell
escape disabled. Use a TeX installation with `fontspec`, `fvextra`, `algorithm`,
`algpseudocode`, `mathtools`, `longtable`, `booktabs`, `hyperref` and `needspace`.
JuliaMono is preferred for Lean symbols, with DejaVu Sans Mono as a fallback. The `latex` field of `report.json` contains
the same UTF-8 source as `document.tex`. See `document.log` for typesetting diagnostics.

- **LaTeX document**: the mathematical construction when present, its bindings, sizes,
  the algorithms and subcircuits as pseudocode, the Lean source of every
  Component and of the submission's definitions it uses, a table of the implementations called (cost and
  order at use) and a table of the orders of `W`, `L`, `S` per algorithm.
- **Web page**: an overview, the algorithms as pseudocode (parallel loops highlighted, Component names
  linked), the costs with a `κ` field that evaluates the circuit cost expressions for the
  current and previous versions, the assumptions, the
  Component table (ports, randomness, implementations with their costs, uses, Lean source), the
  definitions, the scope of the guarantees, and a comparison with `--previous`. The static page
  uses Lean's MathML. Long cost formulas are displayed as numbered equations derived from the
  same Lean size expression, with each distinct subtree listed once. The full expressions remain
  in `report.json`. Only the `κ` calculator needs JavaScript. It evaluates those subtrees in order
  with exact integers and shows a dash for invalid inputs or an exponent above 4096.
- **Component table**: the `components` of `report.json`, one entry per Component with its hash and implementations.
- **Score**: `score` packs the orders of the chosen metrics, in the given priority, with `pack`.

**Component meanings are shown as Lean code.** The report takes the source of each Component's declaration and
of every definition of the submission it uses from the Lean environment; definitions of Lean, its
libraries and the trusted base are shown by name.

A Component is identified by the **hash of its Lean value without its name**: parameters, ports,
randomness, precondition and meaning (FNV-1a, 64 bits, of a canonical form). In the hash, a
constant of Lean, its libraries or the trusted base stands for itself; every other constant is
replaced by the hash of its own value, and binder names are ignored. Renaming a Component or a helper
changes no hash; changing a helper changes the hash of every Component that uses it. Implementations are
left out. The diff classifies Components:

| status | meaning | to read |
| --- | --- | --- |
| new | a meaning not in the previous version | the Lean source |
| meaning changed | same name, different meaning | old and new source side by side |
| implementation only | same meaning, changed implementation declaration, label or cost | no |
| renamed | same meaning, new name | no |
| removed | no longer used | no |
| duplicate | several names with one meaning | a warning to merge |

The `toReview` count covers new and changed Component meanings. The `sourceChanges` entries in
`component-diff.json` and the page comparison also show line changes in sizes, algorithms, subcircuits,
parameter schedules, paper equations, their bindings and Lean helper definitions. These textual diffs include edits to comments. A helper change
can explain a changed Component hash even when that Component's own source is identical.

Two Components that compute the same thing in different
code get different hashes; a proof of equivalence lets the new one replace the old.

## What is guaranteed

| claim | status | basis |
| --- | --- | --- |
| correctness and security | proved, under assumptions | Lean theorems on the run of the circuit |
| each Component implementation computes its meaning in exactly `steps = Θ(cost)` steps | proved per implementation | `Impl` |
| the cost of a program | by definition | `Program.cost` includes input preparation, exact steps, glue and description lengths |
| orders of `W`, `L`, `S` | proved | `Size.order_sound` |
| latency | structural | from the circuit; parallelism inside Components is not counted |
| circuit trace and cost expressions | by construction | circuit rows and size expressions shared by both renderers |
| parameter equalities and fixed size conditions | proved for a book of equations | `Parameters.certified` |
| stable layout and joint output laws on the declared input domains | proved for each mathematical page | `Page.certified` |
| LaTeX and MathML notation, value bindings, sampling labels, encodings and typesetting | human review | mathematical definitions and the renderer |
| new or changed Component meanings are what is wanted | human review | their Lean source in the report |
| the problem asks for the right thing | human approval | problem review |
| binaries and real running time | out of scope | nothing is compiled or run outside Lean |
| security at concrete parameters | none | proofs are asymptotic |

## Status

The circuit language includes `parallel`, `loop` and `until`, checks for valid circuits, and
reports of work, latency and Component sum. The [polynomial product](../SigabaNeoStd/Circuit/Examples/PolyMul.lean)
compares schoolbook and NTT circuits. Two submissions also use circuits for their security reductions.

- [Regev](../SigabaNeoStd/Lattices/PKE/Regev.lean) implements `KeyGen`, `Enc` and
  `Dec` in [one circuit](../SigabaNeoStd/Lattices/PKE/Regev/Circuit.lean). Its [IND-CPA reduction](../SigabaNeoStd/Lattices/PKE/Regev/Reduction.lean)
  simulates the challenger and the shared random oracle using a decision LWE instance.
- [ExpLUT](../AdvancedCryptography/PE/ExpLUT.lean) implements `setup`, `enc`, `keyGen`,
  `dec` and the simulator `Sim` in [one circuit](../AdvancedCryptography/PE/ExpLUT/Circuit.lean).
  Its [weak attribute-hiding reduction](../AdvancedCryptography/PE/ExpLUT/Efficient.lean)
  simulates the experiment, including key queries, using a circular Ring-LWE instance.

For sufficiently large `κ`, both reductions give a circuit for each adversary of cost at
most `2^κ`. Its cost is at most `2^(28 * κ)` times the adversary's cost. See the bounds for
[Regev](../SigabaNeoStd/Lattices/PKE/Regev/Spec.lean) and [ExpLUT](../AdvancedCryptography/PE/ExpLUT/Hiding.lean).
The [verification commands](../README.md#check-the-circuit-submissions) use the declaring modules.

Open design questions include the exact grammars of sizes and indices, approval of
notations and finer glue costs for `gather`.
