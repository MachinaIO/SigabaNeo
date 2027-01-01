# Circuits and cost

A submission is scored by the **two-input NAND gates in its submitted circuits**.
Ranking uses certified cost functions for all sufficiently large indices.
Choose a common problem and an explicit algorithm order. The first differing
position decides when its comparison is conclusive. Smaller is better.

```sh
bin/sigaba circuit cost --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --json > regev-cost.json
bin/sigaba circuit score regev-cost.json --order Enc,Dec,KeyGen --json
```

The score counts every installed NAND, including expanded subcircuits.
A wiring-only algorithm scores zero. Only requested algorithms contribute
to a score. Unknown or repeated names are rejected. The `score` command
selects the ordered vector in `values`. It reads a report and does no proof
checking. Generate reports locally from the submissions being compared.

## Certified comparison of cost functions

Every `sigaba submission U` has two `costs` blocks. The first gives a
`SigabaNeo.Size` formula for each algorithm. Inside this block `κ` means
`Size.kappa`. Shared terms can be defined once at the start of the block
with `let`, as in the [Regev submission](../SigabaNeoStd/Lattices/PKE/Regev.lean).
The second block, inside `proof`, gives the corresponding proofs.
The DSL matches them by name and checks that the formulas cover every
algorithm in the implementation exactly once, including helpers.
It generates [`U.costs : U.data.HasNandCosts rows params`](../SigabaNeoDSL/Vocab/NandCosts.lean).
The default parameter environment is empty.

```lean
sigaba submission EchoCopy : Fixed where
  implementation := echoCopy
  circuits := Compiler.standard
  costs
    Echo := (κ + 1) * 32
  Simple assumes nothing
  Other assumes nothing
  proof
    costs
      Echo := .of_forall fun _ ↦ rfl
    realized := Compiler.standard_correct echoCopy (by
      simp [Compiler.SupportedProgram, Compiler.Subprograms, echoCopy, echoBody, Compiler.Supported])
      (by decide)
    Simple := fun _ _ _ _ _ ↦ trivial
    Other := fun _ _ _ _ _ ↦ trivial
```

The [full example](../experiments/nanoclimb/EchoCopy.lean) installs a
32-gate selector κ + 1 times. The proof `.of_forall fun _ ↦ rfl` establishes
the exact NAND count at every index. A proof valid from a threshold `K` can use
`filter_upwards [Filter.eventually_ge_atTop K] with k hk`. A bound or
a big-O estimate alone cannot establish this equality. The theorem depends
only on the submission, so concurrent searches can reuse it as the best
candidate changes. See the [Regev derivation](../SigabaNeoStd/Lattices/PKE/Regev/NandCosts.lean)
for three algorithms. Fixed signatures use the separate [fixed submission
API](../SigabaNeoStd/Circuit/Examples/FixedSubmission.lean), where the author
writes the theorem explicitly. Import `SigabaNeoStd.Circuit.Asymptotic` for
comparisons and standings.

Let `L = Size.logK = ⌈log₂(κ + 2)⌉`. The comparator handles finite sums of
terms of the following form with nonnegative integer coefficients and
degrees, and positive integers `pᵢ` and `qᵢ`.

```text
C · 2^(Σᵢ aᵢ · ⌊κ^(pᵢ/qᵢ)⌋ + b · L²) · κ^d · L^e
```

Build the formula using constants, `Size.kappa`, `Size.logK`, addition,
multiplication, natural powers and `Size.pow2`. Inside a power of two,
use `Size.nthRoot q (Size.kappa ^ p)` for the floor. For example,
`Size.pow2 (Size.nthRoot 3 (Size.kappa ^ 2))` expresses
2 raised to the integer cube root of κ². The exponent also accepts sums,
integer multiples, constants and the square of `Size.logK`.
Use these canonical pieces even when the circuit computes a quantity in
another way. Unsupported syntax gives no score. For example,
`Size.pow2 Size.logK` can cross a linear polynomial infinitely often. Arbitrary subexponential functions such as 2^(κ / log κ) are
outside this fragment.

[Normalization](../SigabaNeoStd/Circuit/Asymptotic/Normal.lean) reduces
fractions exactly, distributes products, combines equal terms and removes
zero coefficients. Compare the powers in the exponent in decreasing order
of `pᵢ/qᵢ`, using zero for absent powers. Then compare `b`, `d`, `e` and
finally `C`. If a term ties, continue to the next largest term. For example,
`2^⌊√κ⌋ + 3κ` beats `2^⌊√κ⌋ + 4κ`. Changing only the cost at κ = 128
or on any finite interval gives a tie. A strict win can still be more
expensive at a particular index.

For these closed expressions, [the comparison proof](../SigabaNeoStd/Circuit/Asymptotic/Order.lean) gives
two guarantees. A smaller key means fewer gates at every sufficiently large
index and an unbounded advantage in cumulative gate counts starting from
any fixed index. Equal keys are equivalent to equal counts at all but
finitely many indices. There is no truncation parameter, reference
implementation or infinite series to evaluate. In Lean, use
`Size.compareAsymptotic`, `Size.compareAsymptotic_sound` and
`Size.asymptoticKey_eq_iff`. The theorem `Circuit.HasNandCosts.compare`
transfers a comparison to the physical costs.

The same expression can supply a coarser logarithmic bound via
[`Size.toBound?`](../SigabaNeoStd/Circuit/Asymptotic/Bound.lean). For
example, `κ²` and `3κ²` both project to `growth(κ ^ 2)`. A comparison by
`Size.compareGrowth` ties them, while the exact NAND comparison favors
`κ²`. `Circuit.HasNandCosts.costLe` proves the upper bound on actual work
from the same row. See [resource expressions](ASYMPTOTIC.md#one-resource-expression)
for the supported projections and both comparison functions.

### Rounded public dimensions

A circuit can use dimensions that the closed expressions above cannot represent
exactly. For example, `2^⌈log₂(κ + 1)⌉` has linear order but rounding it to
`κ` changes the actual gate count. For such circuits, add shared
[`Circuit.NandParameters`](../SigabaNeoDSL/Vocab/NandCosts.lean)
in a separate, fixed module. Its `value` gives the actual natural number for
each index and name. The `sound` field proves each declared rate
`Θ(κ^d L^e)`. Use `Size.var` in finite sums and products and supply the same
named declaration via `nandParameters := params` in each submission. The formulas
must still equal the exact counts. Named parameters inside a root,
logarithm or exponential are unsupported.

The [ExpLUT certificate](../AdvancedCryptography/PE/ExpLUT/NandCosts.lean)
uses the [compiler's schedule equations](../SigabaNeoStd/Circuit/Direct/Work/Compiler.lean)
and six [public dimensions](../AdvancedCryptography/PE/ExpLUT/NandCosts/Parameters.lean).
The [normalizer](../SigabaNeoStd/Circuit/Asymptotic/Normalize.lean) retains the
power of each name in a term. The rates determine which terms are of the same
order. At the highest order with a difference, a candidate wins if every
coefficient is at most its counterpart and at least one is strictly smaller.
Missing terms have coefficient zero.

For example, suppose `A` and `B` both have linear order. Then `2A + 100`
beats `3A`, and `A + B` ties `B + A`. Comparing `2A` with `A + B` needs more
information. In that case [the comparator](../SigabaNeoStd/Circuit/Asymptotic/Compare.lean)
returns `none`. The spelling of a name and the next algorithm cannot settle
the comparison. With named parameters, equal keys imply eventual equality,
but two formulas with the same values can have incomparable keys.
`Circuit.HasNandCosts.compareKey` proves the verdict for the actual circuits.
`Standings.ranked` and `Standings.rankedTogether` check the adjacent pairs in
the proposed order and return `none` if any comparison is inconclusive.

### Reading the report

The command `#nand_cost U only ["Enc", "Dec"]` reads the certificate in
the declaring module, checks its binding to the submission and checks the
axiom allowlist. The report `sigaba-asymptotic-cost/1` stores each algorithm's
decreasing `terms`. A term has `roots` containing reduced triples
`[p, q, a]`, then `logSquared`, `kappa`, `log` and `coefficient`. A term with
named factors also has `variables`, a decreasing list of `[name, power]` pairs.
`submission.parameters` identifies the fixed declaration, its module and the
proved rates. An empty term list denotes zero. Use arbitrary-precision integers and compare the
fractions by value. The [NanoClimb adapter](../experiments/nanoclimb/README.md)
uses this order. A search score is separate from the independent
[`sigaba verify` verdict](VERIFICATION.md) for the submission.

## Interactive NAND circuits

A registry submission supplies the source program with `implementation := g`
and the physical circuit family with `circuits := f`. The source program
specifies the algorithm and its interactions. The family receives only the
public implementation, index and algorithm name. For every index `k` and
name `a`, the following three expressions use the same plan.

```lean
u.network k a                 -- f g k a
(u.network k a).interact v    -- run with the header and oracle interface of v
(u.network k a).work          -- exact installed NAND count
```

The submission theorem includes `u.Realized`. For each `v = ⟨g,a,k⟩` it
requires equality of the free interactions of the plan and `v.runOracle`
as functions of the entire input word. This covers sampling, the order and
payload of every query, every possible reply and the output. The input and
reply parsers have specified behavior even on short or extra words.
`Submission.Realized.runWith` gives the joint law of the output and final
oracle state for every stateful handler. Helpers such as ExpLUT's `Sim`
also require the interaction equality.

A phase can run a NAND block, route a copy, select data using a test and a
multiplexer, issue an external request or reject. A computation reads the
addressed wires, runs its acceptance circuit, then receives its fresh bits
and runs its data circuit. A failing acceptance test stops the computation
before that draw. A query exposes its payload and waits for the reply at
the designated ports. All addresses depend on public sizes and indices.
The host handles input framing, routing, failure and the protocol. It never
evaluates a Component's mathematical meaning or precondition to execute a
submitted block.

## Direct NAND circuits

The schedule records every physical gate, including all copies of a repeated
block and gates installed after a potential rejection. Wiring, bit views,
public constants, fanout, fresh random inputs, and the external oracle's own
computation contribute zero NAND gates. Arithmetic, secret tests, data selection
and validity circuits count in full. A carry-producing eight-bit adder costs
`5 + 7 × 9 = 68` gates. In the [two-draw example](../tests/DirectPrograms.lean),
two independent two-bit draws feed a two-bit selector. Four NANDs per bit give
eight gates, regardless of the input, samples or transcript length.

`Plan` pairs a schedule with a delayed `Network` indexed by that schedule.
Every constructor fixes the schedule it can build. `Plan.work_exact` proves

```lean
p.work = (p.phases.map Phase.work).sum
```

A loop can multiply a single schedule by the public repetition count when
the compiler proves schedule independence from the index. Its wire addresses
may still vary. Otherwise the compiler sums the individual schedules. The
score needs no gate list, input buffers, random transcript or machine tape.

### Supplying a family

The [standard compiler](../SigabaNeoStd/Circuit/Direct/Compiler/Program.lean)
inlines named subcircuits and composes blocks through sequences, public
loops, bounded early exit, parallel nodes, copies, selects, gathers and oracle calls.
`Compiler.standard_correct g supported wired` needs two facts.

1. `SupportedProgram g` supplies correctness for every component and arity.
   The block must implement that particular component on all shaped inputs,
   including rejection. Sharing a display name with a library entry is
   insufficient.
2. `wiredProgram g = true` checks the port widths of the inlined program and
   verifies that loop variables preserve buffer widths. A bounded loop
   also checks that buffer names are distinct, as required by circuit validity.

See [Regev](../SigabaNeoStd/Lattices/PKE/Regev/DirectProgram.lean),
[ExpLUT](../AdvancedCryptography/PE/ExpLUT/Direct/Program.lean) and
[FirstNonzero](../SigabaNeoStd/Tests/Submission/FirstNonzero.lean).
A custom family can provide its own proof of `Realized`. Only programs
whose expanded bodies are all empty sequences can omit both fields. They
route their inputs and initialized buffers directly to their outputs.

### Secret indexing and bounded early exit

For `gather dst table idx`, the [read circuit](../SigabaNeoStd/Circuit/Direct/Gather.lean)
takes the index and table as input wires. Let `n` be the row count, `w` the
row width, `d` the address width and `v` the destination width. The address
never determines the host's memory accesses.

- The read path costs `R = min(n, 2^d) × (7d + 4w)` NANDs. Each reachable
  row has a comparator and a word multiplexer.
- When `n < 2^d`, a further `10d + 1` gates check that the address is in
  range. A failed check rejects the run before any write.
- Widening uses zero padding. When `v < w`, the acceptance circuit checks
  the high bits of the selected value. This costs another `R + 3(w − v) + 1`
  gates, plus two gates to combine the tests when there is also a range check.
  The two paths of the kernel are charged separately. `gatherTo_work`
  proves the count.

For `until i m stop body`, the [compiler](../SigabaNeoStd/Circuit/Direct/Compiler/Until.lean)
installs all `m` rounds. Each live round runs the body, reads `stop` in the
updated store with `i` bound to that round, and commits the body's writes.
A nonzero stop word disables the remaining rounds. Their writes, failures,
draws and oracle queries have no effect. Nested loops restore the enclosing
enable on exit. A zero bound skips the body and the stop read.

In addition to each round's body, `advance_work` charges three gates for
the enable update, a nonzero test (zero gates for a one-bit stop word,
otherwise three gates per bit), and four gates per bit of retained mutable
storage. Each buffer written anywhere in the expanded body has one bank per
round, including its untouched elements. Read-only buffers use wiring only.
The installed count is independent of the first successful round.

In `FirstNonzero`, each iteration reads one of three two-bit rows at a
two-bit index. The first nonzero result stops the scan. One round costs
`3 × (14 + 8) + 21 = 87` NANDs for the gather, nine for the stop and
enable, and eight for retaining the result. The certified cost is `104κ` NANDs,
even if the first row stops the scan.

```sh
bin/sigaba circuit cost --module SigabaNeoStd.Tests.Submission.FirstNonzero \
  --submission SigabaNeo.Tests.Submission.FirstNonzero --json
```

### Verification boundary

The scorer resolves a closed theorem, checks its binding to the problem and
data, and checks the axiom dependencies of the theorem and its data.
It reads the exact formulas from `U.costs` by kernel reduction and
checks their binding to the same submitted network. A proof for another
implementation, a missing proof or an unsupported selected formula gives
no score. Modifications on any finite set of indices cannot yield a strict win.

The command runs in the local Lake environment. Use
[`sigaba verify`](VERIFICATION.md) for independent proof replay.
The [NanoClimb adapter](../experiments/nanoclimb/README.md) generates a fresh
report in its sandbox and uses the same vector function as the CLI. An
absent objective, duplicate name or different unit makes scoring fail.

For a small fixed layout, `Direct.assemble` connects the submitted phases
into one open net. Ordinary data ports must fit their public slices. A
missing stop port emits a failure flag guarded by the round enable. The
input reserves slots for the arguments, fresh bits and replies. The output
carries the result, validity bits, enable bits and query payloads.
`PortMap.gated i event` processes an event only when output bit `i` is set.
For a disabled slot the driver ignores checks and payloads, consumes no
coins or replies and may fill the reserved input bits arbitrarily. Enable
bits are internal protocol metadata. They do not enter a query payload.
`Assembly.exact` proves that every successful assembly has the plan's gate
count. `Block.toNet_correct` and `Block.toCircuit_correct` cover individual
output bits. This optional expansion plays no part in scoring.

## Modules

The shared [word operations](../SigabaNeoStd/Circuit/Ops/) include framing,
block access and field extraction. A Component can have several implementations.
For example, `Pack.tm` and `Pack.payloadTM` implement the same `Pack`.
The [payload machines](../SigabaNeoStd/Circuit/Ops/Payload/) for `Pack`, `Unpack`
and `Frame` skip unused parameter tapes. Choose the implementation whose proved
time bound the circuit uses.

The [ring operations](../SigabaNeoStd/Circuit/RingOps/) work over
`ℤ/(2^K − 1)[X]/(X^N + 1)`. The [power-of-two operations](../SigabaNeoStd/Circuit/PowerOfTwo/)
work modulo `2^w`. Each directory contains the Component meanings, their tape
implementations and direct kernel proofs. [Tape programs](../SigabaNeoStd/Machines/ComponentMachine/)
and [execution lemmas](../SigabaNeoStd/Circuit/Run/) can be imported separately.
The [polynomial bounds](../SigabaNeoStd/Circuit/Polynomial/) track the degree
of exact size expressions in a chosen class of variables.
ExpLUT supplies the table format and parameter schedule. Regev supplies the
message mask and decryption rule.

Regev and ExpLUT use the same [host handler](../SigabaNeoStd/Circuit/Run/Handler.lean)
for fair coins and the same [interpretation of oracle calls](../SigabaNeoStd/Circuit/OracleXf/SimInterp.lean).
The [simulation relation](../SigabaNeoStd/Circuit/OracleXf/Sim.lean) relates
the two runs through a state encoding. The [bounded version](../SigabaNeoStd/Circuit/OracleXf/Bounded.lean)
also tracks how much the state can grow. Regev uses this bound for its table
of queries.

| module | content |
| --- | --- |
| [Block](../SigabaNeo/Trusted/Circuit/Block.lean) | NAND blocks and their schedules |
| [Plan](../SigabaNeo/Trusted/Circuit/Plan.lean) | submitted network, execution, work and interaction equality |
| [Wiring](../SigabaNeoDSL/Wiring.lean) | proof for empty bodies |
| [Compiler](../SigabaNeoStd/Circuit/Direct/Compiler/Program.lean) | structural compilation and interaction preservation |
| [Schedule](../SigabaNeoStd/Circuit/Direct/Compiler/Schedule.lean) | public loop specialization and schedule independence |
| [Gather](../SigabaNeoStd/Circuit/Direct/Compiler/Gather.lean) | secret addressing, range checks and destination widths |
| [Banks](../SigabaNeoStd/Circuit/Direct/Compiler/Banks.lean) | retention of written buffers and read-only wiring |
| [Until](../SigabaNeoStd/Circuit/Direct/Compiler/Until.lean) | bounded early exit, nested interaction simulation and gate counts |
| [Interaction](../SigabaNeoStd/Circuit/Interaction.lean) | preservation of the joint law with an external handler |
| [Standings](../SigabaNeoStd/Circuit/Asymptotic.lean) | certified NAND formulas for eligible entries |
| [Asymptotic](../SigabaNeoStd/Circuit/Asymptotic.lean) | certified ordering of NAND cost functions |
| [ExpLUT](../AdvancedCryptography/PE/ExpLUT/Direct/Program.lean) | direct kernels for every call in all six subcircuits and all five algorithms |
| [Direct blocks](../SigabaNeoStd/Circuit/Direct/Basic.lean) | primitive operations, evaluation and gate schedules |
| [Arithmetic](../SigabaNeoStd/Circuit/Direct/Arithmetic.lean) | arbitrary widths, extended subtraction, multiplication and restoring remainder |
| [Products](../SigabaNeoStd/Circuit/Direct/Products.lean) | dot product and decryption data path |
| [Regev](../SigabaNeoStd/Lattices/PKE/Regev/DirectProgram.lean) | certified blocks for all three algorithms |
| [Lowering](../SigabaNeoStd/Circuit/Direct/Lower.lean) | bit and gate preservation for typed nets and circuits |
| [Block library](../SigabaNeoStd/Circuit/Direct/Library.lean) | arithmetic, ring operations, logic, framing and parsing |
| [Component proofs](../SigabaNeoStd/Circuit/Direct/Correct.lean) | correctness of constants, bit logic and increment, including the port encoding |
| [Program](../SigabaNeoStd/Circuit/Direct/Program.lean) | layout of the submitted phases and preservation of their count |
| [Assembly](../SigabaNeoStd/Circuit/Direct/Assemble.lean) | whole-algorithm net and external port locations |
| [`Trusted/Size`](../SigabaNeo/Trusted/Size.lean) | exact expressions for widths, counts and costs, and their bound interpretation |
| [`Trusted/Circuit/Size`](../SigabaNeo/Trusted/Circuit/Size.lean) | `Rate = (d, e)` for `Θ(κ^d log^e κ)`, `Size.order` and its soundness proof `Size.order_sound` |
| [`Trusted/Circuit/Component`](../SigabaNeo/Trusted/Circuit/Component.lean) | `Component`, `ComponentMachine`, `ComponentMachine.Implements`, `Impl` |
| [`Trusted/Circuit/Circuit`](../SigabaNeo/Trusted/Circuit/Circuit.lean) | nodes, subcircuit expansion, the meaning over a `Handler` and the computable `Implementation.runWith` |
| [`Trusted/Circuit/Cost`](../SigabaNeo/Trusted/Circuit/Cost.lean) | glue, `W`, `L`, `S`, `Implementation.report`, and source metrics |
| [`Trusted/Circuit/Check`](../SigabaNeo/Trusted/Circuit/Check.lean) | the generic rules, `Implementation.Valid`, decided by `decide` |
| [`Trusted/Circuit/Print`](../SigabaNeo/Trusted/Circuit/Print.lean) | one printed form of circuits, rendered as LaTeX and MathML |
| [`Trusted/Program`](../SigabaNeo/Trusted/Program.lean) | `Program ops`: one algorithm of a circuit at one `κ`; its law, `cost`, `costWith`, `Deterministic` |
| [`Trusted/Submission`](../SigabaNeo/Trusted/Submission.lean) | `Submission {uses, circuit, deps, paper, circuits}` and the statement `Spec` |
| [`DSL/Syntax/Circuit`](../SigabaNeoDSL/Syntax/Circuit.lean) | the readable `circuit` term (not trusted) |
| [Std/Circuit/Ops](../SigabaNeoStd/Circuit/Ops.lean) | Sampling, bit strings, logic and port operations shared by Regev and ExpLUT |
| [Std/Circuit/Ports](../SigabaNeoStd/Circuit/Ports.lean) | Certified operations and proofs for reading and writing circuit regions |
| [Std/Circuit/OracleXf](../SigabaNeoStd/Circuit/OracleXf/Basic.lean) | Replace oracle nodes in a circuit and reason about expansion, simulation and cost |
| [`Std/Circuit/WordComponent`](../SigabaNeoStd/Circuit/WordComponent.lean) | word Components: `AddMod`, `SubMod`, `MulMod`, `MulAddMod`, two butterflies |
| [`Std/Circuit/WordImpl`](../SigabaNeoStd/Circuit/WordImpl.lean) | the `columns` machine implementations of the word Components and their proofs |
| [`Std/Circuit/Examples/PolyMul`](../SigabaNeoStd/Circuit/Examples/PolyMul.lean) | the BGV polynomial product, schoolbook and NTT |
| [`Std/Circuit/Report`](../SigabaNeoStd/Circuit/Report.lean) | `#circuit_report` produces structured JSON and Component hashes |
| [`Std/Circuit/ExactWork`](../SigabaNeoStd/Circuit/ExactWork.lean) | exact work functions, evaluation and equality to the program model |
| [`Std/Circuit/ExactReport`](../SigabaNeoStd/Circuit/ExactReport.lean) | `#nand_cost` reads the cost theorem and `#submission_steps` examines the source |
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

**Sizes** (loop counts, Component sizes, buffer lengths, widths) use constants,
`+`, `*`, `⌈log₂ ·⌉`, `2^·` and `nthRoot(q, e)` over `κ`, named sizes (functions
of `κ`) and loop variables. For a positive numeral `q` the root rounds down.
The zero index follows `Nat.nthRoot 0` and returns 1. **Indices** are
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

Use `sigaba circuit cost --steps` for source program costs in reductions.
For `--implementation` this is the default. Without an index it
prints the named sizes and each algorithm's work and program cost as functions
of κ. The expressions retain constants, lower-order terms and calls to the
chosen implementation's `steps` function. The command builds the selected
modules in the local Lake project. Use `sigaba verify` for a proof verdict.

```sh
./bin/sigaba circuit cost --module SigabaNeoStd.Circuit.Examples.PolyMul \
  --implementation SigabaNeo.Circuit.Examples.PolyMul.schoolbook
./bin/sigaba circuit cost --module SigabaNeoStd.Tests.Submission.Schoolbook \
  --submission SigabaNeo.Tests.Submission.Schoolbook --steps 4 --json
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

Some `steps` definitions simulate a tape. Use `--defer-steps N` to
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

Every invocation contributes to the corresponding algorithm's work.
The step functions are available for source analysis. Ranking uses only
the NAND counts of the submitted algorithms.

## Asymptotic metrics

The three metrics of a source program are size expressions in `κ` computed from the circuit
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

These asymptotic orders describe source complexity. At a particular index
the exact gate counts can give a different order. At κ = 4 the submitted
schoolbook circuit uses 525,112 gates and the transform circuit uses
549,600. Both numbers are [checked in Lean](../tests/Submission.lean).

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
Spec P R u := (u.circuit.Valid ∧ u.Matches ∧ u.Realized) ∧ ∃ h : u.Deterministic, ∀ i, premises → ∀ I, oracle properties →
  P.prop i u.oracle (u.impl h) I
```

The DSL checks `u.Matches` automatically. The circuit must use the problem's vocabulary version
and contain every required algorithm by name. It may include additional algorithms such as a simulator.
In the DSL, `implementation := G` names the source and `circuits := f`
supplies the physical family. The proof block includes `realized := h`.
The circuit validity and determinism proofs default to `by decide`. Both
`costs` blocks for formulas and proofs are required. See [the DSL](DSL.md#9-submissions).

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
sigaba circuit cost --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --json > out/regev/nand.json
sigaba circuit score out/regev/nand.json --order Enc,Dec,KeyGen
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

CI runs `sigaba verify --ledger` for Regev and ExpLUT in parallel. Both checks must pass.
Each result is saved as `verify.json` beside its page, PDF, LaTeX source, JSON report
and Component diff in the `circuit-review` artifact. CI passes that result to both
`circuit report` and `circuit check-tex` to compare the declarations and the ordered
formulas with the independent replay. Both checks use the declared problems without
an external approval snapshot. Pull requests compare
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
- **Score** uses the submitted NAND cost JSON and the algorithm order given by `--order`.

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
| registry network matches its source program | proved for every name and index | `Submission.Realized` |
| count of the submitted network | proved equal to the sum over its physical phases | `Plan.work_exact` |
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
notations and finer source-machine glue costs for `gather`. The submitted
NAND count for `gather` is exact.
