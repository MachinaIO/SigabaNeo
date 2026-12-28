# Implementation graphs and cost

Every computation in SigabaNeo is a **graph of IR calls**: the algorithms of a submission, the
attackers of an assumption and the reductions and simulators of a proof. There is no other machine
model. From one graph SigabaNeo derives the meaning, the exact cost of a run, the asymptotic
metrics `W`, `L` and `S`, a LaTeX document, a web page and the IR table with its diff. The aim is
that an AI can keep optimizing an implementation while a human still reviews it correctly: the
description and the implementation come from the same data, so they cannot disagree.

```mermaid
flowchart LR
  P["★ problem<br/>algorithms, games, sizes in κ<br/>graph language version"]
  S["submission (AI)<br/>IRs: Lean functions<br/>implementations: machines with proofs<br/>graph in κ<br/>correctness and security proofs"]
  subgraph SN["SigabaNeo (fixed)"]
    C1["meaning and exact cost"]
    C2["W, L, S and their orders"]
    C3["LaTeX document, web page"]
    C4["IR table and diff"]
  end
  P --> SN
  S --> SN
```

★ marks what humans review: the problem, the generated document, and the IR diff (the Lean
source of new or changed IRs). A submission never declares its costs.

## Modules

| module | content |
| --- | --- |
| [`Trusted/Graph/Size`](../SigabaNeo/Trusted/Graph/Size.lean) | size expressions, `Rate = (d, e)` for `Θ(κ^d log^e κ)`, `Size.order` and its soundness proof `Size.order_sound` |
| [`Trusted/Graph/IR`](../SigabaNeo/Trusted/Graph/IR.lean) | `IR`, `IRMachine`, `IRMachine.Implements`, `Impl` |
| [`Trusted/Graph/Graph`](../SigabaNeo/Trusted/Graph/Graph.lean) | nodes, subgraph expansion, the meaning over a `Handler` and the computable `Implementation.runWith` |
| [`Trusted/Graph/Cost`](../SigabaNeo/Trusted/Graph/Cost.lean) | glue, `W`, `L`, `S`, `Implementation.report`, and `pack` for single-number harnesses |
| [`Trusted/Graph/Check`](../SigabaNeo/Trusted/Graph/Check.lean) | the generic rules, `Implementation.Valid`, decided by `decide` |
| [`Trusted/Graph/Print`](../SigabaNeo/Trusted/Graph/Print.lean) | one printed form of graphs, rendered as LaTeX and MathML |
| [`Trusted/Program`](../SigabaNeo/Trusted/Program.lean) | `Program ops`: one algorithm of a graph at one `κ`; its law, `cost`, `costWith`, `Deterministic` |
| [`Trusted/Submission`](../SigabaNeo/Trusted/Submission.lean) | `Submission {uses, graph, deps, paper}` and the statement `Spec` |
| [`DSL/Syntax/Graph`](../SigabaNeoDSL/Syntax/Graph.lean) | the readable `graph` term (not trusted) |
| [Std/Graph/Ops](../SigabaNeoStd/Graph/Ops.lean) | Sampling, bit strings, logic and port operations shared by Regev and ExpLUT |
| [Std/Graph/Ports](../SigabaNeoStd/Graph/Ports.lean) | Certified operations and proofs for reading and writing graph regions |
| [Std/Graph/OracleXf](../SigabaNeoStd/Graph/OracleXf/Basic.lean) | Replace oracle nodes in a graph and reason about expansion, simulation and cost |
| [`Std/Graph/WordIR`](../SigabaNeoStd/Graph/WordIR.lean) | word IRs: `AddMod`, `SubMod`, `MulMod`, `MulAddMod`, two butterflies |
| [`Std/Graph/WordImpl`](../SigabaNeoStd/Graph/WordImpl.lean) | the `columns` machine implementations of the word IRs and their proofs |
| [`Std/Graph/Examples/PolyMul`](../SigabaNeoStd/Graph/Examples/PolyMul.lean) | the BGV polynomial product, schoolbook and NTT |
| [`Std/Graph/Report`](../SigabaNeoStd/Graph/Report.lean) | `#graph_report` produces structured JSON and IR hashes |
| [`Std/Graph/ExactWork`](../SigabaNeoStd/Graph/ExactWork.lean) | exact work functions, evaluation and equality to the program model |
| [`Std/Graph/ExactReport`](../SigabaNeoStd/Graph/ExactReport.lean) | `#graph_cost` and `#submission_cost` extract functions and optional integer evaluations |
| [`Trusted/Paper`](../SigabaNeo/Trusted/Paper.lean) | typed terms, parameter equations, run laws and the shared mathematical notation |
| [`SigabaNeoLatex`](../SigabaNeoLatex.lean) | formula rendering, paragraph layout and the binding appendix |
| [`python/sigaba_graph.py`](../python/sigaba_graph.py) | `sigaba graph cost`, `report`, `check-tex`, `diff` and `score`, including the single document compositor |

## IRs

An IR is the unit of computation a graph calls. **A submission defines IRs freely; they need no
approval.** Neither the problem nor the submission lists the IRs it uses: a `call` node carries
the implementation it chooses, and with it the IR, and `Implementation.ops` collects them from
the graph. An IR is a plain Lean value:

```lean
structure IR where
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
bits to the outputs; the law of the IR is the image of the uniform bits (`IR.law`). An
implementation must be correct on the inputs of the right shape that satisfy `require`
(`IR.Admissible`). Ordinary Lean definitions serve as helpers:

```lean
def MulMod : IR := residueIR "MulMod" ["a", "b", "q"] ["r"] fun
  | [a, b, q] => [a * b % q]
  | _ => [0]
```

### Implementations

**An implementation** (`Impl ir`) is one real machine for all parameters together with its
proofs, in one structure: there is no implementation without its proofs.

```lean
structure Impl (ir : IR) where
  label : String                       -- tells the implementations of one IR apart
  cost : Size                          -- the order of the number of steps, in the parameters
  steps : List ℕ → ℕ                   -- the exact number of steps
  size : ℕ                             -- a bound on the description length of the machine
  machine : ∃ A : IRMachine, A.Implements ir steps ∧ ir.requiredTapes ≤ A.tapes ∧ A.descLen ≤ size
  shaped : ir.OutputsShaped
  tight : ∃ C, 0 < C ∧ ∀ ps, …  steps ps ≤ C (cost + 1) ∧ cost ≤ C steps ps
```

An `IRMachine` is a cslib-frontier multi-tape machine with fair coins, no oracle channel and no
clock (`MultiTapePTM`). `A.Implements ir steps` says that on every admissible input `A` halts
after exactly `steps ps` steps on every coin sequence and not before (`halts`), and that the law
of its output tapes is the law of the meaning (`correct`). `A.descLen` is the length of the
canonical encoding of its transition table. `tight` makes `cost` a tight `Θ` bound on `steps`.
The same witness needs a tape per parameter plus enough tapes for the larger of the input and
output port lists. For each admissible input and every coin string of the prescribed length,
`shaped` proves the output port count, each element count and every element's width before
encoding. This rules out truncation even if the graph writes into a wider buffer.

The machine is the explicit witness of `machine`. It sits in a proposition because machines
compiled by cslib-frontier are not computable, and graphs and reports must evaluate. Inputs start
one word per tape (the parameters in binary, then one word per input port, elements in fixed
width, big-endian). The parameter tapes are inputs only: their final contents are free, so a
machine need not read or erase a parameter it does not use. Outputs end one word per tape on the
tapes after the parameter tapes, every other tape after them blank (`IRMachine.outView`).

For a deterministic tape program, choose the lemma in
[`IRMachine/Prog.lean`](../SigabaNeoStd/Machines/IRMachine/Prog.lean) that matches its final layout.
`implements_prog` moves results from the first tapes into their output positions and charges
the relay's steps. If the program already produces `IR.outputStore`, `implements_prog_direct`
uses its exact running time directly. Both proofs require the same input independence of time.

Rules:

- The number of steps depends only on the size parameters, never on input values. Upper and lower
  bounds are then one expression, and running time does not depend on secrets.
- Randomness is a fixed number of uniform bits. Processing with a random number of rounds
  (rejection sampling) is not an IR: write an `until` node with a maximum number of rounds.
- An IR machine has no oracle channel, so only `oracle` nodes call oracles.
- IR granularity is steered by the metrics: a large IR worsens `S` and `L`, so independent work
  should appear as parallel loops in the graph.
- Word length is a parameter: `w = Θ(log κ)` words for lattices, `w = 1` for bit-level code.

### Several implementations of one IR

An IR may have any number of implementations, each a separate `Impl ir` value with its own
machine, cost and proofs, told apart by its label. AIs add and improve implementations per IR; a
call in the graph names the one it uses, so one graph can choose a latency-oriented
implementation in one place and a work-oriented one in another. The IR table shows the IR once
with all its implementations, and calls of an IR with several implementations show the label
(`MulMod^{columns}_w(a, b, q)`). Implementations do not change the IR's hash, so adding,
removing or re-costing one is an "implementation only" change in the diff. `Check` rejects two
different implementations of one IR name with one label, and two IRs of one name with different
ports. The report rejects two IRs of one name with different meanings. Report generation fails
if an operation lacks a meaning hash, an IR definition or an implementation definition.

## Graph language version

A problem declares the version of the graph language (the nodes, the glue and the cost rules) in
which its implementations are written; a graph records it as `vocabulary`. Version 1, the default,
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

## Graphs

An `Implementation` has named sizes, buffers, subgraphs and algorithms. It may also carry
assumption labels. A submission report reads proof premises from the submission declaration.

| node | meaning |
| --- | --- |
| `call op sizes ins outs` | call one implementation of an IR once; `op` carries the IR and the chosen `Impl` |
| `seq` | in order |
| `parallel i n` | independently for `i < n`; each iteration writes only places other iterations never access |
| `loop i n` | sequentially for `i < n` |
| `until i m stop` | at most `m` rounds, stopping after the first round whose `stop` element is nonzero; failing to stop is an error probability in the correctness proof |
| `copy`, `select`, `gather` | data movement, conditional choice, data-dependent read |
| `oracle` | an oracle of the problem |
| `invoke` | a named subgraph, expanded before the meaning and the costs |

There is no reduction node: a parallel sum is a `loop` of `parallel` rounds, and an NTT is
`log N` rounds of `N/2` parallel butterflies.

**Sizes** (loop counts, IR sizes, buffer lengths, widths) use constants, `+`, `*`, `⌈log₂ ·⌉` and
`2^·` over `κ`, named sizes (functions of `κ`) and loop variables. **Indices** are
`base + Σ coef · var` with size expressions as coefficients, so `j + 2^s k` is an index.

**Meaning.** A graph runs in any monad that can fail, given a `Handler`: where coins come from and
how oracles answer. Every call of a randomized IR takes the next `rand` coins, every buffer that is
not an input starts at zero, and a violated precondition fails. `Implementation.runWith` is the
computable run on a list of coins, used for test vectors; `Program.runOracle` is the run against
fair coins and oracle channels.

### Syntax

```lean
def schoolbook : Implementation := graph "PolyMul (schoolbook)"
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
| call | `outs ← X⟨sizes⟩(ins)`, where `X` is a Lean constant of type `Impl ir` |
| `loop`, `parallel` | `loop i < n` or `parallel i < n`, then an indented block |
| `until` | `until i < m stop x[e]`, then an indented block |
| copy | `x[e] ← y[f]`, or `x[e +: n] ← y[f +: n]` for `n` elements |
| select, gather | `x ← if c then y else z`, `x ← gather buf at y` |
| oracle | `outs ← oracle O(ins)`, ports with `+: n` |
| subgraph | declared by `subgraph S (X T) …`, invoked by `S(A, T)` |

The elaborator splits each index into a base and coefficients of the loop variables in scope:
`tw[p * (L + 1) + s]` becomes base `0` and coefficients `L + 1` for `p` and `1` for `s`. Indices
that are not affine are kept whole, and charged the whole buffer per round. The syntax is a
front end (`SigabaNeoDSL`): `graph` is an ordinary Lean term that produces the same
`Implementation` data, and nothing in it is trusted.

## Programs and their cost

`Program ops` (`SigabaNeo.Trusted.Program`) is one algorithm of a graph at one index `κ`, with
`ops` oracle channels; an `oracle` node named `"i"` queries channel `i`. Algorithms of primitives
(`Impl.program`), attackers in assumptions and reductions are all programs. A family of programs,
one per `κ`, is non-uniform: an attacker may use a different graph at every index. A program
exchanges words through word ports (a buffer region, optionally followed by a length element).

**The cost of a program is defined from its graph.** There is no compiled machine and no compiler
theorem:

```
Program.cost P = 1 + descLen P.graph + inputBits + exactWork
Program.costWith P c = Program.cost P + Program.queryCost P c
```

- `descLen` is the description length of the graph: its sizes, buffers, subgraphs and algorithms,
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

`Program.Deterministic` says the algorithm calls no randomized IR; it is decidable.

## Exact work functions

Run `sigaba graph cost` on a graph or a closed submission. Without an index it
prints the named sizes and each algorithm's work and program cost as functions
of κ. The expressions retain constants, lower-order terms and calls to the
chosen implementation's `steps` function. The command builds the selected
modules in the local Lake project. Use `sigaba verify` for a proof verdict.

```sh
./bin/sigaba graph cost --module SigabaNeoStd.Graph.Examples.PolyMul \
  --implementation SigabaNeo.Graph.Examples.PolyMul.schoolbook
./bin/sigaba graph cost --module SigabaNeoStd.Tests.Submission.Schoolbook \
  --submission SigabaNeo.Tests.Submission.Schoolbook --kappa 4 --json
```

The second command gives 425,496 work steps at κ = 4. Program cost adds
204 input bits, the description length and one initial step. External oracle
charges belong to `Program.queryCost`. These counts use the full-round
model, including the upper bound of each `until`. They do not measure elapsed
time or predict the stopping round of a particular execution.

`ExactWork.work_eq` proves equality to `Program.exactWork` for every graph,
algorithm and κ. A round independent of its index becomes a multiplication.
Otherwise evaluation sums over the actual indices from zero to the count
minus one. `ExactWork.inputSize_eq` and `ExactWork.program_cost` relate
input preparation and the full program cost to the same model.

Some `steps` definitions simulate a tape. Use `--kappa N --defer-steps` to
compute all sizes, graph overhead and IR call multiplicities without running
those functions. At κ = 4 the same example gives the exact expression

```text
Mul.work(4) = 10136
  + 64 * SigabaNeo.Graph.Word.MulAddMod.columns.steps([12])
  + 8 * SigabaNeo.Graph.Word.SubMod.columns.steps([12])
```

`ExactWork.deferSteps_eq` proves that evaluating the deferred terms gives
the original work. The report groups identical calls by IR, implementation
and arguments. The JSON schema `sigaba-exact-cost/1` uses `workExpr` and
`inputBitsExpr` for functions, `work`, `inputBits` and `programCost` for
numeric evaluations, and `deferred.glue` and `deferred.calls` for unevaluated
terms. Read counts as arbitrary-precision integers.

The [NanoClimb adapter](../experiments/nanoclimb/README.md) ranks complete
integer work evaluations at the chosen κ in the caller's `--order`. Its
optional `uniqueIR` field sums the maximum single-call step count for each
IR definition hash across all expanded algorithms, including any simulator.
The numeric report lists these contributions in `uniqueIRs`. A body executed
zero times contributes nothing. This objective is separate from the graph's
asymptotic IR sum below.

## Asymptotic metrics

The three metrics of a submission are size expressions in `κ` computed from the graph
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

`S`, the IR sum, adds the cost of the chosen implementation at every call site **at the sizes
actually passed**, so an IR that looks cheap but receives a huge input is charged for it. A body
depending on its loop variable is charged at its worst round.

**Glue** is the work outside the IRs. It is charged in `W`, `L` and `Program.cost` alike, so that
work cannot move into it for free. It models a machine with one tape per buffer.

| glue | cost |
| --- | --- |
| IR call | bits of its ports |
| `copy`, `select` | bits moved |
| `gather` | the whole buffer |
| `oracle` | bits of the query and the answer |
| a loop round | `1` for the counter (amortized binary counter), plus the head moves of each reference in the body: `2 · coef · width`, or the whole buffer if the loop variable is not linear in the index |

The description length of IR machines is not part of `W`, `L` or `S`: one machine reads its sizes
from its input, so its table is a constant. It is part of `Program.cost`.

**Priority is the user's choice.** The existing standings (`SigabaNeo.Standings`,
`Submission.score`) and `sigaba graph score` compare asymptotic orders
lexicographically. They sort algorithms by name so changes in declaration
order leave scores unchanged. `pack` uses two digits per exponent, capped at
`99`. An uncertified order packs as `9999`. The default priorities are work,
latency and IR sum.

### Example: schoolbook versus NTT

[`PolyMul`](../SigabaNeoStd/Graph/Examples/PolyMul.lean) writes the product in
`Z_q[X]/(X^N + 1)` twice with `N = 2^{⌈log₂ κ⌉+1}` and `w = 2⌈log₂ κ⌉ + 8`. Both are proved valid
and their orders proved by `decide`; [`tests/Graph.lean`](../tests/Graph.lean) checks that both
compute the negacyclic product at `N = 8, 16, 32`.

| | `W` | `L` | `S` |
| --- | --- | --- | --- |
| schoolbook | `Θ(κ² log² κ)` | `Θ(κ log² κ)` | `Θ(log² κ)` |
| NTT | `Θ(κ log³ κ)` | `Θ(log³ κ)` | `Θ(log² κ)` |

## Generic rules

There are no per-problem prohibition lists. `Implementation.errors` lists the violations, and
`Implementation.Valid` (no errors) is decidable:

- names are unique and resolve; arities match; a subgraph only invokes earlier ones;
- sizes mention only `κ`, earlier named sizes and variables in scope; IR sizes and implementation
  costs only their parameters, never `κ`;
- one IR name and label name one implementation, and one IR name has one shape of ports;
- no iteration of a `parallel` node reads or writes a location written by another iteration.
  The check uses polynomial bounds on index ranges and repeats after substituting subgraph
  arguments. In-place updates within one iteration are allowed. A gather can read its entire
  source buffer, so that buffer must be read-only across parallel iterations.

Value-independent step counts and correctness are part of `Impl`; the absence of oracle channels
in IR machines holds by construction.

## Submissions

A submission (`SigabaNeo.Trusted.Submission`) gives the oracles it uses, one graph with an
algorithm named after each algorithm of the primitive, and the premises of each requirement. At
index `κ`, algorithm `a` is the program `⟨graph, a, κ⟩`. Its statement is

```lean
Spec P R u := (u.graph.Valid ∧ u.Matches) ∧ ∃ h : u.Deterministic, ∀ i, premises → ∀ I, oracle properties →
  P.prop i u.oracle (u.impl h) I
```

The DSL checks `u.Matches` automatically. The graph must use the problem's vocabulary version
and contain every required algorithm by name. It may include additional algorithms such as a simulator.
In the DSL, `implementation := G` gives the graph, and the proof block may give `graph :=` and
`deterministic :=` (both `by decide` by default). The costs are not part of the statement and are
never declared: they are the metrics of the graph, compared outside Lean (docs/DSL.md, §9).

## Reports, pages and diffs

```sh
sigaba graph report --module SigabaNeoStd.Graph.Examples.PolyMul \
  --implementation SigabaNeo.Graph.Examples.PolyMul.ntt --out out/ntt \
  [--previous out/schoolbook/report.json] [--pdf]
sigaba graph report --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev --out out/regev \
  [--verdict verify.json] [--pdf]
sigaba graph check-tex --module SigabaNeoStd.Lattices.PKE.Regev \
  --submission SigabaNeo.Lattices.PKE.Regev out/regev/document.tex [--verdict verify.json]
sigaba graph diff out/schoolbook/report.json out/ntt/report.json
sigaba graph score out/ntt/report.json --order work,latency
```

`report` runs `#graph_report I` or `#submission_report U` in the caller's Lake project without the isolation of
`sigaba verify`. It gives no proof verdict. It writes `report.json`, `document.tex`,
`index.html` and `ir-diff.json`, and exits with `1` for graph or IR hash errors.

Use `--submission` with the closed DSL theorem and its declaring module. The command reads
the named graph, problem, selected oracles and each requirement's premises from the Lean
declarations. Inline graph expressions need a named definition. A graph wrapped in a
`noncomputable` definition can be reported if unfolding and projecting its data produces
an executable expression. Lean checks definitional equality with the original graph.

An optional `paper :=` field adds a [construction](PAPER.md) before the exact graph trace.
The schema `sigaba-graph-report/3` carries the paper mode and ordered equations. The CLI
composes the complete TeX source once from these rows. `check-tex` regenerates that
source and checks the supplied bytes, including the preamble and appendix.
It never typesets the supplied file. Both commands run Lean in the selected local project.

`--verdict` displays an existing verification result. In submission mode the theorem and
module must match. For a successful result the problem, its module and the ordered paper
formulas and domains must also match. The displayed
source digest identifies the checked version. Report generation does not authenticate the file
or establish that the current source tree still has that digest.

The CI artifact `graph-review` contains the Regev and ExpLUT pages, PDFs, LaTeX sources,
JSON reports and IR diffs. CI runs `check-tex` on both documents. Pull requests compare
against the report cached by the main-branch build for the exact base commit. If that report is unavailable, the job
summary says so and lists all IRs as new.

`--pdf` also writes `document.pdf` using XeLaTeX or, if unavailable, LuaLaTeX with shell
escape disabled. Use a TeX installation with `fontspec`, `fvextra`, `algorithm`,
`algpseudocode`, `mathtools`, `longtable`, `booktabs`, `hyperref` and `needspace`.
JuliaMono is preferred for Lean symbols, with DejaVu Sans Mono as a fallback. The `latex` field of `report.json` contains
the same UTF-8 source as `document.tex`. See `document.log` for typesetting diagnostics.

- **LaTeX document**: the mathematical construction when present, its bindings, sizes,
  the algorithms and subgraphs as pseudocode, the Lean source of every
  IR and of the submission's definitions it uses, a table of the implementations called (cost and
  order at use) and a table of the orders of `W`, `L`, `S` per algorithm.
- **Web page**: an overview, the algorithms as pseudocode (parallel loops highlighted, IR names
  linked), the costs with a `κ` field that evaluates the graph cost expressions for the
  current and previous versions, the assumptions, the
  IR table (ports, randomness, implementations with their costs, uses, Lean source), the
  definitions, the scope of the guarantees, and a comparison with `--previous`. The static page
  uses Lean's MathML. Long cost formulas are displayed as numbered equations derived from the
  same Lean size expression, with each distinct subtree listed once. The full expressions remain
  in `report.json`. Only the `κ` calculator needs JavaScript. It evaluates those subtrees in order
  with exact integers and shows a dash for invalid inputs or an exponent above 4096.
- **IR table**: the `irs` of `report.json`, one entry per IR with its hash and implementations.
- **Score**: `score` packs the orders of the chosen metrics, in the given priority, with `pack`.

**IR meanings are shown as Lean code.** The report takes the source of each IR's declaration and
of every definition of the submission it uses from the Lean environment; definitions of Lean, its
libraries and the trusted base are shown by name.

An IR is identified by the **hash of its Lean value without its name**: parameters, ports,
randomness, precondition and meaning (FNV-1a, 64 bits, of a canonical form). In the hash, a
constant of Lean, its libraries or the trusted base stands for itself; every other constant is
replaced by the hash of its own value, and binder names are ignored. Renaming an IR or a helper
changes no hash; changing a helper changes the hash of every IR that uses it. Implementations are
left out. The diff classifies IRs:

| status | meaning | to read |
| --- | --- | --- |
| new | a meaning not in the previous version | the Lean source |
| meaning changed | same name, different meaning | old and new source side by side |
| implementation only | same meaning, changed implementation declaration, label or cost | no |
| renamed | same meaning, new name | no |
| removed | no longer used | no |
| duplicate | several names with one meaning | a warning to merge |

The `toReview` count covers new and changed IR meanings. The `sourceChanges` entries in
`ir-diff.json` and the page comparison also show line changes in sizes, algorithms, subgraphs,
parameter schedules, paper equations, their bindings and Lean helper definitions. These textual diffs include edits to comments. A helper change
can explain a changed IR hash even when that IR's own source is identical.

Two IRs that compute the same thing in different
code get different hashes; a proof of equivalence lets the new one replace the old.

## What is guaranteed

| claim | status | basis |
| --- | --- | --- |
| correctness and security | proved, under assumptions | Lean theorems on the run of the graph |
| each IR implementation computes its meaning in exactly `steps = Θ(cost)` steps | proved per implementation | `Impl` |
| the cost of a program | by definition | `Program.cost` includes input preparation, exact steps, glue and description lengths |
| orders of `W`, `L`, `S` | proved | `Size.order_sound` |
| latency | structural | from the graph; parallelism inside IRs is not counted |
| graph trace and cost expressions | by construction | graph rows and size expressions shared by both renderers |
| parameter equalities and fixed size conditions | proved for a book of equations | `Parameters.certified` |
| stable layout and joint output laws on the declared input domains | proved for each mathematical page | `Page.certified` |
| LaTeX and MathML notation, value bindings, sampling labels, encodings and typesetting | human review | mathematical definitions and the renderer |
| new or changed IR meanings are what is wanted | human review | their Lean source in the report |
| the problem asks for the right thing | human approval | problem review |
| binaries and real running time | out of scope | nothing is compiled or run outside Lean |
| security at concrete parameters | none | proofs are asymptotic |

## Status

The graph language includes `parallel`, `loop` and `until`, checks for valid graphs, and
reports of work, latency and IR sum. The [polynomial product](../SigabaNeoStd/Graph/Examples/PolyMul.lean)
compares schoolbook and NTT graphs. Two submissions also use graphs for their security reductions.

- [Regev](../SigabaNeoStd/Lattices/PKE/Regev.lean) implements `KeyGen`, `Enc` and
  `Dec` in [one graph](../SigabaNeoStd/Lattices/PKE/Regev/Graph.lean). Its [IND-CPA reduction](../SigabaNeoStd/Lattices/PKE/Regev/Reduction.lean)
  simulates the challenger and the shared random oracle using a decision LWE instance.
- [ExpLUT](../AdvancedCryptography/PE/ExpLUT.lean) implements `setup`, `enc`, `keyGen`,
  `dec` and the simulator `Sim` in [one graph](../AdvancedCryptography/PE/ExpLUT/Graph.lean).
  Its [weak attribute-hiding reduction](../AdvancedCryptography/PE/ExpLUT/Efficient.lean)
  simulates the experiment, including key queries, using a circular Ring-LWE instance.

For sufficiently large `κ`, both reductions give a graph for each adversary of cost at
most `2^κ`. Its cost is at most `2^(28 * κ)` times the adversary's cost. See the bounds for
[Regev](../SigabaNeoStd/Lattices/PKE/Regev/Spec.lean) and [ExpLUT](../AdvancedCryptography/PE/ExpLUT/Hiding.lean).
The [verification commands](../README.md#check-the-graph-submissions) use the declaring modules.

Open design questions include the exact grammars of sizes and indices, approval of
notations and finer glue costs for `gather`.
