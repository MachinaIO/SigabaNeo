# Fixed circuits and NAND accounting

A `Circuit` describes the whole computation for a fixed input shape. A
`Subcircuit` names a reusable circuit and supplies its equations and proof.
The arithmetic library and the machine bridge are available together through
`import SigabaNeoStd.Circuit`.

This is a second submission type. A problem author chooses it by declaring a
`SigabaNeo.Fixed.Problem`. Existing registry problems and their tape clocks keep
their own checker target. A theorem for one type cannot discharge the other.

For a small complete example start with
[FixedProblem](../SigabaNeoStd/Circuit/Examples/FixedProblem.lean) and
[FixedSubmission](../SigabaNeoStd/Circuit/Examples/FixedSubmission.lean).
Its source and target games are identical. It tests composition and makes no
claim about a cryptographic scheme.

## Review a submission

After the usual Core build, run the following commands from the repository root.
The writer creates a new file. The checker regenerates it from the replayed
declarations and compares every byte. Neither option invokes a TeX engine.

```sh
bin/sigaba verify --module SigabaNeoStd.Circuit.Examples.FixedSubmission \
  --theorem SigabaNeo.Fixed.Example.demo --write-tex construction.tex --json
bin/sigaba verify --module SigabaNeoStd.Circuit.Examples.FixedSubmission \
  --theorem SigabaNeo.Fixed.Example.demo --check-tex construction.tex
```

For [external projects](VERIFICATION.md), use an independently approved problem
snapshot with `--against` to bind the problem. Check the problem's port types,
correctness predicate, challenge distributions, source assumption, cost factor
and budget. The theorem ranges over
all natural indices. The document and JSON specialize the family at the problem's
`preview` index. Their scope is that one instance. Registry submissions use [interactive circuits](CIRCUIT.md) and the assumption ledger.

## Score the whole family

```sh
bin/sigaba circuit cost --module SigabaNeoStd.Circuit.Examples.FixedSubmission \
  --submission SigabaNeo.Fixed.Example.demo
```

The preview index does not enter the ranking. The command reports the certified NAND cost function for `Mix`,
`18κ + 19` from `demo.costs`. The same `#nand_cost` command serves
the [NanoClimb judge](../experiments/nanoclimb/README.md). Each certified
name must identify a unique signature for all sufficiently large κ.
Give an explicit algorithm order. Each position counts all installed NAND gates
in that algorithm. Wiring and random inputs alone cost zero. Naming a
subcircuit leaves the count unchanged. Use the verifier for independent
replay and final acceptance.

## Execution and exact work

The [trusted grammar](../SigabaNeo/Trusted/Fixed/Circuit.lean) has one logical gate,
two-input NAND. The internal wire types are bits, fixed-width bit vectors and
pairs of these types. A net uses wiring, pairing, composition and scans of other
nets. A scan passes one state bit from low to high across equally wide words. An
empty scan returns its initial state. Each nonempty scan uses one first cell and
one remaining cell per further position. Both cells contain only net syntax.
Fixed shifts, resize, bit access, slicing, concatenation, reinterpretation and
literal rails are static wiring. The input values cannot choose a connection.
Unsigned and signed numbers, packed bits and flags have distinct port tags.

| Circuit form | Evaluation | NAND work | Scheduled span | Fresh bits |
| --- | --- | --- | --- | --- |
| Return | Route prior wires | 0 | 0 | 0 |
| Bind | Evaluate once and extend the context | Sum | Sum | Sum |
| Seq | Feed outputs to the next stage | Sum | Sum | Sum |
| Parallel | Same input, concatenate outputs | Sum | Maximum | Sum |
| Loop | Thread equal-shaped state through n copies | n times | n times | n times |
| UniformBits(w) | Read w bits from the tape | 0 | 0 | w |

The first branch consumes the low part of the tape. Fan-out of a bound wire
costs zero. Two copies of a circuit count twice. Parallel branches use disjoint
tape segments. Scheduled span serializes each net internally. It describes the
chosen schedule and does not predict GPU latency. The gate tally excludes the
cost of random sources, circuit generation, I/O and memory. Zero gate count
alone gives no bound on these resources.

`Circuit.work_exact` proves agreement with the expanded NAND list. Normal scoring
uses structural counts. The [standard networks](../SigabaNeoStd/Circuit/Words.lean)
and [standard subcircuits](../SigabaNeoStd/Circuit/Arithmetic.lean) live outside
the trusted grammar. For two unsigned w-bit inputs with w positive, their exact
costs are as follows.

| Operation | Output | NAND gates | w = 8 |
| --- | --- | --- | --- |
| Add | unsigned w+1 | 5 + 9(w−1) | 68 |
| Sub | signed w+1 | 10(w+1) | 90 |
| Mul | unsigned 2w | 4w² + (w−1)(5 + 9(2w−1)) | 1236 |

Addition shares intermediate NAND outputs within the half and full adders.
Subtraction complements the widened second input and starts a chain of full
adders with carry one. Multiplication masks w shifted rows of width 2w and
adds them with w−1 ripple chains, dropping the high carry of each addition.
The code proves the resulting integer equalities. The counts describe these
specific networks, with no global constant folding or minimality claim.

## Subcircuits and equations

Place reusable subcircuits in `SigabaNeoStd/Circuit`. A `Subcircuit` packages an
expanded circuit, a `Plan` indexed by that circuit and a `Page`. Use `s.call` in
a plan to print a named subcircuit and include its definition. Sequencing,
parallel composition and iteration preserve the circuit index. Nested calls
are finite by construction. There is no user-supplied cost field.

Use the mathematical language from [the paper guide](PAPER.md). Choose the
input symbols, local equations and outputs. The page name is an alphabetic
operator printed in math sans serif. No raw TeX is accepted. The page binds
inputs in port order and interprets each output by its tag. It uses the
natural number encoded by the joint coin tape as r. The `exact` field proves
agreement for every input and tape. `Page.distribution` then proves equality
of joint output laws. Review mathematical conventions and Lean instances used
by overloaded symbols along with the displayed equations. TeX layout itself is
outside the Lean kernel. `Subcircuit.Refines` states the kernel contract on
all inputs and tapes. [The CUDA library](GPU.md) connects it to decoded PTX,
typed readback and equality of the joint output laws. To certify a whole
submission, [bind the GPU theorem](GPU.md#certifying-a-submission) to
`u.data.algorithm κ i` for every index and every algorithm. A theorem
about one subcircuit or the preview index alone cannot establish this.

## Machine boundary

[Machine](../SigabaNeo/Trusted/Fixed/Machine.lean) uses cslib-frontier's
multi-tape machines with explicit input and output encodings. Tests have finite
control and a clock valid on every input and coin tape. Machine cost charges a
dense description, the declared time bound and the coin length. A reduction
maps target tests to source tests and supplies gain and cost inequalities.
`Submission.secure` transfers a source bound conditional on the assumption.
The transformation between tests is a Lean function. The tests themselves
must have machine witnesses.

[The bridge](../SigabaNeoStd/Circuit/Bridge.lean) proves both directions at
each fixed finite interface. It preserves every coin tape and therefore the
output distribution. Neither compiler needs the list of possible inputs.

### Circuit to machine

[Compilation](../SigabaNeoStd/Circuit/Bridge/ToMachine.lean) assigns consecutive
cells to inputs, random bits and NAND results. A reference to an earlier result
reuses its cell. Constants reside in the instruction stream. The compiler
preserves all output wires, including repeated references and empty returns.
`Circuit.program_gates` proves that there is exactly one NAND write per gate.

The deterministic machine uses one work tape, a program counter and two bits
of control for the operands. Every visit starts and ends at cell zero. Number
cells from zero and write `R(i) = 2i+1` for the cost of loading cell i.
A literal loads in one step. Let n count input and random bits together.

| Phase | Exact steps |
| --- | --- |
| Copy the input and return home | 2n |
| Write the NAND of a and b to cell i | R(a) + R(b) + 2i + 1 |
| Emit a result pin a | R(a) + 1 |
| Halt | 1 |

[The clock](../SigabaNeoStd/Circuit/Bridge/Clock.lean) sums these costs
directly from pin addresses. `Circuit.compiled_halts_iff` proves that this
is the first halting time. For g gates, o output bits and M = n + g,
`compiled_time_le` bounds it by `2n + g(6M+3) + o(2M+2) + 1`.
A clock of t steps gives exactly 4t control states. The space certificate
uses the general t+1 upper bound for one tape.

For example, [the regression](../tests/FixedCircuits.lean) adds two 128-bit
integers, verifies all 129 result bits and checks the 1,148 NAND writes
and 5,209,787 machine steps. The same circuit can be scored without building
the list of tape instructions.

### Machine to circuit

[Simulation](../SigabaNeoStd/Circuit/Bridge/ToCircuit.lean) unrolls the
declared clock T. Boolean registers record the control state, head positions,
work cells within distance T, and output bits. A step tests the symbols under
the heads, computes enabled transitions once and routes the results to the
registers. Halted configurations retain their outputs.

`Machine.compiled_work` gives the exact gate count `T * m.stepWork`.
[The size proof](../SigabaNeoStd/Circuit/Bridge/Size.lean) bounds the gates
per step by an explicit polynomial in the interface lengths, T, the number k
of work tapes and the dense transition table size. With S states, the table
has `S * 3^(k+1)` rows, one for each state and combination of visible head
symbols. This factor can grow exponentially in the number of tapes. It is
independent of the input bits and the coin string. The general construction
is noncomputable in Lean because the machine supplies a finiteness proof and
a deterministic transition relation.

These are fixed-interface results. A family still needs a uniformity argument.
A reduction must prove its own cost inequality.
