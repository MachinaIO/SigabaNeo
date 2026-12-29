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
bin/sigaba statement submission --check \
  --import SigabaNeoStd.Circuit.Examples.FixedSubmission \
  --theorem SigabaNeo.Fixed.Example.demo --write-tex construction.tex --json
bin/sigaba statement submission --check \
  --import SigabaNeoStd.Circuit.Examples.FixedSubmission \
  --theorem SigabaNeo.Fixed.Example.demo --check-tex construction.tex
```

For external projects use the same flags on [sigaba verify](VERIFICATION.md).
Use an independently approved problem snapshot with `--against` to bind the
problem. Check the problem's port types, correctness predicate, challenge
distributions, source assumption, cost factor and budget. The theorem ranges over
all natural indices. The document and JSON specialize the family at the problem's
`preview` index. Their scope is that one instance. Registry submissions use [interactive circuits](CIRCUIT.md) and the assumption ledger.

## Score a different index

```sh
bin/sigaba circuit cost --module SigabaNeoStd.Circuit.Examples.FixedSubmission \
  --submission SigabaNeo.Fixed.Example.demo --kappa 1
```

This reports 37 NAND gates for Mix at index 1. The same `#submission_cost`
command serves the [NanoClimb judge](../experiments/nanoclimb/README.md).
The problem signature fixes the algorithm names. Use a concrete index and
an explicit algorithm order. The optional `gateKinds` metric counts
distinct gate types across all algorithms. It is one if any NAND is used and
zero for wiring and random inputs alone. Naming a subcircuit leaves both metrics
unchanged. Use the verifier for independent replay and final acceptance.

## Execution and exact work

The [trusted grammar](../SigabaNeo/Trusted/Fixed/Circuit.lean) has one logical gate,
two-input NAND. A net is typed wiring, pairing, composition and scans of other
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
outside the Lean kernel. `Subcircuit.Refines` states the future kernel contract on
all inputs and tapes. There is no PTX checker in this change.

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
output distribution. One direction uses a finite-control lookup machine. The
other synthesizes a finite table with NAND equality and selection networks.
Both tables can grow exponentially. These existence theorems give neither a
uniform polynomial-time compiler nor a conversion factor between NAND count
and machine time. A reduction must prove its own cost inequality.
