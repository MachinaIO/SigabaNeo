import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.Oracle
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List
import SigabaNeo.Trusted.Graph.Size

/-!
# IRs and their implementations

An IR is the unit of computation that an implementation graph calls (`docs/GRAPH.md`). A
submission defines IRs freely and needs no approval for them.

**An IR** (`IR`) is a function: its size parameters, its ports (the number of elements and the bit
width of each, as size expressions in the parameters), the number of uniform random bits it uses,
a precondition `require` and its meaning `meaning`, both arbitrary Lean functions. The meaning
maps the parameters, the inputs and the random bits to the outputs; the law of the IR is the image
of the uniform random bits (`IR.law`). Randomness is therefore always a fixed number of uniform
bits: processing with a random number of rounds, such as rejection sampling, is written as an
`until` node of the graph.

**An implementation** (`Impl ir`) is one machine for all parameters together with its proofs, in
one structure: there is no implementation without its proofs. It has a label, a cost (a size
expression in the parameters), a multi-tape machine without clock and without oracle channels,
and the exact number of steps as a function of the parameters, and it proves that on every input
satisfying the precondition

* the machine halts after exactly `steps ps` steps on every coin sequence, and not before
  (`halts`): the number of steps does not depend on the values of the inputs;
* the machine has a tape for every parameter and port, and every output has exactly its declared
  element count and fits its declared width (`shaped`),
* the law of its output is the law of the meaning (`correct`),
* `steps` is `Θ(cost)`, both bounds (`tight`).

An IR may have any number of implementations, told apart by their labels; a `call` node of the
graph chooses one.

**Tapes.** The machine starts with one word per work tape and an empty input tape: the
parameters in binary on the first tapes, then one word per input port, its elements in fixed
width; every other tape is blank. The parameter tapes are inputs only: their final contents
and heads are free, so a machine need not read or erase a parameter it does not use. It ends with
one such word per output port on the tapes after the parameter tapes, every other tape after them
blank, and the heads of those tapes back at the start (`IRMachine.outView`). Numbers are
big-endian (most significant bit first), the order of the tape language's carry primitives. Words
on separate tapes keep the cost of reading the inputs linear, as in the compiled graph, where
buffers are tapes.
-/

namespace SigabaNeo.Graph

open Cslib Turing

/-- A port: `count` elements of `width` bits each. -/
structure Port where
  name : String
  count : Size := 1
  width : Size
  deriving Repr, Inhabited, BEq

/-- An IR. Inputs and outputs are given port by port, each as the list of its elements. -/
structure IR where
  name : String
  /-- Size parameters; never `κ`. -/
  params : List String
  inputs : List Port
  outputs : List Port
  /-- The number of uniform random bits, in the parameters. -/
  rand : Size := 0
  /-- The precondition on the parameters and the inputs. -/
  require : List ℕ → List (List ℕ) → Bool := fun _ _ => true
  /-- The outputs from the parameters, the inputs and `rand` uniform random bits. -/
  meaning : List ℕ → List (List ℕ) → List Bool → List (List ℕ)

namespace IR

variable (ir : IR)

/-- The parameters bound to values. -/
def env (ps : List ℕ) : String → ℕ :=
  fun x => ((ir.params.zip ps).lookup x).getD 0

def randAt (ps : List ℕ) : ℕ := ir.rand.eval 0 (ir.env ps)

/-- Values of the right shape for a list of ports. -/
def Shaped (ps : List ℕ) (ports : List Port) (xs : List (List ℕ)) : Prop :=
  xs.length = ports.length ∧
  ∀ p ∈ ports.zip xs, p.2.length = p.1.count.eval 0 (ir.env ps) ∧
    ∀ x ∈ p.2, x < 2 ^ p.1.width.eval 0 (ir.env ps)

/-- The inputs on which an implementation must be correct: the right shape, and the
precondition. -/
def Admissible (ps : List ℕ) (xs : List (List ℕ)) : Prop :=
  ps.length = ir.params.length ∧ ir.Shaped ps ir.inputs xs ∧ ir.require ps xs = true

/-- Parameters keep their tapes. Output ports may reuse the input tapes. -/
def requiredTapes : ℕ := ir.params.length + max ir.inputs.length ir.outputs.length

/-- Encoding an output must lose neither elements nor high bits. -/
def OutputsShaped : Prop :=
  ∀ ps xs, ir.Admissible ps xs → ∀ cs : List Bool, cs.length = ir.randAt ps →
    ir.Shaped ps ir.outputs (ir.meaning ps xs cs)

/-- `x` in `w` bits, most significant first. -/
def bitsBE (w x : ℕ) : List Bool := ((List.range w).map x.testBit).reverse

/-- The words of a list of ports. -/
def words (ps : List ℕ) (ports : List Port) (xs : List (List ℕ)) : List (List Bool) :=
  (ports.zip xs).map fun (p, x) => x.flatMap (bitsBE (p.width.eval 0 (ir.env ps)))

/-- The words on the tapes at the start. -/
def inputStore (k : ℕ) (ps : List ℕ) (xs : List (List ℕ)) : Fin k → List Bool :=
  fun i => (ps.map (fun p => bitsBE (Nat.size p) p) ++ ir.words ps ir.inputs xs).getD i.val []

/-- The words on the tapes at the end: one per output port after the parameter tapes, whose
words (here blank) are not constrained (`IRMachine.outView`). -/
def outputStore (k : ℕ) (ps : List ℕ) (ys : List (List ℕ)) : Fin k → List Bool :=
  fun i => (ps.map (fun _ => []) ++ ir.words ps ir.outputs ys).getD i.val []

/-- The uniform law of the words of `n` bits: `n` fair coins, the first one first. -/
noncomputable def uniformBits : ℕ → PMF (List Bool)
  | 0 => PMF.pure []
  | n + 1 => (ProbComp.eval (ProbComp.uniform Bool)).bind fun b => (uniformBits n).map (b :: ·)

/-- The law of the outputs. -/
noncomputable def law (ps : List ℕ) (xs : List (List ℕ)) : PMF (List (List ℕ)) :=
  (uniformBits (ir.randAt ps)).map (ir.meaning ps xs)

end IR

/-- A machine for an IR: a multi-tape machine with fair coins, no oracle channel and no clock. -/
structure IRMachine where
  tapes : ℕ
  states : ℕ
  machine : MultiTapePTM tapes Bool (Fin states) (Fin 0)

namespace IRMachine

variable (A : IRMachine)

/-- Bits of one entry of the canonical transition table of a machine with `k` work tapes and `s`
states and no oracle channel: the input head move (2 bits), for each work tape an optional write
of an optional symbol and a move (4 bits), an optional output symbol (2 bits), and the successor
state or halt (`Nat.size s` bits). -/
def entryBits (k s : ℕ) : ℕ := 4 + 4 * k + Nat.size s

/-- The length of the canonical fixed-width encoding of the transition table: one entry for each
state, symbol under the input head (3 values), symbols under the work heads (`3^k`) and coin value
(2). An attacker pays for it, so that a hard-wired table is not free. -/
def descLen : ℕ := 6 * A.states * 3 ^ A.tapes * entryBits A.tapes A.states

/-- The law of the tapes after `t` steps from the words `ws`, over fair coins. -/
noncomputable def configs (t : ℕ) (ws : Fin A.tapes → List Bool) :
    PMF (Cfg A.tapes Bool (Fin A.states) []) :=
  (ProbComp.eval (A.machine.runConfigFrom (ProbComp.uniform Bool) (fun o => o.elim0) t
    { tapes := wordsCfg [] (some A.machine.initial) ws [] })).map (·.tapes)

/-- From the words `ws`, on every coin sequence, the machine has halted after `t` steps and has
not halted before. -/
def HaltsExactly (ws : Fin A.tapes → List Bool) (t : ℕ) : Prop :=
  (∀ c ∈ (A.configs t ws).support, c.state = none) ∧
  ∀ s < t, ∀ c ∈ (A.configs s ws).support, c.state ≠ none

/-- What the end of a run fixes, with `p` parameter tapes: the state, the input head, the output,
and the contents and head of every tape from the `p`-th on. The parameter tapes are free. -/
def outView (p : ℕ) (c : Cfg A.tapes Bool (Fin A.states) []) :=
  (c.state, c.inputPos, c.output,
    fun i : Fin A.tapes => if p ≤ i.val then some (c.workTapes i, c.workTapePos i) else none)

end IRMachine

/-- `A` implements `ir` in exactly `steps ps` steps: on every admissible input it halts after
exactly `steps ps` steps on every coin sequence and not before (`halts`), with the outputs on its
tapes after the parameter tapes, with the law of the meaning, and nothing else there
(`correct`). -/
structure IRMachine.Implements (A : IRMachine) (ir : IR) (steps : List ℕ → ℕ) : Prop where
  halts : ∀ ps xs, ir.Admissible ps xs →
    A.HaltsExactly (ir.inputStore A.tapes ps xs) (steps ps)
  correct : ∀ ps xs, ir.Admissible ps xs →
    (A.configs (steps ps) (ir.inputStore A.tapes ps xs)).map (A.outView ps.length) =
      (ir.law ps xs).map fun ys =>
        A.outView ps.length (wordsCfg [] none (ir.outputStore A.tapes ps ys) [])

/-- An implementation of an IR: the exact number of steps, a bound on the description length of
the machine, the machine and its proofs. The machine
is the explicit witness of `machine`: machines compiled by cslib-frontier are not computable, and
keeping the machine in the proof lets graphs and reports be evaluated. -/
structure Impl (ir : IR) where
  /-- Tells the implementations of one IR apart. -/
  label : String
  /-- The order of the number of steps, in the parameters. -/
  cost : Size
  /-- The exact number of steps, from the parameters. -/
  steps : List ℕ → ℕ
  /-- A bound on the description length of the machine. -/
  size : ℕ
  machine : ∃ A : IRMachine, A.Implements ir steps ∧ ir.requiredTapes ≤ A.tapes ∧ A.descLen ≤ size
  shaped : ir.OutputsShaped
  tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = ir.params.length →
    steps ps ≤ C * (cost.eval 0 (ir.env ps) + 1) ∧ cost.eval 0 (ir.env ps) ≤ C * steps ps

namespace Impl

variable {ir : IR} (m : Impl ir)

def costAt (ps : List ℕ) : ℕ := m.cost.eval 0 (ir.env ps)

end Impl

end SigabaNeo.Graph
