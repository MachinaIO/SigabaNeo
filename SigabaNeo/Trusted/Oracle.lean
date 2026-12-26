import SigabaNeo.Trusted.Program

/-!
# Oracles

An oracle (docs/DSL.md, §7) is an idealized object that submissions may use, such as a
random oracle. It has algorithms, public ones (callable by every party) and private ones (callable
only by existentially quantified programs, such as simulators); a cost for each call; and
properties. Its properties are **not proved: they hold by definition**. A requirement of a
submission that uses an oracle must hold for every implementation of the oracle that satisfies its
properties.

* `OracleImpl ops`: an implementation of an oracle with `ops` algorithms. It answers each query
  (an algorithm and an input word) with a law that may depend on every earlier query and answer,
  oldest first. Every stateful implementation (a state type, an initial law and a stateful answer
  for each algorithm) is of this form: answer with the law of the next answer given the queries and
  answers so far. An implementation need not be a program or efficient.
* `Oracle`: the algorithms (`ops` of them, `isPublic` saying which are public), the cost `cost κ i x`
  of one call of algorithm `i` on input `x` at index `κ`, and the properties `Holds I` of a family
  `I` of implementations, one at each index `κ`.
* `Oracle.join os`: the oracles `os` used together, their algorithms numbered one after another.
  A family of implementations of the join satisfies its properties when, at every index, it is the
  product of independent implementations of the `os`, whose families each satisfy their own
  properties.
-/

namespace SigabaNeo

open Cslib

/-- An implementation of an oracle with `ops` algorithms: the law of the answer to a query, given
the earlier queries (algorithm and input) with their answers, oldest first. -/
def OracleImpl (ops : ℕ) : Type :=
  List (Fin ops × List Bool × List Bool) → Fin ops × List Bool → PMF (List Bool)

/-- An oracle: algorithms, public or private, a cost for each call, and properties that its
implementations satisfy by definition. -/
structure Oracle where
  /-- The number of algorithms. -/
  ops : ℕ
  /-- The public algorithms; the others are private (callable only by existentially quantified
  machines). -/
  isPublic : Fin ops → Bool
  /-- Whether the adversary may query public algorithms directly on oracle channels.
  Set to `false` when a primitive's game mediates adversary oracle queries. -/
  advDirect : Fin ops → Bool := isPublic
  /-- The cost of one call of an algorithm on an input word, at each index. -/
  cost : ℕ → Fin ops → List Bool → ℕ
  /-- The properties of a family of implementations, one at each index. -/
  Holds : (ℕ → OracleImpl ops) → Prop

namespace OracleImpl

variable {a b : ℕ}

/-- The entries of a history of `a + b` algorithms that belong to the first `a`. -/
def leftPart : List (Fin (a + b) × List Bool × List Bool) → List (Fin a × List Bool × List Bool) :=
  List.filterMap fun e => Fin.addCases (motive := fun _ => Option (Fin a × List Bool × List Bool))
    (fun i => some (i, e.2)) (fun _ => none) e.1

/-- The entries of a history of `a + b` algorithms that belong to the last `b`. -/
def rightPart : List (Fin (a + b) × List Bool × List Bool) → List (Fin b × List Bool × List Bool) :=
  List.filterMap fun e => Fin.addCases (motive := fun _ => Option (Fin b × List Bool × List Bool))
    (fun _ => none) (fun j => some (j, e.2)) e.1

/-- Two implementations side by side, independent: the first answers the first `a` algorithms
from its own history, the second the last `b` from its own. -/
def append (I : OracleImpl a) (J : OracleImpl b) : OracleImpl (a + b) := fun h q =>
  Fin.addCases (motive := fun _ => PMF (List Bool))
    (fun i => I (leftPart h) (i, q.2)) (fun j => J (rightPart h) (j, q.2)) q.1

end OracleImpl

namespace Oracle

/-- No oracle. -/
def none : Oracle where
  ops := 0
  isPublic := Fin.elim0
  advDirect := Fin.elim0
  cost _ := Fin.elim0
  Holds _ := True

/-- Two oracles used together; the algorithms of `o` come first. -/
def append (o p : Oracle) : Oracle where
  ops := o.ops + p.ops
  isPublic := Fin.addCases o.isPublic p.isPublic
  advDirect := Fin.addCases o.advDirect p.advDirect
  cost κ := Fin.addCases (o.cost κ) (p.cost κ)
  Holds I := ∃ J K, o.Holds J ∧ p.Holds K ∧ I = fun κ => (J κ).append (K κ)

/-- Whether channel index `i` is a public algorithm of `o`. -/
def isPublicOp (o : Oracle) (i : ℕ) : Bool :=
  if h : i < o.ops then o.isPublic ⟨i, h⟩ else false

/-- The oracles of a list used together, their algorithms numbered one after another. -/
def join : List Oracle → Oracle
  | [] => none
  | o :: os => o.append (join os)

/-- The cost of a query of a machine that has one channel per algorithm of `o`. -/
def queryCost (o : Oracle) (κ : ℕ) (q : Fin o.ops × List Bool) : ℕ := o.cost κ q.1 q.2

end Oracle

end SigabaNeo
