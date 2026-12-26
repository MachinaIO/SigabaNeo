import SigabaNeoDSL.Tests.Examples
import SigabaNeoStd.Graph.Examples.PolyMul
import SigabaNeo.Standings

/-! Regression checks for the complete DSL target with graph submissions. -/

namespace SigabaNeo.Tests.Submission
open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

-- A setting of type `ℕ → Type` takes the whole schedule. Type slots under `types`
-- still take an expression indexed by `κ`.
sigaba primitive Sized where
  slots
    tag : ℕ
    payload : ℕ → Type
  given (unary tag)
  algorithms
    Echo () → (word : Bits)
  requirement Good := Nonempty (payload tag)

sigaba assumption NoSettings where
  decision (real : Bool) :=
    send real

sigaba assumption ItsAlias where
  alias NoSettings

sigaba oracle EchoOracle where
  public algorithms
    Copy (x : Bits) → (answer : Bits)
  cost
    Copy := 0

sigaba problem SizedProblem : Sized where
  payload := fun n => Fin (n+1)
  tag := 2
  implementation := ?
  assumptions
    First := NoSettings
      strength growth(2 ^ κ)
    Second := ItsAlias
      strength growth(2 ^ κ)
  oracles
    FirstOracle := EchoOracle
    Configured := RandomOracle
      ℓ := fun _ => 32
    LastOracle := EchoOracle

example : SizedProblem.oracles.length = 3 := rfl
example : (SizedProblem.assumptions 1).H () = growth(2 ^ κ) := rfl

sigaba problem Fast : Example where
  Msg := Bool
  implementation := ?

/-- A submission is a graph; it declares no cost. -/
sigaba submission Immediate : Fast where
  implementation := idleGraph
  Simple assumes nothing
  Other assumes nothing
  proof
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

example : Submission.Goal Fast Fast.assumptions Immediate.data := Immediate
example : Immediate.data.Valid (Registry.initial Fast.assumptions) := Immediate.2
example : Immediate.data.graph = idleGraph := rfl
-- Algorithm `Echo` runs the algorithm of the same name in the graph.
example (κ : ℕ) : Immediate.data.program κ .Echo = ⟨idleGraph, "Echo", κ⟩ := rfl

/-! ### Graph scores order submissions -/

sigaba primitive Product where
  given (unary κ)
  algorithms
    Mul () → (c : Bits)
  requirement Trivial := True

sigaba problem AnyProduct : Product where
  implementation := ?

open SigabaNeo.Graph.Examples.PolyMul

-- The DSL checks the full dependency closure of word implementations in both graphs.
-- The test problem has a trivial requirement and exercises only admission and ranking.
sigaba submission Schoolbook : AnyProduct where
  implementation := schoolbook
  Trivial assumes nothing
  proof
    Trivial := fun _ _ _ _ _ => trivial

sigaba submission Transform : AnyProduct where
  implementation := ntt
  Trivial assumes nothing
  proof
    Trivial := fun _ _ _ _ _ => trivial

example : Transform.data.score < Schoolbook.data.score := by decide +kernel

-- The deterministic algorithm `Mul` calls no randomized IR.
example : Transform.data.Deterministic := Transform.1.2.choose

end SigabaNeo.Tests.Submission
