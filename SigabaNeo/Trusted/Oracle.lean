import SigabaNeo.Trusted.Assumption
import CslibFrontier.Computability.Machines.Turing.MultiTape.Probabilistic.QueryBounds

namespace SigabaNeo

open Cslib

abbrev OracleProgram (ops : ℕ) (α : Type) :=
  ProbOracleComp (fun _ : Fin ops × List Bool => List Bool) α

/-- A challenger prepares its instances using only ordinary sampling and oracle queries. -/
inductive OracleGame (ops : ℕ) where
  | decision (real ideal : OracleProgram ops (List Bool))
  | search (instances : OracleProgram ops (List Bool × Set (List Bool)))

inductive ModelLabel where
  | wellStudied
  | newModel
  deriving Repr, DecidableEq

structure OracleModel (ops : ℕ) where
  State : Type
  initial : PMF State
  handle : Fin ops × List Bool → StateT State PMF (List Bool)
  label : ModelLabel

/-- The attacker inherits the oracle state produced while generating its challenge. -/
private noncomputable def modelAccept {ops} (O : OracleModel ops)
    (p : OracleProgram ops (List Bool)) (A : Machine ops) : ℝ :=
  ((do
    let s ← O.initial
    let (w, s') ← ProbOracleComp.runWith O.handle p s
    let (out, _) ← A.runWith O.handle w s'
    pure out : PMF (List Bool)) [true]).toReal

open Classical in
noncomputable def OracleGame.gain {ops} (g : OracleGame ops) (O : OracleModel ops)
    (A : Machine ops) : ℝ :=
  match g with
  | .decision real ideal => (modelAccept O real A - modelAccept O ideal A) ^ 2
  | .search p =>
    ((do
      let s ← O.initial
      let ((input, solutions), s') ← ProbOracleComp.runWith O.handle p s
      let (out, _) ← A.runWith O.handle input s'
      pure (decide (out ∈ solutions)) : PMF Bool) true).toReal

/-- Interpret each challenge-generation query with its concrete oracle-free machine. -/
private noncomputable def instantiateLaw {ops α} (M : Fin ops → Machine)
    (p : OracleProgram ops α) : PMF α :=
  (ProbOracleComp.runWith (fun q (_ : Unit) => ((M q.1).run q.2).map (·, ())) p ()).map Prod.fst

noncomputable def OracleGame.instantiate {ops} (g : OracleGame ops) (M : Fin ops → Machine) :
    Problem :=
  match g with
  | .decision real ideal => .decision (instantiateLaw M real) (instantiateLaw M ideal)
  | .search p => .search (instantiateLaw M p)

/-- Registration pins both interpretations to one oracle program and requires its model proof. -/
structure ModelClaim (ops : ℕ) where
  Shape : Type
  game : Shape → ℕ → OracleGame ops
  model : Shape → ℕ → OracleModel ops
  implementation : Shape → ℕ → Fin ops → Machine
  strength : Shape → Growth
  modelProof : ∀ θ, HardGame (fun n => (game θ n).gain (model θ n)) (strength θ)

noncomputable def ModelClaim.assumption {ops} (claim : ModelClaim ops) : Assumption where
  Shape := claim.Shape
  problem θ n := (claim.game θ n).instantiate (claim.implementation θ n)
  H := claim.strength

end SigabaNeo
