import SigabaNeoDSL.Vocab.Requirement
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Primitives and assumptions from their DSL descriptions

* `PrimitiveSpec` is what `sigaba primitive` produces; `PrimitiveSpec.toPrimitive` is the core's
  `Primitive`. The cost is fixed by the algorithm table (docs/DSL.md, §5.1): each algorithm `a`
  counted `k = runs n a` times costs `k · time(a)`, plus its description length once if `k > 0`.
* `AssumptionGame` is what `sigaba assumption` produces: a decision game (both worlds) or a search
  game, at concrete parameters. `AssumptionGame.problem` is the core's `Problem`: the instance is
  the tuple of the words the script sends before its first `receive`; for a search game, a word is
  a solution when the rest of the script, given that word, surely wins.
* `register` makes a registered `Assumption` from a family of games and a strength.
-/

namespace SigabaNeo.DSL

open Cslib

/-- A primitive as described by `sigaba primitive`. -/
structure PrimitiveSpec where
  Alg : Type
  [fintype : Fintype Alg]
  sig : Alg → AlgSig
  /-- The tuple every algorithm receives first, at each index. -/
  given : ℕ → Word
  /-- The number of runs of each algorithm counted in the cost, at each index. -/
  runs : ℕ → Alg → ℕ
  /-- The names of the requirements. -/
  Req : Type
  /-- The requirements, on an implementation family. -/
  req : Req → (ℕ → Impl sig) → Prop

namespace PrimitiveSpec

attribute [instance] PrimitiveSpec.fintype

/-- The cost fixed by the algorithm table. -/
def cost (S : PrimitiveSpec) (n : ℕ) (impl : Impl S.sig) : ℕ :=
  ∑ a, (S.runs n a * (impl.machine a).time +
    if S.runs n a = 0 then 0 else (impl.machine a).descLen)

/-- The core primitive. -/
def toPrimitive (S : PrimitiveSpec) : Primitive where
  encodeParams := S.given
  Alg := S.Alg
  sig := S.sig
  PropIndex := S.Req
  prop := S.req
  cost := S.cost

end PrimitiveSpec

/-! ### Assumptions -/

/-- A hardness assumption at concrete parameters, as described by `sigaba assumption`. -/
inductive AssumptionGame where
  /-- Tell the real world (`true`) from the ideal one. -/
  | decision (g : Bool → Prog Unit)
  /-- Win the game. -/
  | search (g : Prog Bool)

namespace Prog

/-- The script surely wins: every run of it, with every word received being empty, ends in
`done true` or a fault. -/
def SurelyWins : Prog Bool → Prop
  | .done b => b = true
  | .lose => False
  | .fault => True
  | .sample D k => ∀ w ∈ D.support, SurelyWins (k w)
  | .send _ k => SurelyWins k
  | .receive k => SurelyWins (k [])
  | .oracle _ _ k => SurelyWins k
  | .close _ k => SurelyWins k
  | .log _ k => SurelyWins (k [])
  | .require _ k => SurelyWins k

/-- The instance made of the words sent before the first `receive`: the word itself when there is
one, otherwise their tuple. -/
def instanceWord : List Word → Word
  | [w] => w
  | ws => encodeTuple ws

/-- The law of the instance: the words sent before the first `receive` (`instanceWord`). -/
noncomputable def instanceLaw {α : Type} (g : Prog α) : PMF Word :=
  (advance g {}).map fun r => instanceWord r.1

/-- The law of the instance with its solutions: the words that, received at the first `receive`,
make the rest of the script surely win. -/
noncomputable def searchLaw (g : Prog Bool) : PMF (Word × Set Word) :=
  (advance g {}).map fun r => (instanceWord r.1, match r.2.1 with
    | .receive k => {w | SurelyWins (k w)}
    | _ => ∅)

end Prog

/-- The law of the instance in one world of an assumption game (`true`: the real one; a search
game has one world). -/
noncomputable def AssumptionGame.law : AssumptionGame → Bool → PMF Word
  | .decision g, b => (g b).instanceLaw
  | .search g, _ => g.instanceLaw

/-- The law of the instance with its solutions in a search game (no solutions for a decision
game). -/
noncomputable def AssumptionGame.searchLaw : AssumptionGame → PMF (Word × Set Word)
  | .search g => g.searchLaw
  | .decision g => (g true).instanceLaw.map fun w => (w, ∅)

/-- The core problem of an assumption game. -/
noncomputable def AssumptionGame.problem : AssumptionGame → Problem
  | .decision g => .decision (g true).instanceLaw (g false).instanceLaw
  | .search g => .search g.searchLaw

/-- A registered assumption: games indexed by a shape and a size, with a claimed strength. -/
noncomputable def register (Shape : Type) (game : Shape → ℕ → AssumptionGame)
    (strength : Shape → Growth) : Assumption where
  Shape := Shape
  problem θ n := (game θ n).problem
  H := strength

end SigabaNeo.DSL
