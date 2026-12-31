import SigabaNeoDSL.Vocab.Claim
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Primitives and assumptions from their DSL descriptions

* `PrimitiveSpec` is what `sigaba primitive` produces once a problem has fixed its slots;
  `PrimitiveSpec.toPrimitive` is the core's `Primitive`. There is no cost: each submission claims
  the cost of each algorithm (docs/DSL.md, §9.2).
* `AssumptionGame` is what `sigaba assumption` produces: a decision game (a distinguishing game,
  `Bool → Prog Unit`) or a search game (an event game), at concrete parameters.
  `AssumptionGame.problem` is the core's `Problem`: the instance is the tuple of the words the
  script sends before its first `receive`; for a search game, a word is a solution when the rest of
  the script, given that word, surely returns `true`.
* `register` makes a registered `Assumption` from a family of games and a strength.
-/

namespace SigabaNeo.DSL

open Cslib

/-- A primitive as described by `sigaba primitive`, with the slots fixed by a problem. -/
structure PrimitiveSpec where
  Alg : Type
  [fintype : Fintype Alg]
  sig : Alg → AlgSig
  /-- The tuple every algorithm receives first, at each index. -/
  given : ℕ → Bits
  /-- The names of the requirements. -/
  Req : Type
  /-- The oracles submissions may use. -/
  oracles : List Oracle
  /-- The requirements, on an implementation using the oracle `O` with a family of
  implementations of `O`. -/
  req : Req → (O : Oracle) → (ℕ → Impl sig O.ops) → (ℕ → OracleImpl O.ops) → Prop
  /-- The vocabulary version (docs/CIRCUIT.md). -/
  vocabulary : ℕ := 1

namespace PrimitiveSpec

attribute [instance] PrimitiveSpec.fintype

/-- The core primitive. -/
def toPrimitive (S : PrimitiveSpec) : Primitive where
  encodeParams := S.given
  Alg := S.Alg
  sig := S.sig
  PropIndex := S.Req
  oracles := S.oracles
  prop := S.req
  vocabulary := S.vocabulary

end PrimitiveSpec

/-! ### Assumptions -/

/-- A hardness assumption at concrete parameters, as described by `sigaba assumption`. -/
inductive AssumptionGame where
  /-- A distinguishing game: tell `g true` from `g false`. -/
  | decision (g : Bool → Prog Unit)
  /-- An event game: make the event hold. -/
  | search (g : Prog Bool)

namespace Prog

/-- The script surely returns `true`: every run of it, with every word received being empty, ends
in `done true` or a fault. -/
def SurelyTrue : Prog Bool → Prop
  | .done b => b = true
  | .lose => False
  | .ignore => False
  | .fault => True
  | .sample D k => ∀ w ∈ D.support, SurelyTrue (k w)
  | .send _ k => SurelyTrue k
  | .receive k => SurelyTrue (k [])
  | .oracle _ _ k => SurelyTrue k
  | .close _ k => SurelyTrue k
  | .log _ k => SurelyTrue (k [])
  | .require _ k => SurelyTrue k
  -- An assumption declares no oracle and uses none, so a query is answered with the empty word.
  | .query _ _ k => SurelyTrue (k [])
  | .newVar _ k => SurelyTrue k
  | .getVar _ k => SurelyTrue (k [])
  | .setVar _ _ k => SurelyTrue k
  | .call _ k => SurelyTrue (k [])

/-- The law of the instance: the words sent before the first `receive` (`instanceWord`). -/
noncomputable def instanceLaw {α : Type} (g : Prog α) : PMF Bits :=
  (advance g {}).map fun r => instanceWord r.1

/-- The law of the instance with its solutions: the words that, received at the first `receive`,
make the rest of the script surely return `true`. -/
noncomputable def searchLaw (g : Prog Bool) : PMF (Bits × Set Bits) :=
  (advance g {}).map fun r => (instanceWord r.1, match r.2.1 with
    | .receive k => {w | SurelyTrue (k w)}
    | _ => ∅)

end Prog

/-- The law of the instance of an assumption game on the argument `b` (a search game has one). -/
noncomputable def AssumptionGame.law : AssumptionGame → Bool → PMF Bits
  | .decision g, b => (g b).instanceLaw
  | .search g, _ => g.instanceLaw

/-- The law of the instance with its solutions in a search game (no solutions for a decision
game). -/
noncomputable def AssumptionGame.searchLaw : AssumptionGame → PMF (Bits × Set Bits)
  | .search g => g.searchLaw
  | .decision g => (g true).instanceLaw.map fun w => (w, ∅)

/-- The core problem of an assumption game. -/
noncomputable def AssumptionGame.problem : AssumptionGame → Problem
  | .decision g => .decision (g true).instanceLaw (g false).instanceLaw
  | .search g => .search g.searchLaw

/-- A registered assumption: games indexed by a shape and a size, with a claimed strength. -/
noncomputable def register (Shape : Type) (game : Shape → ℕ → AssumptionGame)
    (strength : Shape → Size .bound) : Assumption where
  Shape := Shape
  problem θ n := (game θ n).problem
  H := strength

/-- Regime-indexed assumption shapes whose authoritative attack-derived strength is governed
externally by `AssumptionLedger`, allowing `sigaba problem` to omit an inline `strength` clause. -/
class LedgerManaged (Shape : Type) where
  envelope : Shape → Size .bound

instance [LedgerManaged Shape] (P : Shape → Prop) : LedgerManaged (Subtype P) where
  envelope x := LedgerManaged.envelope x.val

/-- Canonical regime family for a single-slot assumption's parameter type `Params`: each
`r : Regime` determines the concrete parameters `params r κ : Params` as a function of the
security parameter `κ`, while `AssumptionLedger` governs its strength. -/
class HasRegime (Params : Type) where
  Regime : Type
  params : Regime → ℕ → Params
  [managed : LedgerManaged Regime]

/-- Register a single-slot `HasRegime` assumption allowing any regime `r : inst.Regime`. -/
noncomputable def registerRegime {Params : Type} [inst : HasRegime Params]
    (game : Params → AssumptionGame) : Assumption :=
  register inst.Regime (fun r κ => game (inst.params r κ))
    (@LedgerManaged.envelope inst.Regime inst.managed)

/-- Register a single-slot `HasRegime` assumption restricted to regimes satisfying `pred`. -/
noncomputable def registerRegimeWhere {Params : Type} [inst : HasRegime Params]
    (game : Params → AssumptionGame) (pred : inst.Regime → Prop) : Assumption :=
  register { r : inst.Regime // pred r } (fun r κ => game (inst.params r.val κ))
    (fun r => @LedgerManaged.envelope inst.Regime inst.managed r.val)

/-- Register a single-slot `HasRegime` assumption pinned to a single fixed regime `r₀`. -/
noncomputable def registerFixedRegime {Params : Type} [inst : HasRegime Params]
    (game : Params → AssumptionGame) (r₀ : inst.Regime) : Assumption :=
  register { r : inst.Regime // r = r₀ } (fun r κ => game (inst.params r.val κ))
    (fun r => @LedgerManaged.envelope inst.Regime inst.managed r.val)

end SigabaNeo.DSL
