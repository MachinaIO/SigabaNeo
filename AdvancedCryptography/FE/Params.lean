import SigabaNeoDSL

/-! Independent limits on functional key requests before and after the challenge. -/

namespace SigabaNeo.Primitives.FE

open SigabaNeo.DSL

/-- The problem fixes one policy for each phase of the indistinguishability game. -/
inductive QueryBound where
  /-- Forbid all key requests in this phase. -/
  | zero
  /-- Supply the scheme with the limit in unary and enforce it in the game. -/
  | apriori (q : ℕ → ℕ)
  /-- Enforce a growth bound in the game without supplying it to the scheme. -/
  | growth (t : Size .bound)

namespace QueryBound

/-- A fixed, publicly supplied collusion bound. -/
def aprioriConst (n : ℕ) : QueryBound := .apriori fun _ ↦ n

/-- The number supplied to the algorithms and counted in the polynomial overhead. -/
def aprioriCount (bound : QueryBound) (κ : ℕ) : ℕ :=
  match bound with
  | .apriori q => q κ
  | _ => 0

/-- May the adversary make another request after `count` requests in this phase?
The integer comparison with the real bound implements its floor at zero slack. -/
def Allows (bound : QueryBound) (κ count : ℕ) : Prop :=
  match bound with
  | .zero => False
  | .apriori q => count < q κ
  | .growth t => ((count + 1 : ℕ) : ℝ) ≤ t.bound 0 κ

end QueryBound

/-- The three framed unary words passed to every FE algorithm, in declaration order. -/
def paramsWord (pre post : QueryBound) (κ : ℕ) : Bits :=
  encodeTuple [bits (unary κ), bits (unary (pre.aprioriCount κ)),
    bits (unary (post.aprioriCount κ))]

end SigabaNeo.Primitives.FE
