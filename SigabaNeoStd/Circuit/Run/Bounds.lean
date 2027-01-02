import SigabaNeoStd.Circuit.Basic
import Lean
import Mathlib.Tactic

/-! # Arithmetic for loop indices and buffer bounds -/

namespace SigabaNeo.Circuit.Run

open SigabaNeo (Size)

@[simp] theorem size_eval_lit (κ : ℕ) (env : String → ℕ) (n : ℕ) :
    Size.eval κ env (no_index (OfNat.ofNat n : Size)) = n := rfl

/-- `Option.getD_some`, not as a definitional lemma: `simp` then rewrites with a proof instead of
a definitional unfolding, which would unfold the sizes `envG S κ x` in the kernel. -/
theorem getD_some_sf {α : Type} (a b : α) : (some a).getD b = a := Option.getD_some.trans (Eq.refl a)

theorem pow_hint {t B j : ℕ} (ht : t < B) (hj : j < 2 ^ t) : 2 ^ t + j < 2 ^ B := by
  have h1 : 2 ^ (t + 1) ≤ 2 ^ B := Nat.pow_le_pow_right (by norm_num) ht
  rw [Nat.pow_succ] at h1
  omega

/-- The powers `2 ^ x` in an expression. -/
def powsIn : Lean.Expr → List Lean.Expr
  | e@(.app f a) =>
    if e.isAppOfArity ``HPow.hPow 6 then e :: powsIn a else powsIn f ++ powsIn a
  | .mdata _ b => powsIn b
  | _ => []

open Lean Meta Elab Tactic in
/-- For hypotheses `j < 2 ^ t` and `t < B`, add `2 ^ t + j < 2 ^ B`; for every other power
`2 ^ x` of the goal that bounds no hypothesis, add `0 < 2 ^ x`. -/
elab "sf_pow" : tactic => withMainContext do
  let lctx ← getLCtx
  let hyps := lctx.foldl (init := #[]) fun acc d => if d.isImplementationDetail then acc else acc.push d
  let mut bounds : Array Lean.Expr := #[]
  for hj in hyps do
    let ty ← instantiateMVars hj.type
    let some (_, _, _, p) := ty.app4? ``LT.lt | continue
    bounds := bounds.push p
    unless p.isAppOfArity ``HPow.hPow 6 do continue
    let tExp := p.appArg!
    for ht in hyps do
      let ty2 ← instantiateMVars ht.type
      let some (_, _, t', b') := ty2.app4? ``LT.lt | continue
      if ← isDefEq t' tExp then
        let pf ← mkAppM ``pow_hint #[ht.toExpr, hj.toExpr]
        let pty ← inferType pf
        bounds := bounds.push (← mkAppM ``HPow.hPow #[mkNatLit 2, b'])
        liftMetaTactic fun g => do
          let (_, g') ← (← g.assert `hpow pty pf).intro1
          return [g']
  let goal ← instantiateMVars (← getMainTarget)
  for p in powsIn goal do
    let mut covered := false
    for b in bounds do
      if ← isDefEq b p then covered := true
    unless covered do
      bounds := bounds.push p
      let pf ← mkAppM ``Nat.two_pow_pos #[p.appArg!]
      let pty ← inferType pf
      liftMetaTactic fun g => do
        let (_, g') ← (← g.assert `hpos pty pf).intro1
        return [g']

open Lean Meta Elab Tactic in
/-- Replace the bound `b` of each hypothesis `a < b` by `a + r + 1` everywhere. -/
elab "sf_subst" : tactic => do
  for _ in [0:12] do
    let found ← withMainContext do
      let lctx ← getLCtx
      let mut res : Option LocalDecl := none
      for d in lctx do
        if d.isImplementationDetail then continue
        let ty ← instantiateMVars d.type
        if let some (α, _, _, _) := ty.app4? ``LT.lt then
          if α.isConstOf ``Nat then
            res := some d
            break
      return res
    let some d := found | return
    withMainContext do
      let h ← Term.exprToSyntax d.toExpr
      evalTactic (← `(tactic| obtain ⟨_r, hr⟩ := Nat.exists_eq_add_of_lt $h))
    withMainContext do
      let lctx ← getLCtx
      let some d' := lctx.find? d.fvarId | pure ()
      liftMetaTactic fun g => do return [← g.clear d'.fvarId]
    evalTactic (← `(tactic| try simp only [hr] at *))
    evalTactic (← `(tactic| try clear hr))

end SigabaNeo.Circuit.Run
