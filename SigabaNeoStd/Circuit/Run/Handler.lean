import SigabaNeoStd.Circuit.RenameRun
import SigabaNeoStd.Circuit.Ops.Words

/-! # Host runs with fair coins, failure and no oracle channels -/

namespace SigabaNeo.Circuit.Run

open SigabaNeo.Circuit.Ops Cslib

/-- The monad of the reduction's run. -/
abbrev NB := OptionT PMF

theorem runB_bind {α β : Type} (x : NB α) (f : α → NB β) :
    (x >>= f).run = x.run.bind fun o => match o with
      | some a => (f a).run
      | none => PMF.pure none := by
  simp only [OptionT.run_bind, Option.elimM]
  show x.run.bind _ = _
  congr 1; funext o; cases o <;> rfl

theorem runB_pure {α : Type} (a : α) : (pure a : NB α).run = PMF.pure (some a) := rfl
theorem runB_failure {α : Type} : (failure : NB α).run = PMF.pure none := rfl
theorem pmf_bind_congr {α β : Type} (p : PMF α) {f g : α → PMF β}
    (h : ∀ a ∈ p.support, f a = g a) : p.bind f = p.bind g := by
  ext x
  simp only [PMF.bind_apply]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ p.support
  · rw [h a ha]
  · rw [PMF.mem_support_iff, not_not] at ha; simp [ha]

theorem get_prefixed' {m : Type → Type} [Monad m] [Alternative m] {p : String} {sW : Store}
    (hW : ∀ e ∈ sW, Fresh p e.1) (sA : Store) (b : String) :
    (Store.get (sW ++ sA.prefixed p) (p ++ b) : m (Array ℕ)) = Store.get sA b := by
  simp only [Store.get, Store.lookup_append_prefixed hW]

theorem readRef_prefixed' {m : Type → Type} [Monad m] [Alternative m] {p : String} {sW : Store}
    (hW : ∀ e ∈ sW, Fresh p e.1) (κ : ℕ) (sA : Store) (env : String → ℕ) (r : Ref) (c : ℕ) :
    (readRef κ (sW ++ sA.prefixed p) env (r.prefixed p) c : m (List ℕ)) = readRef κ sA env r c := by
  unfold readRef
  simp only [Ref.prefixed]
  rw [get_prefixed' hW]
  rfl

/-- The reduction's handler: fair coins, and no oracle (it has no channel). -/
noncomputable def HB : Handler NB where
  coins n := OptionT.lift (ProbComp.eval (Program.coins n))
  oracle _ _ _ := failure

theorem HB_coins_zero : HB.coins 0 = (pure [] : NB (List Bool)) := by
  apply OptionT.ext
  show (OptionT.lift (ProbComp.eval (Program.coins 0))).run = PMF.pure (some [])
  simp [OptionT.run_lift, coins_zero, ProbComp.eval_pure]

end SigabaNeo.Circuit.Run
