import PE.Impl.ExpLUT.Prog.DecTimeUni
import PE.Impl.RingBTVW.FamilySetupCost

/-! # The ring VM clock for a fixed program at polynomial ring parameters -/

namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo.Tape SigabaNeo.Tape.RingVM SigabaNeo.Tape.Sym
open SigabaNeo.Tape.Prog.MersenneT SigabaNeo.Tape.Prog.SpecT
open AdvancedEncryption.RingBTVW.Family (PolyEnv)

variable {N K M : ℕ → ℕ}

private theorem instrPoly (hN : PolynomiallyBounded N) (hK : PolynomiallyBounded K)
    (hM : PolynomiallyBounded M) (code : Code) :
    PolynomiallyBounded (fun n => instrTime (M n) (N n) (K n) (fun _ => M n) code) := by
  have pe {f : ℕ → ℕ} (hf : PolynomiallyBounded f) (p : Poly) :
      PolynomiallyBounded (fun n => pEval (ρLd (M n) (N n) (K n) (f n)) p) := by
    have h : PolyEnv (fun n => ρLd (M n) (N n) (K n) (f n)) :=
      .cons hM (.cons hN (.cons hK (.cons hf (.cons (.const 0) (.cons (.const 0) (.cons (.const 0) .nil))))))
    exact h.eval p
  cases code <;> simp only [instrTime, binTime, tmTime, unTime, max_self] <;>
    fun_prop (disch := first | apply pe <;> fun_prop | assumption)

theorem polynomial_ring_vm (hN : PolynomiallyBounded N) (hK : PolynomiallyBounded K)
    (hM : PolynomiallyBounded M) (hNK : ∀ n, N n*K n ≤ M n) (hn : ∀ n, N n ≤ M n)
    (hk : ∀ n, K n ≤ M n) (code : Code) :
    PolynomiallyBounded (fun n => vmTime (M n) (N n) (K n) (fun _ => M n)
      (instrTime (M n) (N n) (K n) (fun _ => M n)) code) := by
  have hs : PolynomiallyBounded (fun n => supB (encB (M n) (N n) (K n) (fun _ => M n))) :=
    .mono_of_le hM fun n => (Flow.supB_encB_le _ _ _ _ _ (hNK n) (hk n) (hn n) (fun _ => le_rfl)).trans (by simp)
  induction code <;> simp only [vmTime] <;> first | exact instrPoly hN hK hM _ | fun_prop

end AdvancedEncryption.ExpLUT.Asymptotic
