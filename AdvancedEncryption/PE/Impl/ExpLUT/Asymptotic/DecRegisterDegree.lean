import PE.Impl.ExpLUT.Asymptotic.VMTime
import SigabaNeoStd.Machines.Prog.WeightedPolynomial

/-! Polynomial clock accounting for the Mersenne register machine in the ExpLUT parameter family. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Sym SigabaNeo.Tape.RingVM
open SigabaNeo.Tape.Prog.MersenneT SigabaNeo.Tape.Prog.SpecT

private def ringOpDegree (t : ℕ) (w : Poly) :=
  max 9 (6 + pDegree [6,2,1,t,0,0,0] w)

private def leafGrade (g : Fin 200 → ℕ) : Code → ℕ
  | .add .. | .sub .. => 9
  | .mul .. => ringOpDegree 0 wMulRM
  | .canon .. => ringOpDegree 0 wCanon
  | .neg .. => ringOpDegree 0 wNotM
  | .digit _ _ t => ringOpDegree (g t) wDigitM
  | .rotB _ _ t => ringOpDegree (g t) wRotB
  | .aut _ _ t => ringOpDegree (g t) wAut
  | .rhoJ _ _ t => ringOpDegree (g t) wRhoJ
  | .mv _ _ t | .drop _ t => 6 + g t
  | _ => 6

def clockGrade (g : Fin 200 → ℕ) : Code → ℕ
  | .rep t b => g t + clockGrade g b
  | .seq p q | .ifb _ p q => max (clockGrade g p) (clockGrade g q)
  | c => leafGrade g c

private theorem grade_min (g) (c : Code) : 6 ≤ clockGrade g c := by
  induction c <;> simp_all [clockGrade,leafGrade,ringOpDegree] <;> omega

variable {M N K : ℕ → ℕ} {R : ℕ → Fin 200 → ℕ} {g : Fin 200 → ℕ}
theorem instruction_degree (hm : PolyCost M 6) (hn : PolyCost N 2) (hk : PolyCost K 1)
    (hr : ∀ i, PolyCost (fun n => R n i) (g i)) (hg : ∀ i, g i ≤ 6) (c : Code) :
    PolyCost (fun n => instrTime (M n) (N n) (K n) (R n) c) (leafGrade g c) := by
  have pe {f : ℕ → ℕ} {t : ℕ} (hf : PolyCost f t) (p : Poly) :
      PolyCost (fun n => pEval (ρLd (M n) (N n) (K n) (f n)) p)
        (pDegree [6,2,1,t,0,0,0] p) :=
    (Degrees.cons hm (.cons hn (.cons hk (.cons hf
      (.cons (.const 0) (.cons (.const 0) (.cons (.const 0) .nil))))))).polyCost p
  have z := PolyCost.const 0
  cases c <;> simp only [instrTime, binTime, unTime, tmTime,leafGrade,ringOpDegree]
  all_goals apply PolyCost.weaken
  all_goals first | decide +kernel | repeat' first
    | with_reducible assumption
    | with_reducible apply hr
    | with_reducible apply pe
    | with_reducible exact PolyCost.const _
    | with_reducible apply PolyCost.mul
    | with_reducible apply PolyCost.add
    | with_reducible apply PolyCost.max
  all_goals try (rename_i d a b; have := hg d; have := hg a; have := hg b)
  all_goals try (rename_i d a; have := hg d; have := hg a)
  all_goals try (rename_i d; have := hg d)
  all_goals simp only [Nat.zero_add,Nat.add_zero,Nat.max_zero,Nat.zero_max] <;>
    (try norm_num1) <;> omega

theorem clock_degree (hm : PolyCost M 6) (hn : PolyCost N 2) (hk : PolyCost K 1)
    (hr : ∀ i, PolyCost (fun n => R n i) (g i)) (hg : ∀ i, g i ≤ 6)
    (hs : PolyCost (fun n => supB (encB (M n) (N n) (K n) (R n))) 6) (c : Code) :
    PolyCost (fun n => vmTime (M n) (N n) (K n) (R n)
      (instrTime (M n) (N n) (K n) (R n)) c) (clockGrade g c) := by
  have hi := instruction_degree hm hn hk hr hg
  induction c with
  | rep t c ih =>
    have overhead := ((PolyCost.const 2).mul hs).add (.const 3)
    have hmin := grade_min g c
    have base := (overhead.weaken (show max (0+6) 0 ≤ clockGrade g c by omega)).add ih
    have step := (hr t).mul (base.add (.const 1))
    simpa only [clockGrade, vmTime, Nat.max_self,Nat.max_zero] using step.add (.const 2)
  | seq p q hp hq => exact hp.add hq
  | ifb t p q hp hq =>
    simpa only [clockGrade,vmTime,Nat.max_zero] using (hp.max hq).add (.const 1)
  | _ => apply hi

end AdvancedEncryption.ExpLUT.Asymptotic.DecDegree
