import PE.ExpLUT.Practical.IR.WordLimb

/-! Every clear limb arithmetic operation is simulated by the matching PEIR instruction, including the 192-step division. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform
open FixedPoint.Limbs


variable {q r : Q} {x y : FastWords.Q}

theorem sum_value (ok : ¬(x.plus y).bad) :
    ¬x.bad ∧ ¬y.bad ∧ (x.plus y).val = x.val + y.val := by
  rw [show x.val+y.val = signedAdd x.neg y.neg x.mag y.mag from (signedAdd_spec _ _ _ _).symm]
  simp only [FastWords.Q.plus] at ok ⊢
  rw [signedAdd]
  by_cases eq : x.neg = y.neg
  · rw [ite_eq_left eq] at ok
    change ¬(x.bad ∨ y.bad ∨ less (add x.mag y.mag).1 x.mag) at ok
    have hx := (not_or.mp ok).1
    obtain ⟨hy,h⟩ := not_or.mp (not_or.mp ok).2
    have e : sumMag x.mag y.mag = (add x.mag y.mag).1.val := by
      have u := lt_of_not_ge (mt (add_overflow x.mag y.mag).mpr h)
      rw [sumMag,add_spec]
      have v := add_spec x.mag y.mag
      unfold FixedPoint.Limbs.radix at *
      omega
    rw [ite_eq_left eq,ite_eq_left eq,e]
    exact ⟨hx,hy,lift_make _ _ _ ok⟩
  rw [ite_eq_right eq,less_iff] at ok
  rw [ite_eq_right eq,ite_eq_right eq,less_iff]
  by_cases lt : x.mag.val < y.mag.val
  · rw [ite_eq_left lt] at ok
    rw [ite_eq_left lt,ite_eq_right (not_le_of_gt lt)]
    exact ⟨(not_or.mp ok).1,(not_or.mp ok).2,lift_make _ _ _ ok⟩
  rw [ite_eq_right lt] at ok
  rw [ite_eq_right lt,ite_eq_left (le_of_not_gt lt)]
  exact ⟨(not_or.mp ok).1,(not_or.mp ok).2,lift_make _ _ _ ok⟩

theorem Lift.plus (l : Lift q x) (w : Lift r y) :
    Lift (computeQ .plus q r) (x.plus y) := by
  apply lift_checked
  intro ok
  obtain ⟨hx,hy,h⟩ := sum_value ok
  exact ⟨by simp [(l hx).1,(w hy).1],h.trans (by rw [(l hx).2,(w hy).2])⟩

theorem Lift.minus (l : Lift q x) (w : Lift r y) :
    Lift (computeQ .minus q r) (x.minus y) := by
  apply lift_checked
  intro ok
  obtain ⟨hx,hy,h⟩ := sum_value (x:=x) (y:=y.flip) ok
  refine ⟨by simp [(l hx).1,(w hy).1],h.trans ?_⟩
  rw [← (l hx).2,← (w.neg hy).2,(self r).neg (w hy).1,sub_eq_add_neg]

theorem Lift.times (l : Lift q x) (w : Lift r y) :
    Lift (computeQ .times q r) (x.times y) := by
  apply lift_checked
  intro ok
  change ¬(x.bad ∨ y.bad ∨ (middle x.mag y.mag).2) at ok
  have hx := (not_or.mp ok).1
  obtain ⟨hy,h⟩ := not_or.mp (not_or.mp ok).2
  refine ⟨by simp [(l hx).1,(w hy).1],?_⟩
  rw [FastWords.Q.times]
  rw [lift_make _ _ _ ok,middle_signed _ _ _ _ h,(l hx).2,(w hy).2]
  rfl

theorem Lift.over (l : Lift q x) (w : Lift r y) :
    Lift (computeQ .divide q r) (x.over y) := by
  intro ok
  change ¬(x.bad ∨ y.bad ∨ y.mag.val = 0 ∨ (FastWords.division x.mag y.mag).bad) at ok
  have hx := (not_or.mp ok).1
  obtain ⟨hy,h⟩ := not_or.mp (not_or.mp ok).2
  obtain ⟨hn,hb⟩ := not_or.mp h
  have pos := Nat.pos_of_ne_zero hn
  have ne : r.abs ≠ 0 := by rw [← abs_num,(w hy).2,abs_val]; exact hn
  rw [computeQ,ite_eq_right ne]
  have ld := (l hx).1
  have wd := (w hy).1
  have eq : (x.over y).val = (q.num * (radixQ:ℤ)).tdiv r.num := by
    rw [(l hx).2,(w hy).2]
    change (x.over y).val = FixedPoint.div 64 (signed x.neg x.mag) (signed y.neg y.mag)
    rw [← signedDiv_spec _ _ _ _ _ pos,FastWords.Q.over]
    rw [lift_make _ _ _ ok]
    obtain ⟨ho,_,hf⟩ := FastWords.division_spec x.mag y.mag pos
    rw [Nat.mod_eq_of_lt (lt_of_not_ge (mt hf.mpr hb))] at ho
    rw [signed,ho]; rfl
  exact lift_checked _ _ (x.over y) (fun _ => ⟨by simp [ld,wd],eq⟩) ok

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
