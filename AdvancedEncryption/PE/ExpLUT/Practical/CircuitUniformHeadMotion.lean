import PE.ExpLUT.Practical.CircuitUniformVirtual
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Virtual
open Turing.MultiTapeTM
variable {S : Type} {k n d : ℕ}
variable (p : List Bool) {x : List Bool}

theorem detect (i : Pos x) (a : i.val ≤ x.length) :
    (atHead x i).isNone = decide (i.val = 0) := by
  by_cases h : i.val = 0
  · simp [atHead,h]
  simp [atHead,h,List.getElem?_eq_getElem (by omega : i.val-1 < x.length)]

theorem walk (i : Pos (p++x)) (a : SignType) :
    let u := first p (view p i) a
    let q := moveInputPos (physical p i) u.2.1
    let v := second p u.1 u.2.2 (atHead x q)
    v.1 = view p (moveInputPos i a) ∧
    moveInputPos q v.2 = physical p (moveInputPos i a) := by
  have sum : (p++x).length = p.length+x.length := by simp
  have t := i.isLt
  have e := val_moveInputPos_eq i a
  have f := val_moveInputPos_eq (view p i) a
  have g := val_moveInputPos_eq (physical p i) a
  simp only [view_val,physical_val] at f g
  dsimp only [first]
  split
  next h =>
    simp only [view_val] at h
    simp only [second,Bool.false_and,Bool.false_eq_true,↓reduceIte,moveInputPos_zero,
      Fin.ext_iff,view_val,physical_val]
    cases a <;> simp only [SignType.cast] at * <;> constructor <;> omega
  next h =>
    simp only [view_val] at h
    by_cases l : a = .neg
    · subst a
      simp only [SignType.cast] at e g
      have x0 : (moveInputPos (physical p i) .neg).val ≤ x.length := by omega
      simp only [second,decide_true,Bool.true_and,detect _ x0,decide_eq_true_eq]
      split
      next r =>
        have k := val_moveInputPos_eq (moveInputPos (physical p i) .neg) 1
        rw [show ((1 : SignType).cast : ℤ) = 1 from rfl] at k
        simp only [Fin.ext_iff,view_val,physical_val]
        constructor <;> omega
      next r =>
        simp only [Fin.ext_iff,view_val,physical_val,moveInputPos_zero]
        constructor <;> omega
    · simp only [second,l,decide_false,Bool.false_and,Bool.false_eq_true,↓reduceIte,
        Fin.ext_iff,view_val,physical_val,moveInputPos_zero]
      cases a <;> simp [SignType.cast] at * <;> omega

end Virtual
end ExpLUTSaved.Uniform
