import PE.ExpLUT.Practical.Reliability.CalendarMatrix

/-! The two active gadget terms per tower implement the first and second 30-polynomial halves of a helper key. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing Correctness
set_option maxRecDepth 3000

def leftHalf (v : Lane → PolyQ) (j : Half) := v (Fin.castAdd 30 j)
def rightHalf (v : Lane → PolyQ) (j : Half) := v (Fin.natAdd 30 j)

theorem scalar_mul (c : ZMod calendar.q) (a : PolyQ) :
    negacyclicMul (Compact.mono 0 c) a = c • a := by
  have h : pol (negacyclicMul (Compact.mono 0 c) a) = pol (c • a) := by
    rw [pol_mul,pol_mono,pow_zero,mul_one,pol_smul]
  have hh := congrArg Negacyclic.coeffs h
  rw [pol_coeffs,pol_coeffs] at hh
  exact hh

theorem mono_one (a : PolyQ) : negacyclicMul (Compact.mono 0 1) a = a :=
  (scalar_mul 1 a).trans (one_smul _ a)

theorem gad_left (r : ℕ) (j : Half) :
    gad calendar r (Fin.castAdd 30 j).val =
      if r = 0 then Compact.mono 0 (crtWeight calendar j) else 0 := by
  have h : j.val < calendar.tau := j.isLt
  rw [gad,Fin.val_castAdd,Nat.div_eq_of_lt h,Nat.mod_eq_of_lt h]

theorem gad_right (r : ℕ) (j : Half) :
    gad calendar r (Fin.natAdd 30 j).val =
      if r = 1 then Compact.mono 0 (crtWeight calendar j) else 0 := by
  have hd : (30+j.val)/calendar.tau = 1 := by change (30+j.val)/30=1; omega
  have hm : (30+j.val)%calendar.tau = j.val := by change (30+j.val)%30=j.val; omega
  rw [gad,Fin.val_natAdd,hd,hm]

theorem gad0 (v : Lane → PolyQ) :
    (∑ j : Lane, negacyclicMul (gad calendar 0 j) (v j)) = G (p := calendar) (leftHalf v) := by
  rw [Fin.sum_univ_add (a := 30) (b := 30)]
  simp only [gad_left,gad_right,ite_true,ite_eq_right (by decide : (0:ℕ) ≠ 1),
    zero_negacyclicMul,Finset.sum_const_zero,add_zero,scalar_mul]
  rfl

theorem gad1 (v : Lane → PolyQ) :
    (∑ j : Lane, negacyclicMul (gad calendar 1 j) (v j)) = G (p := calendar) (rightHalf v) := by
  rw [Fin.sum_univ_add (a := 30) (b := 30)]
  simp only [gad_left,gad_right,ite_true,ite_eq_right (by decide : (1:ℕ) ≠ 0),
    zero_negacyclicMul,Finset.sum_const_zero,zero_add,scalar_mul]
  rfl

def correction (second : Bool) (X Z : Memory) :=
  keyWord (if second then shift false 30 X else X) Z

variable {X Z : Memory} {v : Lane → PolyQ} {z : PolyQ}

theorem correction_left (hx : Family X v) (hz : Spec Z z) :
    Spec (correction false X Z) (z+∑ j : Lane, negacyclicMul (gad calendar 0 j) (v j)) := by
  rw [gad0]
  exact key_correction (V := X) (old := Z) (A := leftHalf v) (B := z)
    (fun j => hx (Fin.castAdd 30 j)) hz

theorem correction_right (hx : Family X v) :
    Spec (correction true X clear) (∑ j : Lane, negacyclicMul (gad calendar 1 j) (v j)) := by
  have he : ∀ j : Half, Spectrum false (PackedRing.read false (shift false 30 X) j.val)
      (rightHalf v j) := by
    intro j m hm i
    have h := hx (Fin.natAdd 30 j) m hm i
    have ha : 30 * span false + PackedRing.offset false j.val (PackedRing.index false m) i =
        PackedRing.offset false (Fin.natAdd 30 j).val (PackedRing.index false m) i := by
      rw [Fin.val_natAdd];unfold span PackedRing.offset;ring
    simp only [PackedRing.read,shift,ha]
    exact h
  have h := key_correction (V := shift false 30 X) (old := clear) (A := rightHalf v)
    (B := 0) he clear_eq
  rw [zero_add] at h
  rw [← gad1 v] at h
  exact h

#print axioms correction_left
#print axioms correction_right
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
