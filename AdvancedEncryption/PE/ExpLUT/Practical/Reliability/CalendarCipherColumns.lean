import PE.ExpLUT.Practical.Reliability.CalendarMatrix

/-! Ciphertext projection and the 256 signed anchor rotations, for authorized and unauthorized ciphertexts alike. -/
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
set_option maxRecDepth 3200

def firstColumn : Fin calendar.mB := ⟨0,by decide⟩

theorem getFirst {α : Type} [Zero α] (f : Fin calendar.mB → α) : atD f 0 = f firstColumn := by
  rw [atD,dite_eq_left (show 0 < calendar.mB from firstColumn.isLt)];rfl

theorem at_col {α : Type} [Zero α] (f : Fin calendar.mB → α) (j : Fin 295) : atD f j = f j := by
  rw [atD,dite_eq_left (show j.val < calendar.mB from j.isLt)];rfl

variable (K : PK calendar) (F : FinitePE.BP calendar) (C : CT calendar)

def deltaA (j : Fin 295) := down calendar (C.1 j) - down calendar (K.1 1 j)
def deltaH (r : Rank) (j : Lane) :=
  helperWords C.2.2.2.1 r j - helperWords (K.2.2.2.1 1) r j
def deltaD (j : Half) :=
  dc calendar (C.1 firstColumn) j - dc calendar (K.1 1 firstColumn) j

def wire (n : ℕ) : PolyQ :=
  let j := n-75520
  let d := j-691200
  let u := d-7680
  if n < 75520 then
    rotate (n/295) (down calendar (atD C.1 (n%295)) - down calendar (atD (K.1 1) (n%295)))
  else if j < 691200 then
    rotate (j/2700) (atD C.2.2.2.1 (j%2700) - atD (K.2.2.2.1 1) (j%2700)) +
      gad calendar 1 (j%60)
  else if d < 7680 then
    rotate (d/30) (dc calendar (atD C.1 (d/30%1)) (d%30) -
      dc calendar (atD (K.1 1) (d/30%1)) (d%30))
  else if u < 256 then 0
  else (evaluate K C F).2 (u-256) - (evaluate K 0 F).1 1 (u-256)

theorem wire_eq (c : Col) : extended K F C c = wire K F C c := by
  simp only [extended,count]
  rfl

theorem extended_a (i : Wave) (j : Fin 295) :
    extended K F C (posA i j) = rotate i (deltaA K C j) := by
  obtain ⟨h,d,r⟩ := anchor_coordinates i j
  rw [wire_eq]
  dsimp only [wire]
  rw [ite_eq_left h,d,r,at_col,at_col]
  rfl

theorem extended_h (i : Wave) (r : Rank) (j : Lane) :
    extended K F C (posH i r j) = rotate i (deltaH K C r j) + gad calendar 1 j := by
  have hb : ¬(posH i r j).val < 75520 := by dsimp only [posH];omega
  obtain ⟨h,d,_,r₁,r₂⟩ := helper_coordinates i r j
  rw [wire_eq]
  dsimp only [wire]
  rw [ite_eq_right hb,ite_eq_left h,d,r₁,r₂]
  rfl

theorem extended_d (i : Wave) (j : Half) :
    extended K F C (posD i j) = rotate i (deltaD K C j) := by
  have hb : ¬(posD i j).val < 75520 ∧ ¬(posD i j).val-75520 < 691200 := by
    dsimp only [posD];omega
  obtain ⟨h,d,r⟩ := dc_coordinates i j
  rw [wire_eq]
  dsimp only [wire]
  rw [ite_eq_right hb.1,ite_eq_right hb.2,ite_eq_left h,d,r,Nat.mod_one,getFirst,getFirst]
  rfl

theorem extended_i (i : Wave) : extended K F C (posI i) = 0 := by
  have hb : ¬ (posI i).val < 75520 ∧ ¬ (posI i).val-75520 < 691200 ∧
      ¬ (posI i).val-75520-691200 < 7680 ∧ (posI i).val-75520-691200-7680 < 256 :=
    by dsimp only [posI];omega
  rw [wire_eq]
  dsimp only [wire]
  rw [ite_eq_right hb.1,ite_eq_right hb.2.1,ite_eq_right hb.2.2.1,ite_eq_left hb.2.2.2]

theorem extended_o (j : Lane) :
    extended K F C (posO j) = (evaluate K C F).2 j - (evaluate K 0 F).1 1 j := by
  have h : (posO j).val-75520-691200-7680-256 = j.val := by dsimp only [posO];omega
  rw [wire_eq]
  dsimp only [wire]
  have hb : ¬ (posO j).val < 75520 ∧ ¬ (posO j).val-75520 < 691200 ∧
      ¬ (posO j).val-75520-691200 < 7680 ∧ ¬ (posO j).val-75520-691200-7680 < 256 :=
    by dsimp only [posO];omega
  rw [ite_eq_right hb.1,ite_eq_right hb.2.1,ite_eq_right hb.2.2.1,ite_eq_right hb.2.2.2,h]

variable (v : Key calendar) (a : Fin calendar.W → Column calendar)
theorem use_anchor (i : Wave) (j : Fin 295) :
    FinitePE.assemble v a (posA i j) = rotate i (combine (a i) j) := by
  have h : (posA i j).val/calendar.mB < calendar.W := by
    change (posA i j).val/295 < 256
    rw [(anchor_coordinates i j).2.1];exact i.isLt
  have d : (posA i j).val/calendar.mB = i.val := (anchor_coordinates i j).2.1
  have u : (posA i j).val%calendar.mB = j.val := (anchor_coordinates i j).2.2
  have e : (⟨_,h⟩ : Fin calendar.W) = i := Fin.ext d
  rw [FinitePE.assemble,dite_eq_left h]
  dsimp only
  rw [e,d,u]
  change rotate i (atD (combine (a i)) j.val) = _
  rw [at_col]

theorem use_extension (j : Col) (h : 75520 ≤ j.val) : FinitePE.assemble v a j = v j := by
  have hn : ¬ j.val/calendar.mB < calendar.W := by change ¬j.val/295 < 256;omega
  rw [FinitePE.assemble,dite_eq_right hn]

#print axioms extended_h
#print axioms use_anchor
#print axioms use_extension
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
