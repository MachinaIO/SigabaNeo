import PE.ExpLUT.Practical.Reliability.CalendarRouting

/-! Offline helper, DC, identity and output blocks as entries of the actual key matrix. -/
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
set_option maxRecDepth 3600

abbrev PolyQ := Compact.R calendar

def rotate (i : ℕ) (x : PolyQ) : PolyQ := autCoeffs calendar.n (group calendar i) x

variable (K : PK calendar) (F : FinitePE.BP calendar) (t : Wave)

/-- Normalized form of the matrix access only on the suffix. -/
def suffix (n : ℕ) : PolyQ :=
  let j := n-75520
  let d := j-691200
  let u := d-7680
  if n < 774656 then
    if j < 691200 then
      let a := j/2700
      let k := calendar.helperIndices[j/60%45]?.getD 1
      (if t.val = a then rotate a ((toPublic K).H k 0 (j%60)) else 0) -
      (if group calendar t.val = (group calendar a * k) % (2*calendar.n)
       then gad calendar 0 (j%60) else 0)
    else if d < 7680 then
      if t.val = d/30 then rotate t.val (dc calendar (atD (K.1 0) (d/30%1)) (d%30)) else 0
    else if u < 256 then (if t.val = u then Compact.mono 0 1 else 0)
    else if t.val = 0 then Compact.evalPK (toPublic K) 0 (u-256) else 0
  else if t.val = 0 then (evaluate K 0 F).1 0 (n-774656) else 0

theorem suffix_eq (c : Col) (hc : 75520 ≤ c.val) :
    (matrix K F).matrix t c = suffix K F t c := by
  have he : ¬ c.val < calendar.W*calendar.mB := not_lt.mpr hc
  simp only [matrix,system,ite_eq_right he,count,key_size]
  rfl

theorem matrix_h (i : Wave) (r : Rank) (j : Lane) :
    (matrix K F).matrix t (posH i r j) =
      (if t = i then rotate i (helperWords (K.2.2.2.1 0) r j) else 0) -
      (if t = next i r then gad calendar 0 j else 0) := by
  have hb : 75520 ≤ (posH i r j).val ∧ (posH i r j).val < 774656 := by
    dsimp only [posH];omega
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := helper_coordinates i r j
  rw [suffix_eq _ _ _ _ hb.1]
  dsimp only [suffix]
  rw [ite_eq_left hb.2,ite_eq_left h₁,h₂,h₃,h₄,sorted,public_helper]
  simp only [cycles,Fin.ext_iff]

theorem matrix_d (i : Wave) (j : Half) :
    (matrix K F).matrix t (posD i j) =
      if t = i then rotate i (dc calendar (K.1 0 ⟨0,by decide⟩) j) else 0 := by
  have hb : 75520 ≤ (posD i j).val ∧ (posD i j).val < 774656 ∧
      ¬(posD i j).val-75520 < 691200 := by dsimp only [posD];omega
  obtain ⟨h₁,h₂,h₃⟩ := dc_coordinates i j
  rw [suffix_eq _ _ _ _ hb.1]
  dsimp only [suffix]
  rw [ite_eq_left hb.2.1,ite_eq_right hb.2.2,ite_eq_left h₁,h₂,h₃,Nat.mod_one]
  have hk : atD (K.1 0) 0 = K.1 0 ⟨0,by decide⟩ := by rw [atD,dite_eq_left (by decide : 0 < calendar.mB)]
  rw [hk]
  by_cases h : t = i
  · subst t;simp
  · simp [h,show t.val ≠ i.val from fun e => h (Fin.ext e)]

theorem matrix_i (i : Wave) :
    (matrix K F).matrix t (posI i) = if t = i then Compact.mono 0 1 else 0 := by
  have hb : 75520 ≤ (posI i).val ∧ (posI i).val < 774656 ∧
      ¬(posI i).val-75520 < 691200 ∧ ¬(posI i).val-75520-691200 < 7680 ∧
      (posI i).val-75520-691200-7680 = i.val := by dsimp only [posI];omega
  rw [suffix_eq _ _ _ _ hb.1]
  dsimp only [suffix]
  rw [ite_eq_left hb.2.1,ite_eq_right hb.2.2.1,ite_eq_right hb.2.2.2.1,hb.2.2.2.2,
    ite_eq_left i.isLt]
  simp only [Fin.ext_iff]

theorem matrix_o (j : Lane) :
    (matrix K F).matrix t (posO j) =
      if t.val = 0 then (evaluate K 0 F).1 0 j else 0 := by
  have hb : 75520 ≤ (posO j).val ∧ ¬(posO j).val < 774656 ∧
      (posO j).val-774656 = j.val := by dsimp only [posO];omega
  rw [suffix_eq _ _ _ _ hb.1]
  dsimp only [suffix]
  rw [ite_eq_right hb.2.1,hb.2.2]

#print axioms matrix_h
#print axioms matrix_d
#print axioms matrix_i
#print axioms matrix_o
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
