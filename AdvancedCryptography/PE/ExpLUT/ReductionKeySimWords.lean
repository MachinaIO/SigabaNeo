import PE.ExpLUT.ReductionKeySimBatch
import PE.ExpLUT.ReductionOracleSelMidIdx
import PE.ExpLUT.RunKeyGenA5
import PE.ExpLUT.RunEncMathRows

/-!
# Reading the simulated evaluation's inputs

The orders of `mpkList`, `ctList` and `prL` give the offsets used by `SimStep` and `SimAut`.
For a fixed column, a digit tensor contains one block of `G4` entries indexed by two
gadget columns. The code takes the dot product with the transposed gadget decomposition.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

abbrev DMat (D : Dims) := Dig (setting D).τ → Mat D
abbrev ZMat (D : Dims) := Dig (setting D).τ → BMat D
abbrev Bits (D : Dims) (κ : ℕ) := PrI (setting D) (Pos κ) → Wb D → Bool

variable {D : Dims} {κ : ℕ} {f : ℕ → Rg D} {m : MPKt D κ} {ct : CTt D κ} {zr : Bits D κ}

/-- The two column indices of one tensor block. -/
def pair (D : Dims) (r c : Column D) : ℕ := colIdx r * C2 D + colIdx c

/-- A public digit tensor, read in the order of `MatMulT`. -/
def DigitAt (D : Dims) (f : ℕ → Rg D) (o : ℕ) (A : DMat D) : Prop :=
  ∀ (a : Fin 2) (j r c : Column D),
    f (o + ((a * C2 D + colIdx j) * G4 D + pair D r c)) = A (r.1, j, r.2) a c

/-- An ordinary programming matrix, transposed in the store. -/
def ZAt (D : Dims) (f : ℕ → Rg D) (o : ℕ) (Z : BMat D) : Prop :=
  ∀ (w : Wb D) (c : Column D), f ((o + colIdx c) * D.mb + w) = Z w c

/-- A programming tensor, read as the matrix argument of `VecMat`. -/
def ZdAt (D : Dims) (f : ℕ → Rg D) (o : ℕ) (Z : ZMat D) : Prop :=
  ∀ (j r c : Column D) (w : Wb D),
    f ((o + colIdx j * G4 D) * D.mb + (pair D r c * D.mb + w)) = Z (r.1, j, r.2) w c

theorem twoC2 (D : Dims) : 2 * C2 D = M4 D := by simp only [M4, C2]; ring
theorem c2G4 (D : Dims) : C2 D * G4 D = CD D := by simp only [CD, C2, G4]; ring
theorem m4G4 (D : Dims) : M4 D * G4 D = AD D := by simp only [AD, M4, G4]; ring

theorem c_lt (c : Column D) : colIdx c < C2 D := colIdx_lt c

theorem colEntry_lt (a : Fin 2) (c : Column D) : (a : ℕ) * C2 D + colIdx c < M4 D :=
  matEntry_lt a c

theorem pair_lt (r c : Column D) : pair D r c < G4 D :=
  (mul_add_lt_mul (c_lt r) (c_lt c)).trans_eq (by simp only [C2, G4]; ring)

theorem col_of_lt {n : ℕ} (hn : n < C2 D) : ∃ c : Column D, colIdx c = n :=
  Arch.exists_colIdx D hn

theorem pair_ad (a : Fin 2) (j r c : Column D) :
    (a * C2 D + colIdx j) * G4 D + pair D r c = Arch.adIdx a j r c := by
  simp only [pair, Arch.adIdx, colIdx, C2, G4, setting_τ]
  ring

theorem pair_cd (j r c : Column D) :
    colIdx j * G4 D + pair D r c = Arch.cdIdx j r c := by
  simp only [pair, Arch.cdIdx, colIdx, C2, G4, setting_τ]
  ring

theorem public_read (h : ListAt D f (mpkList m)) {r : ℕ} (hr : r < EncRun.P D κ) :
    f r = (mpkList m).getD r 0 := by
  apply h
  rw [length_mpkList, nMPK_eq]
  exact hr

theorem cipher_read (h : ListAt D f (ctList ct)) {r : ℕ} (hr : r < Cc D κ) :
    f r = (ctList ct).getD r 0 := by
  apply h
  rw [length_ctList, length_Cc]
  exact hr

theorem read_A0 (h : ListAt D f (mpkList m)) : MatAtK D f (Arch.oA0 D κ) m.A0 := by
  intro a c
  have hl := colEntry_lt a c
  refine (public_read h ?_).trans ?_
  · unfold EncRun.P Arch.od Arch.oAaut Arch.oAin
    omega
  · rw [← Nat.add_assoc]
    exact Arch.getD_mpkList_A0 m a c

theorem read_H (h : ListAt D f (mpkList m)) (k : Jh D) :
    MatAtK D f (Arch.oH D + jIdx k * M4 D) (m.H k) := by
  intro a c
  have hl := mul_add_lt_mul (jIdx_lt k) (colEntry_lt a c)
  refine (public_read h ?_).trans ?_
  · unfold EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0 Arch.oa
    omega
  · rw [← Nat.add_assoc]
    exact Arch.getD_mpkList_H m k a c

theorem read_a (h : ListAt D f (mpkList m)) (i : Fin κ) (c : Column D) :
    f (Arch.oa D + i * C2 D + colIdx c) = m.a i c := by
  refine (public_read h ?_).trans (Arch.getD_mpkList_a m i c)
  have hl := mul_add_lt_mul i.isLt (c_lt c)
  unfold EncRun.P Arch.od Arch.oAaut Arch.oAin Arch.oA0
  omega

theorem read_Ain (h : ListAt D f (mpkList m)) (i : Fin κ) :
    DigitAt D f (Arch.oAin D κ + i * AD D) (m.Ain i) := by
  intro a j r c
  have hl := mul_add_lt_mul i.isLt
    ((mul_add_lt_mul (colEntry_lt a j) (pair_lt r c)).trans_eq (m4G4 D))
  refine (public_read h ?_).trans ?_
  · unfold EncRun.P Arch.od Arch.oAaut
    omega
  · rw [pair_ad]
    exact Arch.getD_mpkList_Ain m i a j r c

theorem read_Aaut (h : ListAt D f (mpkList m)) (t : Fin D.b) :
    DigitAt D f (Arch.oAaut D κ + t * AD D) (m.Aaut t) := by
  intro a j r c
  have hl := mul_add_lt_mul t.isLt
    ((mul_add_lt_mul (colEntry_lt a j) (pair_lt r c)).trans_eq (m4G4 D))
  refine (public_read h ?_).trans ?_
  · unfold EncRun.P Arch.od
    omega
  · rw [pair_ad, Arch.oAaut]
    exact Arch.getD_mpkList_Aaut m t a j r c

theorem read_h (h : ListAt D f (ctList ct)) (k : Jh D) (c : Column D) :
    f (Arch.ch D + jIdx k * C2 D + colIdx c) = ct.h k c := by
  refine (cipher_read h ?_).trans (Arch.getD_ctList_h ct k c)
  have hl := mul_add_lt_mul (jIdx_lt k) (c_lt c)
  unfold Cc Arch.ccm Arch.cc0 Arch.cci Arch.ccb Arch.cca
  omega

theorem read_bot (h : ListAt D f (ctList ct)) (i : Fin κ) (c : Column D) :
    f (Arch.ccb D + i * C2 D + colIdx c) = ct.cinBot i c := by
  refine (cipher_read h ?_).trans ?_
  · have hl := mul_add_lt_mul i.isLt (c_lt c)
    unfold Cc Arch.ccm Arch.cc0 Arch.cci
    omega
  · rw [Arch.ccb]
    exact Arch.getD_ctList_cinBot ct i c

/-- The programming rows indexed by their actual positions in the store. -/
abbrev program (zr : Bits D κ) : Prog (setting D) (Wb D) (Jh D) (Pos κ) := progOf zr

theorem read_R0 (h : ZmAt D κ f zr) : ZAt D f (oR0 D κ) (program zr).R0 := by
  intro w c
  have hr := h (.inr (.inl c)) w
  exact (congrArg (fun q ↦ f (q * D.mb + w)) (idxOf_r0 D κ c).symm).trans hr

theorem read_Z (h : ZmAt D κ f zr) (i : Pos κ) :
    ZAt D f (i * C2 D) ((program zr).Z i) := by
  intro w c
  have hr := h (.inl (i, c)) w
  exact (congrArg (fun q ↦ f (q * D.mb + w)) (idxOf_ein D κ i c).symm).trans hr

theorem read_Rin (h : ZmAt D κ f zr) (i : Pos κ) :
    ZdAt D f (oIn D κ + i * CD D) ((program zr).Rin i) := by
  intro j r c w
  have hr := h (.inr (.inr (.inl (i, (r.1, j, r.2), c)))) w
  rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_assoc (oIn D κ + _), pair_cd]
  exact (congrArg (fun q ↦ f (q * D.mb + w)) (idxOf_in D κ i j r c).symm).trans hr

theorem read_Raut (h : ZmAt D κ f zr) (t : Fin D.b) :
    ZdAt D f (oAu D κ + t * CD D) ((program zr).Raut t) := by
  intro j r c w
  have hr := h (.inr (.inr (.inr (t, (r.1, j, r.2), c)))) w
  rw [← Nat.add_assoc, ← Nat.add_mul, Nat.add_assoc (oAu D κ + _), pair_cd]
  exact (congrArg (fun q ↦ f (q * D.mb + w)) (idxOf_aut D κ t j r c).symm).trans hr

/-- Expanding the dot product in a `G4` block in its two column indices. -/
theorem sum_pair (f : ℕ → Rg D) :
    ∑ q ∈ Finset.range (G4 D), f q = ∑ j : Column D, ∑ c : Column D, f (pair D j c) :=
  KGA.sum_cols2 (D := D) f

theorem digit_product {f g u : ℕ → Rg D} {o : ℕ} {A : Mat D} {Ad : DMat D}
    (hf : DigitAt D f o Ad) (hg : GAt D g A) :
    MatAtK D (upd u 0 (M4 D * 1)
      (mmF D (G4 D) 1 (fun r ↦ f (o + r)) (fun r ↦ g (0 + r)))) 0
        (mulPK (setting D) A Ad) := by
  intro a j
  rw [upd_in _ _ (show a * C2 D + colIdx j < M4 D * 1 by rw [mul_one]; exact matEntry_lt a j)]
  simp only [mmF, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add, sum_pair,
    mulPK, Matrix.of_apply, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun c _ ↦
    congrArg₂ (· * ·) (hf a j r c) (hg r c)

/-- One column of the digit contribution to the programming rows. -/
def columnSum (A : Mat D) (Z : ZMat D) : BMat D :=
  Matrix.of fun w j ↦ ∑ r : Column D, (Z (r.1, j, r.2) * (setting D).ginv A) w r

theorem digit_vec {g : ℕ → Rg D} {o : ℕ} {A : Mat D} {Z : ZMat D}
    (hf : ZdAt D f o Z) (hg : GAt D g A) (j : Column D) (w : Wb D) :
    vecMatF D f (G4 D) D.mb g ((o + colIdx j * G4 D) * D.mb) w = columnSum A Z w j := by
  rw [vecMatF, sum_pair, columnSum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Matrix.mul_apply]
  exact Finset.sum_congr rfl fun c _ ↦ (mul_comm _ _).trans (congrArg₂ (· * ·) (hf j r c w) (hg r c))

theorem simS_beta (i : RowId D) (A : Mat D) (Z : ZMat D) :
    simS (S := setting D) (Wb := Wb D) (J := Jh D) A (fun d ↦ jβ i (Z d)) =
      jβ i (columnSum A Z) := by
  apply Matrix.ext
  intro l j
  change (∑ r : Column D, (jβ (S := setting D) i (Z (r.1, j, r.2)) *
    (setting D).ginv A) l r) = _
  rcases l with ⟨k, w⟩ | ⟨k, h, c⟩
  · rw [jβ_left]
    by_cases he : k = i
    · rw [ite_eq_left he]
      change _ = ∑ r : Column D, (Z (r.1, j, r.2) * (setting D).ginv A) w r
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Matrix.mul_apply, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      rw [jβ_left, ite_eq_left he]
    · rw [ite_eq_right he]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      rw [Matrix.mul_apply]
      refine Finset.sum_eq_zero fun c _ ↦ ?_
      rw [jβ_left, ite_eq_right he, zero_mul]
  · rw [jβ_right]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun d _ ↦ ?_
    rw [jβ_right, zero_mul]

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
