import PE.ExpLUT.ReductionOracleChalRun
import PE.ExpLUT.ReductionOracleChalNames
import PE.ExpLUT.RunBits

/-! # The challenge channel: the challenge word computed by `chal` -/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle.Chal

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Arch Cslib Dim

variable (C : Consts)

theorem oenv_Cc_nCT : C.oenv "Cc" = nCT C.D C.κ := by
  simp only [oenv_Cc, oenv_ccm, oenv_cc0, oenv_cci, oenv_ccb, oenv_cca, oenv_ch, oenv_BC,
    oenv_J2, oenv_C2, oenv_CD, oenv_K_eq, oenv_mb_eq, oenv_b_eq, nCT]
  ring

section Generic

variable (D : Dims)

theorem length_flatMap_coefsOf (l : List (Rg D)) : (l.flatMap (coefsOf D)).length = l.length * D.N := by
  induction l with
  | nil => simp
  | cons x l ih =>
    simp only [List.flatMap_cons, List.length_append, length_coefsOf] at ih ⊢
    rw [ih]; simp; ring

theorem lt_flatMap_coefsOf (l : List (Rg D)) : ∀ y ∈ l.flatMap (coefsOf D), y < 2 ^ D.K := by
  intro y hy
  simp only [List.mem_flatMap] at hy
  obtain ⟨x, -, hx⟩ := hy
  exact coefsOf_lt _ _ _ hx

theorem ctList_eq {κ : ℕ} (c : CTt D κ) : ctList c = (ctList c).dropLast ++ [c.cm] := by
  simp [ctList]

theorem ctList_shift {κ : ℕ} (h m : Rg D) (c : CTt D κ) :
    ctList (shiftCT h m c) = (ctList c).dropLast ++ [c.cm + h * m] := by
  simp [ctList, shiftCT]

theorem spliceAt_app (A B ys : List ℕ) (o : ℕ) (hA : A.length = o) (hB : B.length = ys.length) :
    spliceAt (A ++ B) o ys = A ++ ys := by
  subst hA
  simp [spliceAt, List.take_append, List.drop_append, hB]

theorem encAcc_eq (μ : Bool) :
    encAcc D.N D.K μ.toNat = coefsOf D (half D * msgR D μ) := by
  cases μ
  · simp only [encAcc, Bool.toNat_false, ite_true, coefsOf, msgR, Bool.false_eq_true, ite_false,
      mul_zero]
  · simp only [encAcc, Bool.toNat_true, one_ne_zero, ite_false, coefsOf, msgR, ite_true, mul_one,
      half]

theorem splice_shift {κ : ℕ} (c : CTt D κ) (μ : Bool) (o : ℕ)
    (ho : ((ctList c).dropLast).length = o) :
    spliceAt ((ctList c).flatMap (coefsOf D)) (o * D.N) (addOut D.N D.K
      ((((ctList c).flatMap (coefsOf D)).drop (o * D.N)).take D.N) (encAcc D.N D.K μ.toNat)) =
      (ctList (shiftCT (half D) (msgR D μ) c)).flatMap (coefsOf D) := by
  rw [ctList_shift, List.flatMap_append, List.flatMap_singleton]
  have hA : (((ctList c).dropLast).flatMap (coefsOf D)).length = o * D.N := by
    rw [length_flatMap_coefsOf, ho]
  conv_lhs => rw [ctList_eq D c, List.flatMap_append, List.flatMap_singleton]
  rw [List.drop_append_of_le_length (le_of_eq hA.symm), List.drop_of_length_le (le_of_eq hA),
    List.nil_append, List.take_of_length_le (by simp), spliceAt_app _ _ _ _ hA (by simp [length_addOut])]
  congr 1
  rw [addOut, encAcc_eq, relem_coefsOf, relem_coefsOf]
  rfl

end Generic

/-- **The challenge word**: `RAdd` adds the encoded message bit to the last ring element. -/
theorem ct2_shift (c : CTt C.D C.κ) (μ : Bool) :
    ct2Of C (coefsL C (ctList c)) μ.toNat = coefsL C (ctList (shiftCT (half C.D) (msgR C.D μ) c)) := by
  have hlen : ((ctList c).dropLast).length = C.oenv "ccm" := by
    rw [List.length_dropLast, length_ctList, ← oenv_Cc_nCT, oenv_Cc]; omega
  unfold ct2Of coefsL
  rw [oenv_N_eq, oenv_K_eq]
  exact splice_shift C.D c μ _ hlen

end AdvancedCryptography.ExpLUT.Red.Oracle.Chal
