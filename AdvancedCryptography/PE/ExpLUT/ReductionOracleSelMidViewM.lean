import PE.ExpLUT.ReductionOracleSelMidIdx

/-!
# The middle of `sel`: the final public-key buffer is the view's public key

From `ViewHyp` and `DetFacts`, the buffer `mpk2` after the deterministic part lists the ring
elements of the public key of `view2 … (redPub …) … (redCore …)` (`view_mpk`). Each block of
`mpk2` is followed through the facts `PA`, `PCt` and `PDt`; the hash sums over the rows of `Z2`
are the hashes `B̄ · zr i` at the positions `(prL D κ).idxOf i` of the programming rows.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

variable {D : Dims} {κ Sw : ℕ} {xb : ℕ → ℕ} {inst : CircInst (setting D) (Wb D) (Jh D)}
  {B2 : BCol (Wb D) (setting D).τ → Rg D} {H2 : Jh D → Col (setting D).τ → Rg D} {d2 : Rg D}
  {fl : FloodV (setting D) (Pos κ)} {zr : PrI (setting D) (Pos κ) → Wb D → Bool}
  {σ : SB → ℕ → Rg D}

/-! ### Hashes -/

theorem hsum_view (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (i : PrI (setting D) (Pos κ))
    (f : ℕ → Rg D) :
    hsum D f (σ .Z2) ((prL D κ).idxOf i) = ∑ w : Wb D, f w * bitVal (zr i w) := by
  unfold hsum
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun w _ => by rw [hV.z i w]

theorem hp_view0 (i : PrI (setting D) (Pos κ)) :
    hpOf (redPub inst B2 H2 d2).Bb zr i 0 = ∑ w : Wb D, inst.aB (.inl w) * bitVal (zr i w) := by
  simp [hpOf, binaryHash, redPub, Matrix.mulVec, dotProduct]

theorem hp_view1 (i : PrI (setting D) (Pos κ)) :
    hpOf (redPub inst B2 H2 d2).Bb zr i 1 = ∑ w : Wb D, B2 (.inl w) * bitVal (zr i w) := by
  simp [hpOf, binaryHash, redPub, Matrix.mulVec, dotProduct]

/-- The row-0 hash sum at a programming row. -/
theorem hs_view0 (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (i : PrI (setting D) (Pos κ)) :
    hsum D (σ .iaB) (σ .Z2) ((prL D κ).idxOf i) = hpOf (redPub inst B2 H2 d2).Bb zr i 0 := by
  rw [hsum_view hV, hp_view0]
  exact Finset.sum_congr rfl fun w _ => by rw [show (w : ℕ) = bIdx (.inl w : BCol (Wb D) D.K) from rfl, hV.iaB]; rfl

/-- The row-1 hash sum at a programming row. -/
theorem hs_view1 (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (i : PrI (setting D) (Pos κ)) :
    hsum D (fun c => σ .mpk2 (BC D + c)) (σ .Z2) ((prL D κ).idxOf i) =
      hpOf (redPub inst B2 H2 d2).Bb zr i 1 := by
  rw [hsum_view hV, hp_view1]
  exact Finset.sum_congr rfl fun w _ => by
    rw [show (w : ℕ) = bIdx (.inl w : BCol (Wb D) D.K) from rfl, hV.b2]; rfl


/-! ### Small facts -/

theorem eG0 {e : ℕ → Rg D} (he : e 0 = 1 ∧ e 1 = 0) (y : Rg D) (c : Col D.K) :
    y * e c.1 * gad D.N D.K c.2 = y * (setting D).G 0 c := by
  obtain ⟨⟨a, ha⟩, i⟩ := c
  rw [G_eq]
  interval_cases a
  · simp [he.1]
  · simp [he.2]

theorem eG1 {e : ℕ → Rg D} (he : e 0 = 0 ∧ e 1 = 1) (y : Rg D) (c : Col D.K) :
    y * e c.1 * gad D.N D.K c.2 = y * (setting D).G 1 c := by
  obtain ⟨⟨a, ha⟩, i⟩ := c
  rw [G_eq]
  interval_cases a
  · simp [he.1]
  · simp [he.2]

theorem sgA_eq (t : ℕ) (x : Rg D) : sgA D t x = (setting D).E.σ ((setting D).kf t) x := by
  rw [sigma_kf]; simp [sgA, expOf]

theorem sgF_eq : sgF D = scaleGF D := rfl
theorem giF_eq (f : ℕ → Rg D) : giF D (C2 D) f = ginvF D f := rfl

/-! ### The blocks -/

section Blocks

variable {σA σC σ' : SB → ℕ → Rg D}
  (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (hA : PA D κ σ σA)
  (hAf : ∀ b, b ≠ .mpk2 → b ≠ .ct2 → b ≠ .x1 → b ≠ .hs0 → b ≠ .hs1 → b ≠ .hbz → σA b = σ b)
  (hC : PCt D κ Sw xb κ σA σC) (hD : PDt D κ D.b σC σ')

include hV hA hC hD in
theorem vm_B0 (col : BCol (Wb D) D.K) :
    σ' .mpk2 (bIdx col) = (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.B 0 col := by
  have hb := bIdx_lt col
  simp only [nBC] at hb
  rw [hD.mfr _ (Or.inl (by lom)), hC.mfr _ (Or.inl (by lom)) (Or.inl (by lom)), hA.m1 _ (by lom),
    hV.iaB]
  cases col <;> rfl

include hV hA hC hD in
theorem vm_B1 (col : BCol (Wb D) D.K) :
    σ' .mpk2 (BC D + bIdx col) = (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.B 1 col := by
  have hb := bIdx_lt col
  simp only [nBC] at hb
  rw [hD.mfr _ (Or.inl (by lom)), hC.mfr _ (Or.inl (by lom)) (Or.inl (by lom)), hA.m2 _ (by lom),
    hV.b2]
  cases col <;> rfl

include hV hA hC hD in
theorem vm_H0 (j : Jh D) (col : Col D.K) :
    σ' .mpk2 (EncRun.oH D + jIdx j * M4 D + colIdx col) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.H j 0 col := by
  have hk := jIdx_lt j
  have hc := Arch.colIdx_lt col
  simp only [nJ2, nC2] at hk hc
  have h1 := lt_blk (n := M4 D) (c := colIdx col) hk (by lom)
  rw [hD.mfr _ (Or.inl (by lom)), hC.mfr _ (Or.inl (by lom)) (Or.inl (by lom)),
    hA.m3 _ hk _ hc, hV.iaH]
  rfl

include hV hA hC hD in
theorem vm_H1 (j : Jh D) (col : Col D.K) :
    σ' .mpk2 (EncRun.oH D + C2 D + jIdx j * M4 D + colIdx col) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.H j 1 col := by
  have hk := jIdx_lt j
  have hc := Arch.colIdx_lt col
  simp only [nJ2, nC2] at hk hc
  have h1 := lt_blk (n := M4 D) (c := C2 D + colIdx col) hk (by lom)
  rw [hD.mfr _ (Or.inl (by lor)), hC.mfr _ (Or.inl (by lor)) (Or.inl (by lor)),
    hA.m4 _ hk _ hc, hV.h2]
  rfl

include hV hA hC hD in
theorem vm_d0 : σ' .mpk2 (EncRun.od D κ) = (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.d 0 := by
  rw [hD.mfr _ (Or.inr (by lom)), hC.mfr _ (Or.inr (by lom)) (Or.inr (by lom)), hA.m5, hV.iad]
  rfl

include hV hA hC hD in
theorem vm_d1 : σ' .mpk2 (EncRun.od D κ + 1) = (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.d 1 := by
  rw [hD.mfr _ (Or.inr (by lom)), hC.mfr _ (Or.inr (by lom)) (Or.inr (by lom)), hA.m6, hV.d2]
  rfl

include hV hA in
theorem vm_hs0 {r : ℕ} (hr : r < nP D κ) (i : PrI (setting D) (Pos κ)) (hi : (prL D κ).idxOf i = r) :
    σA .hs0 r = hpOf (redPub inst B2 H2 d2).Bb zr i 0 := by
  rw [hA.h0 _ hr, ← hi, hs_view0 hV]

include hV hA in
theorem vm_hs1 {r : ℕ} (hr : r < nP D κ) (i : PrI (setting D) (Pos κ)) (hi : (prL D κ).idxOf i = r) :
    σA .hs1 r = hpOf (redPub inst B2 H2 d2).Bb zr i 1 := by
  rw [hA.h1 _ hr, ← hi, hs_view1 hV]

include hV hA in
theorem vm_e10 : σA .e10 0 = 1 ∧ σA .e10 1 = 0 := by
  rw [hA.keep .e10 (by simp)]; exact hV.e10

include hV hA in
theorem vm_e01 : σA .e01 0 = 0 ∧ σA .e01 1 = 1 := by
  rw [hA.keep .e01 (by simp)]; exact hV.e01

include hV hA in
theorem vm_aV (t : Pos κ) (col : Col D.K) :
    aV D Sw (xb t) t σA (colIdx col) = (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.a t col := by
  have hc := Arch.colIdx_lt col
  simp only [nC2] at hc
  have h1 := lt_blk (n := C2 D) (c := colIdx col) t.isLt hc
  unfold aV
  rw [vm_hs0 hV hA (by lom) (.inl (t, col)) (idxOf_ein D κ t col), sgF_eq, scaleGF_col,
    eG0 (vm_e10 hV hA)]
  rfl

include hV hA hC hD in
theorem vm_a (t : Pos κ) (col : Col D.K) :
    σ' .mpk2 (EncRun.oa D + t * C2 D + colIdx col) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.a t col := by
  have hc := Arch.colIdx_lt col
  simp only [nC2] at hc
  have h1 := lt_blk (n := C2 D) (c := colIdx col) t.isLt hc
  rw [hD.mfr _ (Or.inl (by lom)), hC.ma _ t.isLt _ hc, vm_aV hV hA]

include hV hA hC hD in
theorem vm_A00 (col : Col D.K) :
    σ' .mpk2 (EncRun.oA0 D κ + colIdx col) = (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.A0 0 col := by
  have hc := Arch.colIdx_lt col
  simp only [nC2] at hc
  rw [hD.mfr _ (Or.inl (by lom)), hC.mfr _ (Or.inr (by lom)) (Or.inl (by lom)), hA.m7 _ hc,
    ← idxOf_r0 D κ col, hs_view0 hV, hV.g0]
  rfl

include hV hA hC hD in
theorem vm_A01 (col : Col D.K) :
    σ' .mpk2 (EncRun.oA0 D κ + C2 D + colIdx col) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.A0 1 col := by
  have hc := Arch.colIdx_lt col
  simp only [nC2] at hc
  rw [hD.mfr _ (Or.inl (by lom)), hC.mfr _ (Or.inr (by lom)) (Or.inl (by lom)), hA.m8 _ hc,
    ← idxOf_r0 D κ col, hs_view1 hV, hV.g1]
  rfl

include hV hA hAf in
theorem vm_cV (t : Pos κ) (col : Col D.K) :
    cV D Sw (xb t) t σA (colIdx col) =
      cb2 Sw (redPub inst B2 H2 d2) (fun t : Pos κ => xb t) zr (redCore inst B2 H2 d2) fl t col := by
  have hc := Arch.colIdx_lt col
  simp only [nC2] at hc
  have h1 := lt_blk (n := C2 D) (c := colIdx col) t.isLt hc
  unfold cV
  have hb : σA .hbz (t * C2 D + colIdx col) =
      ∑ w : Wb D, (inst.vB (.inl w) + B2 (.inl w)) * bitVal (zr (.inl (t, col)) w) := by
    rw [hA.hb _ (by lom), ← idxOf_ein D κ t col, hsum_view hV]
    refine Finset.sum_congr rfl fun w _ => ?_
    rw [show (w : ℕ) = bIdx (.inl w : BCol (Wb D) D.K) from rfl, hV.ivB, hV.b2]; rfl
  rw [vm_hs1 hV hA (by lom) (.inl (t, col)) (idxOf_ein D κ t col), hb, hp_view1,
    Nat.add_assoc, hA.c6 _ h1, ← Nat.add_assoc, hV.ei, sgF_eq, scaleGF_col,
    eG1 (vm_e01 hV hA)]
  have e : (redPub inst B2 H2 d2).Bb 1 - (fun w => (redCore inst B2 H2 d2).1 (.inl w)) =
      fun w => B2 (.inl w) - (inst.vB (.inl w) + B2 (.inl w)) := rfl
  show _ = ((redPub inst B2 H2 d2).Bb 1 - fun w => (redCore inst B2 H2 d2).1 (.inl w)) ⬝ᵥ
      bv (zr (.inl (t, col))) + fl.2.1 t col +
      (setting D).E.X ^ (Sw * xb t) * (setting D).G 1 col
  rw [e]
  simp only [dotProduct, bv, sub_mul, Finset.sum_sub_distrib]
  rfl

include hV hA hAf in
theorem vm_CmV (t : Pos κ) (a : Fin 2) (j : Col D.K) :
    CmV D Sw (xb t) t σA (a * C2 D + colIdx j) =
      cinMat ((viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.a t)
        (cb2 Sw (redPub inst B2 H2 d2) (fun t : Pos κ => xb t) zr (redCore inst B2 H2 d2) fl t) a j := by
  have hj := Arch.colIdx_lt j
  simp only [nC2] at hj
  unfold CmV
  rcases a with ⟨_ | _ | _, ha⟩
  · rw [show ((⟨0, ha⟩ : Fin 2) : ℕ) * C2 D + colIdx j = colIdx j by simp, if_pos hj,
      vm_aV hV hA]; rfl
  · rw [show ((⟨1, ha⟩ : Fin 2) : ℕ) * C2 D + colIdx j = C2 D + colIdx j by simp,
      if_neg (by omega), Nat.add_sub_cancel_left, vm_cV hV hA hAf]; rfl
  · omega

include hV hA hAf hC hD in
theorem vm_Ain0 (t : Pos κ) (j ri c : Col D.K) :
    σ' .mpk2 (EncRun.oAin D κ + t * AD D + cdIdx j ri c) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.Ain t (ri.1, j, ri.2) 0 c := by
  have hq := cdIdx_lt' D j ri c
  have h1 := lt_blk (n := AD D) (c := cdIdx j ri c) t.isLt (by lor)
  have h2 := lt_blk (n := CD D) (c := cdIdx j ri c) t.isLt hq
  rw [hD.mfr _ (Or.inl (by lom)), hC.mi0 _ t.isLt _ hq,
    vm_hs0 hV hA (by lom) _ (idxOf_in D κ t j ri c), sgF_eq]
  unfold VAV
  rw [giF_eq, scaleGF_cd, vm_CmV hV hA hAf, eG0 (vm_e10 hV hA)]
  rfl

include hV hA hAf hC hD in
theorem vm_Ain1 (t : Pos κ) (j ri c : Col D.K) :
    σ' .mpk2 (EncRun.oAin D κ + t * AD D + CD D + cdIdx j ri c) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.Ain t (ri.1, j, ri.2) 1 c := by
  have hq := cdIdx_lt' D j ri c
  have h1 := lt_blk (n := AD D) (c := CD D + cdIdx j ri c) t.isLt (by lor)
  have h2 := lt_blk (n := CD D) (c := cdIdx j ri c) t.isLt hq
  rw [hD.mfr _ (Or.inl (by lor)), hC.mi1 _ t.isLt _ hq,
    vm_hs1 hV hA (by lom) _ (idxOf_in D κ t j ri c), sgF_eq]
  unfold VAV
  rw [giF_eq, scaleGF_cd, vm_CmV hV hA hAf, eG1 (vm_e01 hV hA)]
  rfl

include hV hA hC in
theorem vm_Ha (j : Jh D) (col : Col D.K) :
    σC .mpk2 (EncRun.oH D + jIdx j * M4 D + colIdx col) = inst.aH j col := by
  have hk := jIdx_lt j
  have hc := Arch.colIdx_lt col
  simp only [nJ2, nC2] at hk hc
  have h1 := lt_blk (n := M4 D) (c := colIdx col) hk (by lom)
  rw [hC.mfr _ (Or.inl (by lom)) (Or.inl (by lom)), hA.m3 _ hk _ hc, hV.iaH]

include hV hA hC in
theorem vm_Hb (j : Jh D) (col : Col D.K) :
    σC .mpk2 (EncRun.oH D + C2 D + jIdx j * M4 D + colIdx col) = H2 j col := by
  have hk := jIdx_lt j
  have hc := Arch.colIdx_lt col
  simp only [nJ2, nC2] at hk hc
  have h1 := lt_blk (n := M4 D) (c := C2 D + colIdx col) hk (by lom)
  rw [hC.mfr _ (Or.inl (by lor)) (Or.inl (by lor)), hA.m4 _ hk _ hc, hV.h2]

include hV hA hC in
theorem vm_h (j : Jh D) (col : Col D.K) :
    σC .ct2 (EncRun.ch D + jIdx j * C2 D + colIdx col) =
      inst.vH j col - (setting D).G 1 col + H2 j col := by
  have hk := jIdx_lt j
  have hc := Arch.colIdx_lt col
  simp only [nJ2, nC2] at hk hc
  have h1 := lt_blk (n := C2 D) (c := colIdx col) hk hc
  rw [hC.cfr _ (Or.inl (by lom)) (Or.inl (by lom)), hA.c2 _ hk _ hc, hV.ivH, hV.g1, hV.h2]

include hV hA hC in
theorem vm_GcV (t : Fin D.b) (a : Fin 2) (j : Col D.K) :
    GcV D t σC (a * C2 D + colIdx j) =
      autGC (helperMap D) (redPub inst B2 H2 d2).H (redCore inst B2 H2 d2).2.1 t a j := by
  have hj := Arch.colIdx_lt j
  simp only [nC2] at hj
  unfold GcV
  have e1 : ∀ r, oD1 D t + r = EncRun.oH D + jIdx ((t, 1) : Jh D) * M4 D + r := fun r => by
    simp only [oD1, jIdx, Fin.val_one]; ring
  rcases a with ⟨_ | _ | _, ha⟩
  · rw [show ((⟨0, ha⟩ : Fin 2) : ℕ) * C2 D + colIdx j = colIdx j by simp, if_pos hj, e1,
      vm_Ha hV hA hC, sgA_eq]
    show _ = (setting D).E.σ ((setting D).kf t) (inst.aH (t, 1) j) -
      if (⟨0, ha⟩ : Fin 2) = 1 then _ else 0
    split_ifs with h
    · exact absurd (congrArg Fin.val h) (by simp)
    · exact (sub_zero _).symm
  · rw [show ((⟨1, ha⟩ : Fin 2) : ℕ) * C2 D + colIdx j = C2 D + colIdx j by simp,
      if_neg (by omega), Nat.add_sub_cancel_left, e1,
      show EncRun.oH D + jIdx ((t, 1) : Jh D) * M4 D + (C2 D + colIdx j) =
        EncRun.oH D + C2 D + jIdx ((t, 1) : Jh D) * M4 D + colIdx j by ring,
      vm_Hb hV hA hC,
      show oD2 D t + colIdx j = EncRun.ch D + jIdx ((t, 1) : Jh D) * C2 D + colIdx j by
        simp only [oD2, jIdx, Fin.val_one]; ring,
      vm_h hV hA hC, sgA_eq, sgA_eq]
    show _ = (setting D).E.σ ((setting D).kf t) (H2 (t, 1) j) -
      if (⟨1, ha⟩ : Fin 2) = 1 then
        (setting D).E.σ ((setting D).kf t) (inst.vH (t, 1) j - (setting D).G 1 j + H2 (t, 1) j)
      else 0
    split_ifs with h
    · rfl
    · exact absurd (Fin.ext rfl) h
  · omega

include hV hA hAf hC hD in
theorem vm_Aaut0 (t : Fin D.b) (j ri c : Col D.K) :
    σ' .mpk2 (EncRun.oAaut D κ + t * AD D + cdIdx j ri c) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.Aaut t (ri.1, j, ri.2) 0 c := by
  have hq := cdIdx_lt' D j ri c
  have h2 := lt_blk (n := CD D) (c := cdIdx j ri c) t.isLt hq
  rw [hD.m0 _ t.isLt _ hq, hC.keep .hs0 rfl, hC.keep .e10 rfl,
    vm_hs0 hV hA (by lom) _ (idxOf_aut D κ t j ri c), sgF_eq, sgA_eq]
  unfold VDV
  rw [giF_eq, scaleGF_cd, vm_GcV hV hA hC, eG0 (vm_e10 hV hA)]
  rfl

include hV hA hAf hC hD in
theorem vm_Aaut1 (t : Fin D.b) (j ri c : Col D.K) :
    σ' .mpk2 (EncRun.oAaut D κ + t * AD D + CD D + cdIdx j ri c) =
      (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1.Aaut t (ri.1, j, ri.2) 1 c := by
  have hq := cdIdx_lt' D j ri c
  have h2 := lt_blk (n := CD D) (c := cdIdx j ri c) t.isLt hq
  rw [hD.m1 _ t.isLt _ hq, hC.keep .hs1 rfl, hC.keep .e01 rfl,
    vm_hs1 hV hA (by lom) _ (idxOf_aut D κ t j ri c), sgF_eq, sgA_eq]
  unfold VDV
  rw [giF_eq, scaleGF_cd, vm_GcV hV hA hC, eG1 (vm_e01 hV hA)]
  rfl

end Blocks

/-! ### The whole buffer -/

/-- **The final public-key buffer lists the view's public key.** -/
theorem view_mpk {D : Dims} {κ Sw : ℕ} {xb : ℕ → ℕ} {inst : CircInst (setting D) (Wb D) (Jh D)}
    {B2 : BCol (Wb D) (setting D).τ → Rg D} {H2 : Jh D → Col (setting D).τ → Rg D} {d2 : Rg D}
    {fl : FloodV (setting D) (Pos κ)} {zr : PrI (setting D) (Pos κ) → Wb D → Bool}
    {σ σ' : SB → ℕ → Rg D} (_hK : 0 < D.K) (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ)
    (hF : DetFacts D κ Sw xb σ σ') :
    ∀ i < EncRun.P D κ, σ' .mpk2 i = (mpkList (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1).getD i 0 := by
  obtain ⟨σA, σC, hA, hAf, hC, hD⟩ := hF.ex
  set m := (viewOf D κ Sw xb inst B2 H2 d2 fl zr).1 with hm
  intro i hi
  by_cases h1 : i < BC D
  · obtain ⟨col, rfl⟩ := exists_bIdx D h1
    rw [vm_B0 hV hA hC hD, ← getD_mpkList_B m 0 col]; congr 1; simp
  by_cases h2 : i < EncRun.oH D
  · obtain ⟨col, hcol⟩ := exists_bIdx D (show i - BC D < BC D by lom)
    rw [show i = BC D + bIdx col by lom, vm_B1 hV hA hC hD, ← getD_mpkList_B m 1 col]
    congr 1; simp [nBC, BC]
  by_cases h3 : i < EncRun.oa D
  · obtain ⟨k, hk, q, hq, hi'⟩ := exists_blk (show i - EncRun.oH D < J2 D * M4 D by lom)
    obtain ⟨t, ht, n, hn, rfl⟩ := exists_blk (show k < D.b * 2 by simp only [J2] at hk; lom)
    obtain ⟨a, ha, c, hc, rfl⟩ := exists_blk (show q < 2 * C2 D by lom)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    have hj : jIdx ((⟨t, ht⟩, ⟨n, hn⟩) : Jh D) = t * 2 + n := rfl
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [show i = EncRun.oH D + jIdx ((⟨t, ht⟩, ⟨n, hn⟩) : Jh D) * M4 D + colIdx col by
          rw [hj]; lor, vm_H0 hV hA hC hD, ← getD_mpkList_H m _ 0 col]
      congr 1; posr
    · rw [show i = EncRun.oH D + C2 D + jIdx ((⟨t, ht⟩, ⟨n, hn⟩) : Jh D) * M4 D + colIdx col by
          rw [hj]; lor, vm_H1 hV hA hC hD, ← getD_mpkList_H m _ 1 col]
      congr 1; posr
  by_cases h4 : i < EncRun.oA0 D κ
  · obtain ⟨t, ht, c, hc, hi'⟩ := exists_blk (show i - EncRun.oa D < κ * C2 D by lom)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    rw [show i = EncRun.oa D + ((⟨t, ht⟩ : Pos κ) : ℕ) * C2 D + colIdx col by simp only; lom,
      vm_a hV hA hC hD, ← getD_mpkList_a m _ col]
    congr 1
  by_cases h5 : i < EncRun.oAin D κ
  · obtain ⟨a, ha, c, hc, hi'⟩ := exists_blk (show i - EncRun.oA0 D κ < 2 * C2 D by lom)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [show i = EncRun.oA0 D κ + colIdx col by lom, vm_A00 hV hA hC hD,
        ← getD_mpkList_A0 m 0 col]
      congr 1; posr
    · rw [show i = EncRun.oA0 D κ + C2 D + colIdx col by lom, vm_A01 hV hA hC hD,
        ← getD_mpkList_A0 m 1 col]
      congr 1; posr
  by_cases h6 : i < EncRun.oAaut D κ
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - EncRun.oAin D κ < κ * AD D by lom)
    obtain ⟨a, ha, q', hq', rfl⟩ := exists_blk (show q < 2 * CD D by lor)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq'
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [show i = EncRun.oAin D κ + ((⟨t, ht⟩ : Pos κ) : ℕ) * AD D + cdIdx j ri col by
          simp only; lor, vm_Ain0 hV hA hAf hC hD, ← getD_mpkList_Ain m _ 0 j ri col]
      congr 1; posr
    · rw [show i = EncRun.oAin D κ + ((⟨t, ht⟩ : Pos κ) : ℕ) * AD D + CD D + cdIdx j ri col by
          simp only; lor, vm_Ain1 hV hA hAf hC hD, ← getD_mpkList_Ain m _ 1 j ri col]
      congr 1; posr
  by_cases h7 : i < EncRun.od D κ
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - EncRun.oAaut D κ < D.b * AD D by lom)
    obtain ⟨a, ha, q', hq', rfl⟩ := exists_blk (show q < 2 * CD D by lor)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq'
    rcases (show a = 0 ∨ a = 1 by omega) with rfl | rfl
    · rw [show i = EncRun.oAaut D κ + ((⟨t, ht⟩ : Fin D.b) : ℕ) * AD D + cdIdx j ri col by
          simp only; lor, vm_Aaut0 hV hA hAf hC hD, ← getD_mpkList_Aaut m _ 0 j ri col]
      congr 1; posr
    · rw [show i = EncRun.oAaut D κ + ((⟨t, ht⟩ : Fin D.b) : ℕ) * AD D + CD D + cdIdx j ri col by
          simp only; lor, vm_Aaut1 hV hA hAf hC hD, ← getD_mpkList_Aaut m _ 1 j ri col]
      congr 1; posr
  by_cases h8 : i = EncRun.od D κ
  · subst h8
    rw [vm_d0 hV hA hC hD, ← getD_mpkList_d0 m]; congr 1; posr
  · rw [show i = EncRun.od D κ + 1 by lor, vm_d1 hV hA hC hD, ← getD_mpkList_d1 m]
    congr 1; posr

end AdvancedCryptography.ExpLUT.Red.Oracle

end
