import PE.ExpLUT.ReductionOracleSelMidIdx

/-!
# The middle of `sel`: the final ciphertext buffer is the view's ciphertext

From `ViewHyp` and `DetFacts`, the buffer `ct2` after the deterministic part lists the ring
elements of the ciphertext of `view2 … (redPub …) … (redCore …)` (`view_ct`). Each block of `ct2`
is followed through the facts `PA`, `PCt` and `PDt`; the hash sums over the rows of `Z2` are the
dot products `b̄ · zr i` at the positions `(prL D κ).idxOf i` of the programming rows.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

/-! ### The hash sums -/

section Main

variable {D : Dims} {κ : ℕ} {inst : CircInst (setting D) (Wb D) (Jh D)}
  {B2 : BCol (Wb D) (setting D).τ → Rg D} {H2 : Jh D → Col (setting D).τ → Rg D} {d2 : Rg D}
  {fl : FloodV (setting D) (Pos κ)} {zr : PrI (setting D) (Pos κ) → Wb D → Bool}
  {σ : SB → ℕ → Rg D}

/-- A hash sum over the row of `Z2` of a programming index is a dot product with `zr`. -/
private theorem vc_hsum (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) {f : ℕ → Rg D} {g : Wb D → Rg D}
    (hf : ∀ w : Wb D, f w = g w) (i : PrI (setting D) (Pos κ)) {p : ℕ}
    (hp : (prL D κ).idxOf i = p) : hsum D f (σ .Z2) p = g ⬝ᵥ bv (zr i) := by
  subst hp
  show _ = ∑ w : Wb D, g w * bitVal (zr i w)
  unfold hsum
  rw [Finset.sum_range]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [hf w, hV.z i w]

private theorem vc_bbar (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (w : Wb D) :
    σ .ivB w + σ .mpk2 (BC D + w) = (redCore inst B2 H2 d2).1 (.inl w) := by
  have e1 : σ .ivB w = inst.vB (.inl w) := hV.ivB (.inl w)
  have e2 : σ .mpk2 (BC D + w) = B2 (.inl w) := hV.b2 (.inl w)
  rw [e1, e2]; rfl

private theorem vc_b2 (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (w : Wb D) :
    σ .mpk2 (BC D + w) = (redPub inst B2 H2 d2).Bb 1 w := hV.b2 (.inl w)

private theorem vc_e01 (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (a : Fin 2) :
    σ .e01 a = if (1 : Fin 2) = a then 1 else 0 := by
  fin_cases a
  · exact hV.e01.1
  · exact hV.e01.2

private theorem vc_sgA (t : ℕ) (x : Rg D) :
    sgA D t x = (setting D).E.σ ((setting D).kf t) x := by
  rw [sigma_kf, sgA, expOf]; simp

/-- **The final `ct2` lists the ciphertext of the view.** -/
theorem view_ct {D : Dims} {κ Sw : ℕ} {xb : ℕ → ℕ} {inst B2 H2 d2 fl zr} {σ σ' : SB → ℕ → Rg D}
    (_hK : 0 < D.K) (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (hF : DetFacts D κ Sw xb σ σ') :
    ∀ i < EncRun.Cc D κ, σ' .ct2 i = (ctList (viewOf D κ Sw xb inst B2 H2 d2 fl zr).2).getD i 0 := by
  obtain ⟨σA, σC, hA, -, hC, hD⟩ := hF.ex
  intro i hi
  set ct := (viewOf D κ Sw xb inst B2 H2 d2 fl zr).2 with hct
  have kz : σC .hbz = σA .hbz := hC.keep .hbz rfl
  by_cases h1 : i < Arch.ch D
  · obtain ⟨col, rfl⟩ := exists_bIdx D h1
    rw [hD.cfr _ (Or.inl (by lay)), hC.cfr _ (Or.inl (by lay)) (Or.inl (by lay)), hA.c1 _ h1,
      hV.ivB col, hV.b2 col, getD_ctList_b]
    rfl
  by_cases h2 : i < Arch.cca D
  · obtain ⟨k, hk, c, hc, hq⟩ := exists_blk (show i - Arch.ch D < J2 D * C2 D by lay)
    obtain ⟨t, ht, n, hn, rfl⟩ := exists_blk (show k < D.b * 2 by simp only [J2] at hk; lay)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    set j : Jh D := (⟨t, ht⟩, ⟨n, hn⟩)
    have hj : jIdx j = t * 2 + n := rfl
    have hi' : i = Arch.ch D + jIdx j * C2 D + colIdx col := by rw [hj]; lay
    have hjl : jIdx j < J2 D := by rw [hj]; simp only [J2]; omega
    subst hi'
    rw [hD.cfr _ (Or.inl (by lay)), hC.cfr _ (Or.inl (by lay)) (Or.inl (by lay)),
      hA.c2 _ hjl _ (colIdx_lt col), hV.ivH j col, hV.g1 col, hV.h2 j col]
    have e := getD_ctList_h ct j col
    rw [e]
    rfl
  by_cases h3 : i < Arch.ccb D
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - Arch.cca D < D.b * CD D by lay)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq
    have hi2 : i = Arch.cca D + t * CD D + cdIdx j ri col := by lay
    subst hi2
    have hq' := cdIdx_lt j ri col
    have hr : t * CD D + cdIdx j ri col < D.b * CD D := mul_add_lt_mul ht hq'
    have e5 := hA.c5 _ hr
    rw [← Nat.add_assoc] at e5
    rw [hD.ca t ht _ hq', kz, hC.cfr _ (Or.inl (by lay)) (Or.inl (by lay)),
      hA.hb _ (by simp only [nP]; omega), e5,
      hV.ea ⟨t, ht⟩ j ri col,
      vc_hsum hV (vc_bbar hV) _ (idxOf_aut D κ ⟨t, ht⟩ j ri col), vc_sgA]
    have e := getD_ctList_caut ct ⟨t, ht⟩ j ri col
    rw [e]
    rfl
  by_cases h4 : i < Arch.cci D κ
  · obtain ⟨t, ht, c, hc, hi'⟩ := exists_blk (show i - Arch.ccb D < κ * C2 D by lay)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    have hi2 : i = Arch.ccb D + t * C2 D + colIdx col := by lay
    subst hi2
    have hr : t * C2 D + colIdx col < κ * C2 D := mul_add_lt_mul ht hc
    have e6 := hA.c6 _ hr
    rw [← Nat.add_assoc] at e6
    have ke : σA .e01 = σ .e01 := hA.keep .e01 (by simp)
    have hP : t * C2 D + colIdx col < nP D κ := by simp only [nP, oAu, oIn, oR0]; omega
    rw [hD.cfr _ (Or.inr (by lay)), hC.cb t ht _ hc, cV, hA.h1 _ hP, hA.hb _ hP, e6, ke,
      hV.ei ⟨t, ht⟩ col, vc_hsum hV (vc_b2 hV) _ (idxOf_ein D κ ⟨t, ht⟩ col),
      vc_hsum hV (vc_bbar hV) _ (idxOf_ein D κ ⟨t, ht⟩ col)]
    have e := getD_ctList_cinBot ct ⟨t, ht⟩ col
    rw [e]
    show _ = ((redPub inst B2 H2 d2).Bb 1 - fun w => (redCore inst B2 H2 d2).1 (.inl w)) ⬝ᵥ
        bv (zr (.inl (⟨t, ht⟩, col))) + fl.2.1 ⟨t, ht⟩ col +
        (setting D).E.X ^ (Sw * xb t) * (setting D).G 1 col
    rw [sub_dotProduct, X_eq, G_eq]
    have hc2 := colIdx_lt col
    unfold sgF
    rw [Nat.div_eq_of_lt hc2, Nat.mod_eq_of_lt hc2, colIdx_div col, colIdx_mod col,
      vc_e01 hV]
    show _ + monoX D.N ^ (Sw * xb t) * _ * _ = _
    split_ifs <;> ring
  by_cases h5 : i < Arch.cc0 D κ
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - Arch.cci D κ < κ * CD D by lay)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq
    have hi2 : i = Arch.cci D κ + t * CD D + cdIdx j ri col := by lay
    subst hi2
    have hq' := cdIdx_lt j ri col
    have hr : t * CD D + cdIdx j ri col < κ * CD D := mul_add_lt_mul ht hq'
    have e7 := hA.c7 _ hr
    rw [← Nat.add_assoc] at e7
    rw [hD.cfr _ (Or.inr (by lay)), hC.ci t ht _ hq', hA.hb _ (by simp only [nP, oAu, oIn]; omega),
      e7, hV.ed ⟨t, ht⟩ j ri col,
      vc_hsum hV (vc_bbar hV) _ (idxOf_in D κ ⟨t, ht⟩ j ri col)]
    have e := getD_ctList_cin ct ⟨t, ht⟩ j ri col
    rw [e]
    rfl
  by_cases h6 : i < Arch.ccm D κ
  · obtain ⟨col, hcol⟩ := exists_colIdx D (show i - Arch.cc0 D κ < C2 D by lay)
    have hi2 : i = Arch.cc0 D κ + colIdx col := by lay
    subst hi2
    have hc := colIdx_lt col
    rw [hD.cfr _ (Or.inr (by lay)), hC.cfr _ (Or.inr (by lay)) (Or.inr (by lay)), hA.c4 _ hc,
      hV.e0 col, vc_hsum hV (vc_bbar hV) _ (idxOf_r0 D κ col)]
    have e := getD_ctList_c0 ct col
    rw [e]
    rfl
  have hi2 : i = Arch.ccm D κ := by lay
  subst hi2
  rw [hD.cfr _ (Or.inr (by lay)), hC.cfr _ (Or.inr (by lay)) (Or.inr (by lay)), hA.c3, hV.ivd,
    hV.d2]
  have e := getD_ctList_cm ct
  rw [e]
  rfl

end Main

end AdvancedCryptography.ExpLUT.Red.Oracle

end
