import PE.ExpLUT.ReductionOracleSelMidViewDefs

/-!
# The middle of `sel`: the final ciphertext buffer is the view's ciphertext

From `ViewHyp` and `DetFacts`, the buffer `ct2` after the deterministic part lists the ring
elements of the ciphertext of `view2 … (redPub …) … (redCore …)` (`view_ct`). Each block of `ct2`
is followed through the facts `PA`, `PCt` and `PDt`; the hash sums over the rows of `Z2` are the
dot products `b̄ · zr i` at the positions `(prL D κ).idxOf i` of the programming rows.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

/-! ### Positions of the programming rows -/

section Generic

variable {α β : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

private theorem vc_idxOf_append_left {l₁ l₂ : List α} {a : α} (ha : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := by
  rw [List.idxOf_append]; simp [ha]

private theorem vc_idxOf_append_right {l₁ l₂ : List α} {a : α} (ha : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := by
  rw [List.idxOf_append]; simp [ha, Nat.add_comm]

private theorem vc_idxOf_map_eq {f : α → β}
    (hf : Function.Injective f) {l : List α} {a : α} {y : β}
    (hy : f a = y) : (l.map f).idxOf y = l.idxOf a := by
  subst hy
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · have : ¬ f x = f a := fun e => h (hf e)
      simp [h, this, ih]

private theorem vc_mem_prodL {l₁ : List α} {l₂ : List β} {a : α} {b : β} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (a, b) ∈ prodL l₁ l₂ :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩

private theorem vc_length_prodL (l₁ : List α) (l₂ : List β) :
    (prodL l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodL]
  | cons x xs ih =>
    simp only [prodL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]; ring

private theorem vc_idxOf_prodL {l₁ : List α}
    {l₂ : List β} {a : α} {b : β} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (prodL l₁ l₂).idxOf (a, b) = l₁.idxOf a * l₂.length + l₂.idxOf b := by
  induction l₁ with
  | nil => simp at ha
  | cons x xs ih =>
    have e : prodL (x :: xs) l₂ = l₂.map (x, ·) ++ prodL xs l₂ := by
      simp only [prodL, List.flatMap_cons]
    rw [e]
    by_cases h : x = a
    · subst h
      rw [vc_idxOf_append_left (List.mem_map.2 ⟨b, hb, rfl⟩),
        vc_idxOf_map_eq (Prod.mk_right_injective x) rfl, List.idxOf_cons_self]
      simp
    · have hn : (a, b) ∉ l₂.map (x, ·) := by
        intro hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; exact h (congrArg Prod.fst he)
      have ha' : a ∈ xs := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm h
        · exact e
      have hx : (x == a) = false := by simpa using h
      rw [vc_idxOf_append_right hn, ih ha', List.length_map, List.idxOf_cons, hx]
      simp only [Bool.false_eq_true, ite_false]
      ring

private theorem vc_notMem_map_of {f : α → β} {l : List α} {y : β} (h : ∀ a, f a ≠ y) : y ∉ l.map f :=
  fun hm => by obtain ⟨a, _, e⟩ := List.mem_map.1 hm; exact h a e

end Generic

variable (D : Dims) (κ : ℕ)

/-- Instance search does not find this one by itself (the nesting is too deep). -/
private instance vc_lawfulPrI : LawfulBEq (PrI (setting D) (Pos κ)) :=
  @Sum.instLawfulBEq _ _ _ _ inferInstance
    (@Sum.instLawfulBEq _ _ _ _ inferInstance (@Sum.instLawfulBEq _ _ _ _ inferInstance inferInstance))

private theorem vc_idxOf_fins (n : ℕ) (i : Fin n) : (fins n).idxOf i = i := by
  have h := (List.nodup_finRange n).idxOf_getElem i.val (by simp)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
  exact h

private theorem vc_mem_cols' (c : Col D.K) : c ∈ cols (setting D).τ :=
  vc_mem_prodL (List.mem_finRange _) (List.mem_finRange _)

private theorem vc_length_cols' : (cols (setting D).τ).length = C2 D := by
  show (prodL (fins 2) (fins D.K)).length = _
  rw [vc_length_prodL, List.length_finRange, List.length_finRange, C2]

private theorem vc_idxOf_cols (c : Col D.K) : (cols (setting D).τ).idxOf c = colIdx c := by
  obtain ⟨r, i⟩ := c
  show (prodL (fins 2) (fins D.K)).idxOf (r, i) = _
  rw [vc_idxOf_prodL (List.mem_finRange _) (List.mem_finRange _), vc_idxOf_fins, vc_idxOf_fins,
    List.length_finRange]
  rfl

private theorem vc_mem_digs' (j ri : Col D.K) : ((ri.1, j, ri.2) : Dig (setting D).τ) ∈ digs D :=
  List.mem_map.2 ⟨(j, ri), vc_mem_prodL (vc_mem_cols' D j)
    (vc_mem_prodL (List.mem_finRange _) (List.mem_finRange _)), rfl⟩

private theorem vc_length_digs' : (digs D).length = C2 D * C2 D := by
  unfold digs
  rw [List.length_map, vc_length_prodL, vc_length_prodL, vc_length_cols', List.length_finRange,
    List.length_finRange, C2, setting_τ]

private theorem vc_idxOf_digs (j ri : Col D.K) :
    (digs D).idxOf ((ri.1, j, ri.2) : Dig (setting D).τ) = colIdx j * C2 D + colIdx ri := by
  unfold digs
  refine (vc_idxOf_map_eq (l := prodL (cols (setting D).τ) (prodL (fins 2) (fins (setting D).τ)))
    (f := fun p => ((p.2.1, p.1, p.2.2) : Dig (setting D).τ)) (a := (j, ri)) ?_ rfl).trans ?_
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3; rfl
  refine (vc_idxOf_prodL (a := (j : Col (setting D).τ)) (b := (ri : Fin 2 × Fin (setting D).τ))
    (vc_mem_cols' D j) (vc_mem_prodL (List.mem_finRange _) (List.mem_finRange _))).trans ?_
  have e2 : (prodL (fins 2) (fins (setting D).τ)).idxOf (ri : Fin 2 × Fin (setting D).τ) =
      colIdx ri := vc_idxOf_cols D ri
  have e3 : (prodL (fins 2) (fins (setting D).τ)).length = C2 D := vc_length_cols' D
  rw [vc_idxOf_cols]
  exact congrArg₂ (· + ·) (congrArg _ e3) e2

private theorem vc_length_einL : (einL D κ).length = κ * C2 D := by
  rw [einL, vc_length_prodL, List.length_finRange, vc_length_cols']

private theorem vc_length_edinL : (edinL D κ).length = κ * CD D := by
  rw [edinL, vc_length_prodL, vc_length_prodL, List.length_finRange, vc_length_cols', vc_length_digs']
  simp only [CD, C2]; ring

private theorem vc_prL_eq' : prL D κ = (einL D κ).map Sum.inl ++
    ((cols (setting D).τ).map (fun c => Sum.inr (Sum.inl c)) ++
      ((edinL D κ).map (fun p => Sum.inr (Sum.inr (Sum.inl p))) ++
        (eautL D).map (fun p => Sum.inr (Sum.inr (Sum.inr p))))) := by
  unfold prL; simp only [List.append_assoc]

private theorem vc_idxOf_ein (t : Pos κ) (c : Col D.K) :
    (prL D κ).idxOf (.inl (t, c)) = t * C2 D + colIdx c := by
  have hm : ((t, c) : Pos κ × Col (setting D).τ) ∈ einL D κ :=
    vc_mem_prodL (List.mem_finRange _) (vc_mem_cols' D c)
  have h1 : (Sum.inl (t, c) : PrI (setting D) (Pos κ)) ∈ (einL D κ).map Sum.inl :=
    List.mem_map_of_mem hm
  rw [vc_prL_eq', vc_idxOf_append_left h1, vc_idxOf_map_eq Sum.inl_injective rfl]
  refine (vc_idxOf_prodL (List.mem_finRange t) (vc_mem_cols' D c)).trans ?_
  rw [vc_idxOf_fins]
  refine (congrArg _ (vc_idxOf_cols D c)).trans ?_
  exact congrArg (fun x => (t : ℕ) * x + colIdx c) (vc_length_cols' D)

private theorem vc_idxOf_r0 (c : Col D.K) : (prL D κ).idxOf (.inr (.inl c)) = oR0 D κ + colIdx c := by
  have h1 : (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ)) ∉ (einL D κ).map Sum.inl :=
    vc_notMem_map_of fun _ e => Sum.inl_ne_inr e
  have h2 : (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ)) ∈ (cols (setting D).τ).map
      (fun c => (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) :=
    List.mem_map_of_mem (vc_mem_cols' D c)
  rw [vc_prL_eq', vc_idxOf_append_right h1, vc_idxOf_append_left h2, List.length_map, vc_length_einL]
  refine congrArg _ ((vc_idxOf_map_eq (f := fun c : Col (setting D).τ =>
    (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) (a := c)
    (fun a b h => Sum.inl_injective (Sum.inr_injective h)) rfl).trans (vc_idxOf_cols D c))

private theorem vc_idxOf_in (t : Pos κ) (j ri c : Col D.K) :
    (prL D κ).idxOf (.inr (.inr (.inl (t, (ri.1, j, ri.2), c)))) =
      oIn D κ + t * CD D + cdIdx j ri c := by
  have hm : ((t, (ri.1, j, ri.2), c) : Pos κ × Dig (setting D).τ × Col (setting D).τ) ∈
      edinL D κ :=
    vc_mem_prodL (List.mem_finRange _) (vc_mem_prodL (vc_mem_digs' D j ri) (vc_mem_cols' D c))
  have h1 : (Sum.inr (Sum.inr (Sum.inl (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (einL D κ).map Sum.inl := vc_notMem_map_of fun _ e => Sum.inl_ne_inr e
  have h2 : (Sum.inr (Sum.inr (Sum.inl (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (cols (setting D).τ).map (fun c => (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) :=
    vc_notMem_map_of fun _ e => Sum.inl_ne_inr (Sum.inr_injective e)
  have h3 : (Sum.inr (Sum.inr (Sum.inl (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∈
      (edinL D κ).map (fun p => (Sum.inr (Sum.inr (Sum.inl p)) : PrI (setting D) (Pos κ))) :=
    List.mem_map_of_mem hm
  rw [vc_prL_eq', vc_idxOf_append_right h1, vc_idxOf_append_right h2, vc_idxOf_append_left h3,
    vc_idxOf_map_eq (fun a b h => Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))) rfl,
    List.length_map, List.length_map, vc_length_einL, edinL]
  have e1 := vc_idxOf_prodL (a := t) (List.mem_finRange t) (vc_mem_prodL (vc_mem_digs' D j ri) (vc_mem_cols' D c))
  have e2 := vc_idxOf_prodL (vc_mem_digs' D j ri) (vc_mem_cols' D c)
  have e3 := vc_idxOf_digs D j ri
  have e4 := vc_idxOf_cols D c
  have e5 := vc_length_prodL (digs D) (cols (setting D).τ)
  have e := vc_length_cols' D
  erw [e1, e2, e3, e4, e5, vc_length_digs', e, vc_idxOf_fins]
  simp only [ oIn, oR0, CD, C2, cdIdx, nC2]
  ring

private theorem vc_idxOf_aut (t : Fin D.b) (j ri c : Col D.K) :
    (prL D κ).idxOf (.inr (.inr (.inr (t, (ri.1, j, ri.2), c)))) =
      oAu D κ + t * CD D + cdIdx j ri c := by
  have hm : ((t, (ri.1, j, ri.2), c) : Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ) ∈
      eautL D :=
    vc_mem_prodL (List.mem_finRange _) (vc_mem_prodL (vc_mem_digs' D j ri) (vc_mem_cols' D c))
  have h1 : (Sum.inr (Sum.inr (Sum.inr (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (einL D κ).map Sum.inl := vc_notMem_map_of fun _ e => Sum.inl_ne_inr e
  have h2 : (Sum.inr (Sum.inr (Sum.inr (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (cols (setting D).τ).map (fun c => (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) :=
    vc_notMem_map_of fun _ e => Sum.inl_ne_inr (Sum.inr_injective e)
  have h3 : (Sum.inr (Sum.inr (Sum.inr (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (edinL D κ).map (fun p => (Sum.inr (Sum.inr (Sum.inl p)) : PrI (setting D) (Pos κ))) :=
    vc_notMem_map_of fun _ e => Sum.inl_ne_inr (Sum.inr_injective (Sum.inr_injective e))
  rw [vc_prL_eq', vc_idxOf_append_right h1, vc_idxOf_append_right h2, vc_idxOf_append_right h3,
    vc_idxOf_map_eq (fun a b h => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))) rfl,
    List.length_map, List.length_map, List.length_map, vc_length_einL, vc_length_edinL, eautL]
  have e1 := vc_idxOf_prodL (a := t) (List.mem_finRange t) (vc_mem_prodL (vc_mem_digs' D j ri) (vc_mem_cols' D c))
  have e2 := vc_idxOf_prodL (vc_mem_digs' D j ri) (vc_mem_cols' D c)
  have e3 := vc_idxOf_digs D j ri
  have e4 := vc_idxOf_cols D c
  have e5 := vc_length_prodL (digs D) (cols (setting D).τ)
  have e := vc_length_cols' D
  erw [e1, e2, e3, e4, e5, vc_length_digs', e, vc_idxOf_fins]
  simp only [ oAu, oIn, oR0, CD, C2, cdIdx, nC2]
  ring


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

private theorem vc_Arch_ch : Arch.ch D = EncRun.ch D := rfl
private theorem vc_Arch_cca : Arch.cca D = EncRun.cca D := rfl
private theorem vc_Arch_ccb : Arch.ccb D = EncRun.ccb D := by
  simp only [Arch.ccb, Arch.cca, Arch.ch, EncRun.ccb, EncRun.cca, EncRun.ch, nCD_eq']; rfl
private theorem vc_Arch_cci : Arch.cci D κ = EncRun.cci D κ := by
  simp only [Arch.cci, vc_Arch_ccb]; rfl
private theorem vc_Arch_cc0 : Arch.cc0 D κ = EncRun.cc0 D κ := by
  simp only [Arch.cc0, vc_Arch_cci, nCD_eq']
private theorem vc_Arch_ccm : Arch.ccm D κ = EncRun.ccm D κ := by
  simp only [Arch.ccm, vc_Arch_cc0]; rfl

/-- **The final `ct2` lists the ciphertext of the view.** -/
theorem view_ct {D : Dims} {κ Sw : ℕ} {xb : ℕ → ℕ} {inst B2 H2 d2 fl zr} {σ σ' : SB → ℕ → Rg D}
    (_hK : 0 < D.K) (hV : ViewHyp D κ inst B2 H2 d2 fl zr σ) (hF : DetFacts D κ Sw xb σ σ') :
    ∀ i < EncRun.Cc D κ, σ' .ct2 i = (ctList (viewOf D κ Sw xb inst B2 H2 d2 fl zr).2).getD i 0 := by
  obtain ⟨σA, σC, hA, -, hC, hD⟩ := hF.ex
  intro i hi
  set ct := (viewOf D κ Sw xb inst B2 H2 d2 fl zr).2 with hct
  have kz : σC .hbz = σA .hbz := hC.keep .hbz rfl
  by_cases h1 : i < EncRun.ch D
  · obtain ⟨col, rfl⟩ := exists_bIdx D h1
    rw [hD.cfr _ (Or.inl (by lay)), hC.cfr _ (Or.inl (by lay)) (Or.inl (by lay)), hA.c1 _ h1,
      hV.ivB col, hV.b2 col, getD_ctList_b]
    rfl
  by_cases h2 : i < EncRun.cca D
  · obtain ⟨k, hk, c, hc, hq⟩ := exists_blk (show i - EncRun.ch D < J2 D * C2 D by lay)
    obtain ⟨t, ht, n, hn, rfl⟩ := exists_blk (show k < D.b * 2 by simp only [J2] at hk; lay)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    set j : Jh D := (⟨t, ht⟩, ⟨n, hn⟩)
    have hj : jIdx j = t * 2 + n := rfl
    have hi' : i = EncRun.ch D + jIdx j * C2 D + colIdx col := by rw [hj]; lay
    have hjl : jIdx j < J2 D := by rw [hj]; simp only [J2]; omega
    subst hi'
    rw [hD.cfr _ (Or.inl (by lay)), hC.cfr _ (Or.inl (by lay)) (Or.inl (by lay)),
      hA.c2 _ hjl _ (colIdx_lt' D col), hV.ivH j col, hV.g1 col, hV.h2 j col]
    have e := getD_ctList_h ct j col
    rw [vc_Arch_ch, nC2_eq] at e
    rw [e]
    rfl
  by_cases h3 : i < EncRun.ccb D
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - EncRun.cca D < D.b * CD D by lay)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq
    have hi2 : i = EncRun.cca D + t * CD D + cdIdx j ri col := by lay
    subst hi2
    have hq' := cdIdx_lt' D j ri col
    have hr : t * CD D + cdIdx j ri col < D.b * CD D := lt_blk ht hq'
    have e5 := hA.c5 _ hr
    rw [← Nat.add_assoc] at e5
    rw [hD.ca t ht _ hq', kz, hC.cfr _ (Or.inl (by lay)) (Or.inl (by lay)),
      hA.hb _ (by simp only [nP]; omega), e5,
      hV.ea ⟨t, ht⟩ j ri col,
      vc_hsum hV (vc_bbar hV) _ (vc_idxOf_aut D κ ⟨t, ht⟩ j ri col), vc_sgA]
    have e := getD_ctList_caut ct ⟨t, ht⟩ j ri col
    rw [vc_Arch_cca, nCD_eq'] at e
    rw [e]
    rfl
  by_cases h4 : i < EncRun.cci D κ
  · obtain ⟨t, ht, c, hc, hi'⟩ := exists_blk (show i - EncRun.ccb D < κ * C2 D by lay)
    obtain ⟨col, rfl⟩ := exists_colIdx D hc
    have hi2 : i = EncRun.ccb D + t * C2 D + colIdx col := by lay
    subst hi2
    have hr : t * C2 D + colIdx col < κ * C2 D := lt_blk ht hc
    have e6 := hA.c6 _ hr
    rw [← Nat.add_assoc] at e6
    have ke : σA .e01 = σ .e01 := hA.keep .e01 (by simp)
    have hP : t * C2 D + colIdx col < nP D κ := by simp only [nP, oAu, oIn, oR0]; omega
    rw [hD.cfr _ (Or.inr (by lay)), hC.cb t ht _ hc, cV, hA.h1 _ hP, hA.hb _ hP, e6, ke,
      hV.ei ⟨t, ht⟩ col, vc_hsum hV (vc_b2 hV) _ (vc_idxOf_ein D κ ⟨t, ht⟩ col),
      vc_hsum hV (vc_bbar hV) _ (vc_idxOf_ein D κ ⟨t, ht⟩ col)]
    have e := getD_ctList_cinBot ct ⟨t, ht⟩ col
    rw [vc_Arch_ccb, nC2_eq] at e
    rw [e]
    show _ = ((redPub inst B2 H2 d2).Bb 1 - fun w => (redCore inst B2 H2 d2).1 (.inl w)) ⬝ᵥ
        bv (zr (.inl (⟨t, ht⟩, col))) + fl.2.1 ⟨t, ht⟩ col +
        (setting D).E.X ^ (Sw * xb t) * (setting D).G 1 col
    rw [sub_dotProduct, X_eq, G_eq]
    have hc2 := colIdx_lt' D col
    unfold sgF
    rw [Nat.div_eq_of_lt hc2, Nat.mod_eq_of_lt hc2, colIdx_div' D col, colIdx_mod' D col,
      vc_e01 hV]
    show _ + monoX D.N ^ (Sw * xb t) * _ * _ = _
    split_ifs <;> ring
  by_cases h5 : i < EncRun.cc0 D κ
  · obtain ⟨t, ht, q, hq, hi'⟩ := exists_blk (show i - EncRun.cci D κ < κ * CD D by lay)
    obtain ⟨j, ri, col, rfl⟩ := exists_cdIdx D hq
    have hi2 : i = EncRun.cci D κ + t * CD D + cdIdx j ri col := by lay
    subst hi2
    have hq' := cdIdx_lt' D j ri col
    have hr : t * CD D + cdIdx j ri col < κ * CD D := lt_blk ht hq'
    have e7 := hA.c7 _ hr
    rw [← Nat.add_assoc] at e7
    rw [hD.cfr _ (Or.inr (by lay)), hC.ci t ht _ hq', hA.hb _ (by simp only [nP, oAu, oIn]; omega),
      e7, hV.ed ⟨t, ht⟩ j ri col,
      vc_hsum hV (vc_bbar hV) _ (vc_idxOf_in D κ ⟨t, ht⟩ j ri col)]
    have e := getD_ctList_cin ct ⟨t, ht⟩ j ri col
    rw [vc_Arch_cci, nCD_eq'] at e
    rw [e]
    rfl
  by_cases h6 : i < EncRun.ccm D κ
  · obtain ⟨col, hcol⟩ := exists_colIdx D (show i - EncRun.cc0 D κ < C2 D by lay)
    have hi2 : i = EncRun.cc0 D κ + colIdx col := by lay
    subst hi2
    have hc := colIdx_lt' D col
    rw [hD.cfr _ (Or.inr (by lay)), hC.cfr _ (Or.inr (by lay)) (Or.inr (by lay)), hA.c4 _ hc,
      hV.e0 col, vc_hsum hV (vc_bbar hV) _ (vc_idxOf_r0 D κ col)]
    have e := getD_ctList_c0 ct col
    rw [vc_Arch_cc0] at e
    rw [e]
    rfl
  have hi2 : i = EncRun.ccm D κ := by lay
  subst hi2
  rw [hD.cfr _ (Or.inr (by lay)), hC.cfr _ (Or.inr (by lay)) (Or.inr (by lay)), hA.c3, hV.ivd,
    hV.d2]
  have e := getD_ctList_cm ct
  rw [vc_Arch_ccm] at e
  rw [e]
  rfl

end Main

end AdvancedCryptography.ExpLUT.Red.Oracle

end
