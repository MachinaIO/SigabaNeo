import PE.ExpLUT.ReductionOracleSelMidViewDefs

/-!
# The middle of `sel`: positions of the programming rows

The position `(prL D κ).idxOf i` of a programming index `i` in the order of `prL`: the rows `Z_t`
at `t · 2K + c`, `R₀` at `oR0 + c`, `R^in` at `oIn + t · CD + cdIdx`, `R^aut` at
`oAu + t · CD + cdIdx`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

section Generic

variable {α β γ : Type} [BEq α] [LawfulBEq α] [BEq β] [LawfulBEq β]

theorem idxOf_map_eq {f : α → β} (hf : Function.Injective f) {l : List α} {a : α} {y : β}
    (hy : f a = y) : (l.map f).idxOf y = l.idxOf a := by
  subst hy
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · classical
      have : ¬ f x = f a := fun e => h (hf e)
      simp [h, this, ih]

theorem mem_prodL {l₁ : List α} {l₂ : List β} {a : α} {b : β} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (a, b) ∈ prodL l₁ l₂ :=
  List.mem_flatMap.2 ⟨a, ha, List.mem_map.2 ⟨b, hb, rfl⟩⟩

theorem sm_length_prodL (l₁ : List α) (l₂ : List β) :
    (prodL l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodL]
  | cons x xs ih =>
    simp only [prodL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢
    rw [ih, List.length_cons]; ring

theorem idxOf_prodL {l₁ : List α} {l₂ : List β} {a : α} {b : β} (ha : a ∈ l₁) (hb : b ∈ l₂) :
    (prodL l₁ l₂).idxOf (a, b) = l₁.idxOf a * l₂.length + l₂.idxOf b := by
  classical
  induction l₁ with
  | nil => simp at ha
  | cons x xs ih =>
    have e : prodL (x :: xs) l₂ = l₂.map (x, ·) ++ prodL xs l₂ := by
      simp only [prodL, List.flatMap_cons]
    rw [e]
    by_cases h : x = a
    · subst h
      rw [List.idxOf_append_of_mem (List.mem_map.2 ⟨b, hb, rfl⟩),
        idxOf_map_eq (Prod.mk_right_injective x) rfl, List.idxOf_cons_self]
      simp
    · have hn : (a, b) ∉ l₂.map (x, ·) := by
        intro hm; obtain ⟨_, _, he⟩ := List.mem_map.1 hm; exact h (congrArg Prod.fst he)
      have ha' : a ∈ xs := by
        rcases List.mem_cons.1 ha with e | e
        · exact absurd e.symm h
        · exact e
      rw [List.idxOf_append_of_notMem hn, ih ha', List.length_map,
        List.idxOf_cons_ne _ (fun e => h e), Nat.succ_eq_add_one]
      ring

theorem notMem_map_of {f : α → β} {l : List α} {y : β} (h : ∀ a, f a ≠ y) : y ∉ l.map f :=
  fun hm => by obtain ⟨a, _, e⟩ := List.mem_map.1 hm; exact h a e

theorem idxOf_append_left {l₁ l₂ : List α} {a : α} (ha : a ∈ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.idxOf a := List.idxOf_append_of_mem ha

theorem idxOf_append_right {l₁ l₂ : List α} {a : α} (ha : a ∉ l₁) :
    (l₁ ++ l₂).idxOf a = l₁.length + l₂.idxOf a := List.idxOf_append_of_notMem ha

end Generic

variable (D : Dims) (κ : ℕ)

theorem idxOf_fins (n : ℕ) (i : Fin n) : (fins n).idxOf i = i := by
  have h := (List.nodup_finRange n).idxOf_getElem i.val (by simp)
  simp only [List.getElem_finRange, Fin.cast_mk, Fin.eta] at h
  exact h

theorem mem_cols' (c : Col D.K) : c ∈ cols (setting D).τ :=
  mem_prodL (List.mem_finRange _) (List.mem_finRange _)

theorem length_cols' : (cols (setting D).τ).length = C2 D := by
  show (prodL (fins 2) (fins D.K)).length = _
  rw [sm_length_prodL, List.length_finRange, List.length_finRange, C2]

theorem idxOf_cols (c : Col D.K) : (cols (setting D).τ).idxOf c = colIdx c := by
  obtain ⟨r, i⟩ := c
  show (prodL (fins 2) (fins D.K)).idxOf (r, i) = _
  rw [idxOf_prodL (List.mem_finRange _) (List.mem_finRange _), idxOf_fins, idxOf_fins,
    List.length_finRange]
  rfl

theorem mem_digs' (j ri : Col D.K) : ((ri.1, j, ri.2) : Dig (setting D).τ) ∈ digs D :=
  List.mem_map.2 ⟨(j, ri), mem_prodL (mem_cols' D j)
    (mem_prodL (List.mem_finRange _) (List.mem_finRange _)), rfl⟩

theorem length_digs' : (digs D).length = C2 D * C2 D := by
  unfold digs
  rw [List.length_map, sm_length_prodL, sm_length_prodL, length_cols', List.length_finRange,
    List.length_finRange, C2, setting_τ]

theorem idxOf_digs (j ri : Col D.K) :
    (digs D).idxOf ((ri.1, j, ri.2) : Dig (setting D).τ) = colIdx j * C2 D + colIdx ri := by
  unfold digs
  refine (idxOf_map_eq (l := prodL (cols (setting D).τ) (prodL (fins 2) (fins (setting D).τ)))
    (f := fun p => ((p.2.1, p.1, p.2.2) : Dig (setting D).τ)) (a := (j, ri)) ?_ rfl).trans ?_
  · rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨h1, h2, h3⟩ := h
    subst h1 h2 h3; rfl
  refine (idxOf_prodL (a := (j : Col (setting D).τ)) (b := (ri : Fin 2 × Fin (setting D).τ))
    (mem_cols' D j) (mem_prodL (List.mem_finRange _) (List.mem_finRange _))).trans ?_
  have e2 : (prodL (fins 2) (fins (setting D).τ)).idxOf (ri : Fin 2 × Fin (setting D).τ) =
      colIdx ri := idxOf_cols D ri
  have e3 : (prodL (fins 2) (fins (setting D).τ)).length = C2 D := length_cols' D
  rw [idxOf_cols]
  exact congrArg₂ (· + ·) (congrArg _ e3) e2

theorem length_einL : (einL D κ).length = κ * C2 D := by
  rw [einL, sm_length_prodL, List.length_finRange, length_cols']

theorem length_edinL : (edinL D κ).length = κ * CD D := by
  rw [edinL, sm_length_prodL, sm_length_prodL, List.length_finRange, length_cols', length_digs']
  simp only [CD, C2]; ring

theorem prL_eq' : prL D κ = (einL D κ).map Sum.inl ++
    ((cols (setting D).τ).map (fun c => Sum.inr (Sum.inl c)) ++
      ((edinL D κ).map (fun p => Sum.inr (Sum.inr (Sum.inl p))) ++
        (eautL D).map (fun p => Sum.inr (Sum.inr (Sum.inr p))))) := by
  unfold prL; simp only [List.append_assoc]

theorem idxOf_ein (t : Pos κ) (c : Col D.K) :
    (prL D κ).idxOf (.inl (t, c)) = t * C2 D + colIdx c := by
  have hm : ((t, c) : Pos κ × Col (setting D).τ) ∈ einL D κ :=
    mem_prodL (List.mem_finRange _) (mem_cols' D c)
  have h1 : (Sum.inl (t, c) : PrI (setting D) (Pos κ)) ∈ (einL D κ).map Sum.inl :=
    List.mem_map_of_mem hm
  rw [prL_eq', idxOf_append_left h1, idxOf_map_eq Sum.inl_injective rfl]
  refine (idxOf_prodL (List.mem_finRange t) (mem_cols' D c)).trans ?_
  rw [idxOf_fins]
  refine (congrArg _ (idxOf_cols D c)).trans ?_
  exact congrArg (fun x => (t : ℕ) * x + colIdx c) (length_cols' D)

theorem idxOf_r0 (c : Col D.K) : (prL D κ).idxOf (.inr (.inl c)) = oR0 D κ + colIdx c := by
  have h1 : (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ)) ∉ (einL D κ).map Sum.inl :=
    notMem_map_of fun _ e => Sum.inl_ne_inr e
  have h2 : (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ)) ∈ (cols (setting D).τ).map
      (fun c => (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) :=
    List.mem_map_of_mem (mem_cols' D c)
  rw [prL_eq', idxOf_append_right h1, idxOf_append_left h2, List.length_map, length_einL]
  refine congrArg _ ((idxOf_map_eq (f := fun c : Col (setting D).τ =>
    (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) (a := c)
    (fun a b h => Sum.inl_injective (Sum.inr_injective h)) rfl).trans (idxOf_cols D c))

theorem idxOf_in (t : Pos κ) (j ri c : Col D.K) :
    (prL D κ).idxOf (.inr (.inr (.inl (t, (ri.1, j, ri.2), c)))) =
      oIn D κ + t * CD D + cdIdx j ri c := by
  have hm : ((t, (ri.1, j, ri.2), c) : Pos κ × Dig (setting D).τ × Col (setting D).τ) ∈
      edinL D κ :=
    mem_prodL (List.mem_finRange _) (mem_prodL (mem_digs' D j ri) (mem_cols' D c))
  have h1 : (Sum.inr (Sum.inr (Sum.inl (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (einL D κ).map Sum.inl := notMem_map_of fun _ e => Sum.inl_ne_inr e
  have h2 : (Sum.inr (Sum.inr (Sum.inl (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (cols (setting D).τ).map (fun c => (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) :=
    notMem_map_of fun _ e => Sum.inl_ne_inr (Sum.inr_injective e)
  have h3 : (Sum.inr (Sum.inr (Sum.inl (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∈
      (edinL D κ).map (fun p => (Sum.inr (Sum.inr (Sum.inl p)) : PrI (setting D) (Pos κ))) :=
    List.mem_map_of_mem hm
  rw [prL_eq', idxOf_append_right h1, idxOf_append_right h2, idxOf_append_left h3,
    idxOf_map_eq (fun a b h => Sum.inl_injective (Sum.inr_injective (Sum.inr_injective h))) rfl,
    List.length_map, List.length_map, length_einL, edinL]
  have e1 := idxOf_prodL (a := t) (List.mem_finRange t) (mem_prodL (mem_digs' D j ri) (mem_cols' D c))
  have e2 := idxOf_prodL (mem_digs' D j ri) (mem_cols' D c)
  have e3 := idxOf_digs D j ri
  have e4 := idxOf_cols D c
  have e5 := sm_length_prodL (digs D) (cols (setting D).τ)
  have e := length_cols' D
  erw [e1, e2, e3, e4, e5, length_digs', e, idxOf_fins]
  simp only [ oIn, oR0, CD, C2, cdIdx, nC2]
  ring

theorem idxOf_aut (t : Fin D.b) (j ri c : Col D.K) :
    (prL D κ).idxOf (.inr (.inr (.inr (t, (ri.1, j, ri.2), c)))) =
      oAu D κ + t * CD D + cdIdx j ri c := by
  have hm : ((t, (ri.1, j, ri.2), c) : Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ) ∈
      eautL D :=
    mem_prodL (List.mem_finRange _) (mem_prodL (mem_digs' D j ri) (mem_cols' D c))
  have h1 : (Sum.inr (Sum.inr (Sum.inr (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (einL D κ).map Sum.inl := notMem_map_of fun _ e => Sum.inl_ne_inr e
  have h2 : (Sum.inr (Sum.inr (Sum.inr (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (cols (setting D).τ).map (fun c => (Sum.inr (Sum.inl c) : PrI (setting D) (Pos κ))) :=
    notMem_map_of fun _ e => Sum.inl_ne_inr (Sum.inr_injective e)
  have h3 : (Sum.inr (Sum.inr (Sum.inr (t, (ri.1, j, ri.2), c))) : PrI (setting D) (Pos κ)) ∉
      (edinL D κ).map (fun p => (Sum.inr (Sum.inr (Sum.inl p)) : PrI (setting D) (Pos κ))) :=
    notMem_map_of fun _ e => Sum.inl_ne_inr (Sum.inr_injective (Sum.inr_injective e))
  rw [prL_eq', idxOf_append_right h1, idxOf_append_right h2, idxOf_append_right h3,
    idxOf_map_eq (fun a b h => Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h))) rfl,
    List.length_map, List.length_map, List.length_map, length_einL, length_edinL, eautL]
  have e1 := idxOf_prodL (a := t) (List.mem_finRange t) (mem_prodL (mem_digs' D j ri) (mem_cols' D c))
  have e2 := idxOf_prodL (mem_digs' D j ri) (mem_cols' D c)
  have e3 := idxOf_digs D j ri
  have e4 := idxOf_cols D c
  have e5 := sm_length_prodL (digs D) (cols (setting D).τ)
  have e := length_cols' D
  erw [e1, e2, e3, e4, e5, length_digs', e, idxOf_fins]
  simp only [ oAu, oIn, oR0, CD, C2, cdIdx, nC2]
  ring

end AdvancedCryptography.ExpLUT.Red.Oracle

end
