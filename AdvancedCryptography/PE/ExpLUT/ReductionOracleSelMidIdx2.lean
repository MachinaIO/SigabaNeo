import PE.ExpLUT.ReductionOracleSelMidIdx
import PE.ExpLUT.HidingCoins

/-!
# The middle of `sel`: positions in the coordinate lists of the selection coins

The positions `idxOf` of the coordinates in `bcols`, `hcoords`, `eautL`, `einL`, `edinL`, and the
families `famOf` read from consecutive blocks as the blocks `block` of the samplers
(`famOf_block`).
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

theorem idxOf_inst {α : Type} [DecidableEq α] {bq : BEq α} [@LawfulBEq α bq] (l : List α) (a : α) :
    @List.idxOf α instBEqOfDecidableEq a l = @List.idxOf α bq a l := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.idxOf_cons]
    by_cases h : x = a
    · subst h; simp
    · simp [h, ih]

/-- A family read from consecutive blocks, as the blocks of a sampler. -/
theorem famOf_block {ι α : Type} [DecidableEq ι] {l : List ι} (hl : ∀ i, i ∈ l) {k : ℕ}
    (g : List Bool → α) (cs : List Bool) (hlen : l.length * k ≤ cs.length) (i : ι) {r : ℕ}
    (hr : @List.idxOf ι instBEqOfDecidableEq i l = r) :
    famOf l k g cs i = g (Samplers.block k (cs.take (l.length * k)) r) := by
  unfold famOf
  have hlt : r < l.length := hr ▸ List.idxOf_lt_length_of_mem (hl i)
  have h1 : r * k + k ≤ l.length * k := by nlinarith
  rw [hr, ← Hide.blk_take cs h1, Hide.blk_eq_block _ _ _ (by rw [List.length_take]; omega)]

variable (D : Dims) (κ : ℕ)

theorem idxOf_bcols (col : BCol (Wb D) D.K) : (bcols D).idxOf col = bIdx col := by
  cases col with
  | inl w =>
    have hm : (Sum.inl w : BCol (Wb D) (setting D).τ) ∈ (fins D.mb).map Sum.inl :=
      List.mem_map_of_mem (List.mem_finRange _)
    show (((fins D.mb).map Sum.inl ++ (fins (setting D).τ).map Sum.inr).idxOf _) = _
    exact (idxOf_append_left hm).trans ((idxOf_map_eq (f := (Sum.inl : Fin D.mb →
      BCol (Wb D) (setting D).τ)) (a := w) Sum.inl_injective rfl).trans (idxOf_fins _ w))
  | inr i =>
    have hm : (Sum.inr i : BCol (Wb D) (setting D).τ) ∉ (fins D.mb).map Sum.inl :=
      notMem_map_of fun _ e => Sum.inl_ne_inr e
    show (((fins D.mb).map Sum.inl ++ (fins (setting D).τ).map Sum.inr).idxOf _) = _
    refine (idxOf_append_right hm).trans ?_
    rw [List.length_map, List.length_finRange]
    refine congrArg _ ((idxOf_map_eq (f := (Sum.inr : Fin (setting D).τ → BCol (Wb D) (setting D).τ))
      (a := i) Sum.inr_injective rfl).trans (idxOf_fins _ i))

theorem idxOf_jhs (k : Jh D) : (jhs D).idxOf k = jIdx k := by
  show (prodL (fins D.b) (fins 2)).idxOf k = _
  rw [idxOf_prodL (List.mem_finRange _) (List.mem_finRange _), idxOf_fins, idxOf_fins,
    List.length_finRange]
  rfl

theorem idxOf_hcoords (k : Jh D) (c : Col D.K) :
    (hcoords D).idxOf ((k, c) : Jh D × Col (setting D).τ) = jIdx k * C2 D + colIdx c := by
  unfold hcoords
  have hk : k ∈ jhs D := mem_prodL (List.mem_finRange _) (List.mem_finRange _)
  refine (idxOf_prodL (a := k) (b := (c : Col (setting D).τ)) hk (mem_cols' D c)).trans ?_
  rw [idxOf_jhs]
  have e := length_cols' D
  have e4 := idxOf_cols D c
  erw [e, e4]

theorem idxOf_einL (t : Pos κ) (c : Col D.K) :
    (einL D κ).idxOf ((t, c) : Pos κ × Col (setting D).τ) = t * C2 D + colIdx c := by
  unfold einL
  refine (idxOf_prodL (List.mem_finRange t) (mem_cols' D c)).trans ?_
  rw [idxOf_fins]
  have e := length_cols' D
  have e4 := idxOf_cols D c
  erw [e, e4]

theorem idxOf_edinL (t : Pos κ) (j ri c : Col D.K) :
    (edinL D κ).idxOf ((t, (ri.1, j, ri.2), c) :
      Pos κ × Dig (setting D).τ × Col (setting D).τ) = t * CD D + cdIdx j ri c := by
  unfold edinL
  have e1 := idxOf_prodL (a := t) (List.mem_finRange t)
    (mem_prodL (mem_digs' D j ri) (mem_cols' D c))
  have e2 := idxOf_prodL (mem_digs' D j ri) (mem_cols' D c)
  have e3 := idxOf_digs D j ri
  have e4 := idxOf_cols D c
  have e5 := sm_length_prodL (digs D) (cols (setting D).τ)
  have e := length_cols' D
  erw [e1, e2, e3, e4, e5, length_digs', e, idxOf_fins]
  simp only [CD, C2, cdIdx, nC2]
  ring

theorem idxOf_eautL (t : Fin D.b) (j ri c : Col D.K) :
    (eautL D).idxOf ((t, (ri.1, j, ri.2), c) :
      Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ) = t * CD D + cdIdx j ri c := by
  unfold eautL
  have e1 := idxOf_prodL (a := t) (List.mem_finRange t)
    (mem_prodL (mem_digs' D j ri) (mem_cols' D c))
  have e2 := idxOf_prodL (mem_digs' D j ri) (mem_cols' D c)
  have e3 := idxOf_digs D j ri
  have e4 := idxOf_cols D c
  have e5 := sm_length_prodL (digs D) (cols (setting D).τ)
  have e := length_cols' D
  erw [e1, e2, e3, e4, e5, length_digs', e, idxOf_fins]
  simp only [CD, C2, cdIdx, nC2]
  ring

theorem length_bcols' : (bcols D).length = BC D := by
  simp only [bcols, length_bcolsOf, setting_τ, BC]

theorem length_hcoords : (hcoords D).length = J2 D * C2 D := by
  unfold hcoords
  rw [sm_length_prodL, length_cols']
  have hj : (jhs D).length = 2 * D.b := by
    simp only [jhs, List.length_flatMap, List.length_map, fins, List.length_finRange]
    simp; ring
  rw [hj]

theorem length_eautL : (eautL D).length = D.b * CD D := by
  unfold eautL
  rw [sm_length_prodL, sm_length_prodL, List.length_finRange, length_digs', length_cols']
  simp only [CD, C2, setting_b]; ring

theorem sm_length_prL : (prL D κ).length = nP D κ := by
  rw [prL_eq']
  simp only [List.length_append, List.length_map]
  rw [length_einL, length_cols', length_edinL, length_eautL]
  simp only [nP, oAu, oIn, oR0]; ring

theorem mem_bcols (col : BCol (Wb D) (setting D).τ) : col ∈ bcols D := by
  cases col with
  | inl w => exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_finRange _))
  | inr i => exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_finRange _))

theorem mem_hcoords (p : Jh D × Col (setting D).τ) : p ∈ hcoords D :=
  mem_prodL (mem_prodL (List.mem_finRange _) (List.mem_finRange _))
    (mem_prodL (List.mem_finRange _) (List.mem_finRange _))

theorem mem_digs (d : Dig (setting D).τ) : d ∈ digs D := by
  obtain ⟨r, j, i⟩ := d
  exact mem_digs' D j (r, i)

theorem mem_einL (p : Pos κ × Col (setting D).τ) : p ∈ einL D κ :=
  mem_prodL (List.mem_finRange _) (mem_prodL (List.mem_finRange _) (List.mem_finRange _))

theorem mem_edinL (p : Pos κ × Dig (setting D).τ × Col (setting D).τ) : p ∈ edinL D κ :=
  mem_prodL (List.mem_finRange _) (mem_prodL (mem_digs D _)
    (mem_prodL (List.mem_finRange _) (List.mem_finRange _)))

theorem mem_eautL (p : Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ) : p ∈ eautL D :=
  mem_prodL (List.mem_finRange _) (mem_prodL (mem_digs D _)
    (mem_prodL (List.mem_finRange _) (List.mem_finRange _)))

theorem mem_cols'' (c : Col (setting D).τ) : c ∈ cols (setting D).τ :=
  mem_prodL (List.mem_finRange _) (List.mem_finRange _)

/-! ### The families of the selection coins as blocks -/

section Fam

variable {α : Type} (g : List Bool → α) (cs : List Bool) (k : ℕ)

theorem famOf_bcols (h : BC D * k ≤ cs.length) (col : BCol (Wb D) D.K) :
    famOf (bcols D) k g cs col = g (Samplers.block k (cs.take (BC D * k)) (bIdx col)) := by
  have hr : @List.idxOf _ instBEqOfDecidableEq (col : BCol (Wb D) (setting D).τ) (bcols D) =
      bIdx col := by
    have e := idxOf_bcols D col
    exact (idxOf_inst _ _).trans e
  refine (famOf_block (mem_bcols D) g cs (by rw [length_bcols']; exact h) col hr).trans ?_
  rw [length_bcols']

theorem famOf_hcoords (h : J2 D * C2 D * k ≤ cs.length) (j : Jh D) (col : Col D.K) :
    famOf (hcoords D) k g cs (j, col) =
      g (Samplers.block k (cs.take (J2 D * C2 D * k)) (jIdx j * C2 D + colIdx col)) := by
  rw [famOf_block (mem_hcoords D) g cs (by rw [length_hcoords]; exact h) (j, col)
    ((idxOf_inst _ _).trans (idxOf_hcoords D j col)), length_hcoords]

theorem famOf_eautL (h : D.b * CD D * k ≤ cs.length) (t : Fin D.b) (j ri col : Col D.K) :
    famOf (eautL D) k g cs (t, (ri.1, j, ri.2), col) =
      g (Samplers.block k (cs.take (D.b * CD D * k)) (t * CD D + cdIdx j ri col)) := by
  have hr : @List.idxOf _ instBEqOfDecidableEq ((t, (ri.1, j, ri.2), col) : Fin (setting D).b × Dig (setting D).τ × Col (setting D).τ) (eautL D) = t * CD D + cdIdx j ri col := by
    have e := idxOf_eautL D t j ri col
    exact (idxOf_inst _ _).trans e
  refine (famOf_block (mem_eautL D) g cs (by rw [length_eautL]; exact h) _ hr).trans ?_
  rw [length_eautL]

theorem famOf_einL (h : κ * C2 D * k ≤ cs.length) (t : Pos κ) (col : Col D.K) :
    famOf (einL D κ) k g cs (t, col) =
      g (Samplers.block k (cs.take (κ * C2 D * k)) (t * C2 D + colIdx col)) := by
  have hr : @List.idxOf _ instBEqOfDecidableEq ((t, col) : Pos κ × Col (setting D).τ) (einL D κ) = t * C2 D + colIdx col := by
    have e := idxOf_einL D κ t col
    exact (idxOf_inst _ _).trans e
  refine (famOf_block (mem_einL D κ) g cs (by rw [length_einL]; exact h) _ hr).trans ?_
  rw [length_einL]

theorem famOf_edinL (h : κ * CD D * k ≤ cs.length) (t : Pos κ) (j ri col : Col D.K) :
    famOf (edinL D κ) k g cs (t, (ri.1, j, ri.2), col) =
      g (Samplers.block k (cs.take (κ * CD D * k)) (t * CD D + cdIdx j ri col)) := by
  have hr : @List.idxOf _ instBEqOfDecidableEq ((t, (ri.1, j, ri.2), col) : Pos κ × Dig (setting D).τ × Col (setting D).τ) (edinL D κ) = t * CD D + cdIdx j ri col := by
    have e := idxOf_edinL D κ t j ri col
    exact (idxOf_inst _ _).trans e
  refine (famOf_block (mem_edinL D κ) g cs (by rw [length_edinL]; exact h) _ hr).trans ?_
  rw [length_edinL]

theorem famOf_cols (h : C2 D * k ≤ cs.length) (col : Col D.K) :
    famOf (cols (setting D).τ) k g cs col =
      g (Samplers.block k (cs.take (C2 D * k)) (colIdx col)) := by
  have hr : @List.idxOf _ instBEqOfDecidableEq (col : Col (setting D).τ) (cols (setting D).τ) = colIdx col := by
    have e := idxOf_cols D col
    exact (idxOf_inst _ _).trans e
  refine (famOf_block (mem_cols'' D) g cs (by rw [length_cols']; exact h) _ hr).trans ?_
  rw [length_cols']

theorem idxOf_lt_nP (i : PrI (setting D) (Pos κ)) (hm : i ∈ prL D κ) : (prL D κ).idxOf i < nP D κ :=
  sm_length_prL D κ ▸ List.idxOf_lt_length_of_mem hm

end Fam

end AdvancedCryptography.ExpLUT.Red.Oracle

end
