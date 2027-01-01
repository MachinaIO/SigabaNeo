import PE.ExpLUT.ReductionKeySimOps

/-!
# Disjoint updates of a simulation matrix

The two nested loops over columns and rows, the diagonal loop, and the nested loops over
helper coordinates each visit a set of distinct addresses. `Batch.loop` partitions this set
by the value of one loop counter. This handles both overwrites and additions.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Sim

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

abbrev Column (D : Dims) := Col (setting D).τ
abbrev Row (D : Dims) := LCol (Wb D) (Jh D) (setting D).τ (setting D).E.W
abbrev RowId (D : Dims) := Fin (setting D).E.W
abbrev Mat (D : Dims) := Matrix (Fin 2) (Column D) (Rg D)
abbrev RMat (D : Dims) := SimMat (Wb D) (Jh D) (setting D)
abbrev BMat (D : Dims) := Matrix (Wb D) (Column D) (Rg D)

variable {D : Dims} {ι : Type} {b : KB} {ws : List KB} {idx : ι → ℕ}
  {op : ι → Rg D → Rg D} {P : ι → Prop} {σ τ ρ : Mem D}

/-- Update precisely the indexed cells of buffer `b` selected by `P`. Other scratch writes
are confined to `ws`. -/
def Batch (ws : List KB) (b : KB) (idx : ι → ℕ) (op : ι → Rg D → Rg D) (P : ι → Prop)
    (σ τ : Mem D) : Prop :=
  Frame σ τ ws ∧ (∀ p, P p → τ b (idx p) = op p (σ b (idx p))) ∧
  ∀ q, (∀ p, P p → idx p ≠ q) → τ b q = σ b q

theorem Batch.before {us vs : List KB} (h : Batch ws b idx op P τ ρ)
    (hpre : Frame σ τ us) (hb : τ b = σ b) (hu : ∀ c ∈ us, c ∈ vs)
    (hw : ∀ c ∈ ws, c ∈ vs) : Batch vs b idx op P σ ρ := by
  refine ⟨(hpre.weaken hu).trans (h.1.weaken hw), ?_, ?_⟩
  · rw [← hb]
    exact h.2.1
  · rw [← hb]
    exact h.2.2

theorem Batch.single {j : ι} {g : ℕ → Rg D} {q : ℕ} (hb : b ∈ ws)
    (hs : ∀ p, P p ↔ p = j) (hq : q = idx j) (hg : g 0 = op j (σ b q)) :
    Batch ws b idx op P σ (write σ b q 1 g) := by
  refine ⟨Frame.refl.put hb, ?_, ?_⟩
  · intro p hp
    obtain rfl := (hs p).mp hp
    rw [write_eq, ← hq, upd_at le_rfl (by omega), Nat.sub_self, hg]
  · intro r hr
    have hn := hr j ((hs j).mpr rfl)
    rw [write_eq, upd_out _ _ (by omega)]

theorem Batch.step (inj : Function.Injective idx) {rank : ι → ℕ} {k : ℕ}
    (h : Batch ws b idx op (fun p ↦ P p ∧ rank p < k) σ τ)
    (g : Batch ws b idx op (fun p ↦ P p ∧ rank p = k) τ ρ) :
    Batch ws b idx op (fun p ↦ P p ∧ rank p < k + 1) σ ρ := by
  refine ⟨h.1.trans g.1, ?_, ?_⟩
  · rintro p ⟨hp, hk⟩
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with h' | h'
    · refine (g.2.2 _ ?_).trans (h.2.1 p ⟨hp, h'⟩)
      rintro i ⟨_, hi⟩ he
      rw [inj he] at hi
      omega
    · refine (g.2.1 p ⟨hp, h'⟩).trans (congrArg _ (h.2.2 _ ?_))
      rintro i ⟨_, hi⟩ he
      rw [inj he] at hi
      omega
  · intro q hq
    refine (g.2.2 q ?_).trans (h.2.2 q ?_) <;> rintro i ⟨hp, hi⟩ <;>
      exact hq i ⟨hp, by omega⟩

theorem Batch.loop {C : Consts} {F₀ : String → List ℕ} {env : String → ℕ} {n : Node}
    {i : String} {sz : Size} {m : ℕ} {σ : Mem C.D} {op : ι → Rg C.D → Rg C.D}
    (rank : ι → ℕ) (inj : Function.Injective idx) (hb : ∀ p, rank p < m)
    (hsize : ∀ k, sz.eval k env = m)
    (hstep : ∀ k < m, ∀ τ, Frame σ τ ws → Run C F₀ (bindVar env i k) n τ
      (Batch ws b idx op (fun p ↦ P p ∧ rank p = k) τ)) :
    Run C F₀ env (.loop i sz n) σ (Batch ws b idx op P σ) := by
  let I (k : ℕ) := Batch ws b idx op (fun p ↦ P p ∧ rank p < k) σ
  have h0 : I 0 σ := ⟨Frame.refl, fun _ h ↦ False.elim (Nat.not_lt_zero _ h.2), fun _ _ ↦ rfl⟩
  refine Run.mono (Run.loop I hsize h0 ?_) ?_
  · intro k hk τ hτ
    exact Run.mono (hstep k hk τ hτ.1) fun _ h ↦ Batch.step inj hτ h
  · intro τ hτ
    exact ⟨hτ.1, fun p hp ↦ hτ.2.1 p ⟨hp, hb p⟩, fun q hq ↦ hτ.2.2 q fun p hp ↦ hq p hp.1⟩

/-- The absolute address of a simulation matrix entry. -/
def pos (o : ℕ) (l : Row D) (c : Column D) : ℕ := o + (lIdx D l * C2 D + colIdx c)

variable {o : ℕ} {l l' : Row D} {c c' : Column D}

theorem pos_eq : pos o l c = pos o l' c' ↔ l = l' ∧ c = c' := by
  constructor
  · intro h
    obtain ⟨hl, hc⟩ := row_col_eq (colIdx_lt c) (colIdx_lt c')
      (Nat.add_left_cancel h)
    exact ⟨lIdx_injective hl, colIdx_injective (D := D) hc⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem pos_lt (o : ℕ) (l : Row D) (c : Column D) : pos o l c < o + nR D :=
  Nat.add_lt_add_left (mul_add_lt_mul (lIdx_lt l) (colIdx_lt c)) _

theorem pos_ge (o : ℕ) (l : Row D) (c : Column D) : o ≤ pos o l c :=
  Nat.le_add_right _ _

/-- The addresses of a programming block. -/
def beta (o : ℕ) (i : RowId D) (p : Wb D × Column D) : ℕ :=
  pos o (.inl (i, p.1)) p.2

theorem beta_inj (o : ℕ) (i : RowId D) : Function.Injective (beta o i) := by
  rintro ⟨w, c⟩ ⟨w', c'⟩ h
  obtain ⟨h₁, h₂⟩ := pos_eq.mp h
  simp only [Sum.inl.injEq, Prod.mk.injEq] at h₁
  exact Prod.ext h₁.2 h₂

/-- A complete update on the rows of a programming block. -/
def Beta (ws : List KB) (b : KB) (o : ℕ) (i : RowId D) (Z : BMat D) (σ τ : Mem D) : Prop :=
  Batch ws b (beta o i) (fun p v ↦ v + Z p.1 p.2) (fun _ ↦ True) σ τ

theorem jβ_left (i k : RowId D) (Z : BMat D) (w : Wb D) (c : Column D) :
    jβ (S := setting D) (J := Jh D) i Z (.inl (k, w)) c = if k = i then Z w c else 0 := rfl

theorem jβ_right (i k : RowId D) (Z : BMat D) (h : Jh D) (d c : Column D) :
    jβ (S := setting D) i Z (.inr (k, h, d)) c = 0 := rfl

theorem Beta.matrix {i : RowId D} {Z : BMat D} {R : RMat D} (h : Beta ws b o i Z σ τ)
    (hR : SimAt D (σ b) o R) :
    SimAt D (τ b) o (R + jβ i Z) := by
  intro l c
  change τ b (pos o l c) = R l c + jβ (S := setting D) i Z l c
  rcases l with ⟨k, w⟩ | ⟨k, j, d⟩
  · by_cases he : k = i
    · subst k
      exact (h.2.1 (w, c) trivial).trans (by
        change σ b (pos o (.inl (i, w)) c) + Z w c = _
        rw [show σ b (pos o (.inl (i, w)) c) = _ from hR _ _]
        rw [jβ_left, ite_eq_left rfl])
    · refine (h.2.2 _ ?_).trans ((hR _ _).trans ?_)
      · intro p _ heq
        have he' := (pos_eq.mp heq).1
        exact he (congrArg Prod.fst (Sum.inl.inj he')).symm
      · rw [jβ_left, ite_eq_right he, add_zero]
  · refine (h.2.2 _ ?_).trans ((hR _ _).trans ?_)
    · intro p _ heq
      exact Sum.inl_ne_inr (pos_eq.mp heq).1
    · rw [jβ_right, add_zero]

theorem Beta.earlier {i : RowId D} {Z : BMat D} (h : Beta ws b o i Z σ τ) :
    ∀ r < o, τ b r = σ b r := by
  intro r hr
  exact h.2.2 r fun p _ ↦ (hr.trans_le (pos_ge _ (.inl (i, p.1)) p.2)).ne'

end AdvancedCryptography.ExpLUT.Red.Key.Sim

end
