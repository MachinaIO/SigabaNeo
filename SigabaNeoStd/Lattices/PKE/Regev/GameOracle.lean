import SigabaNeoStd.Lattices.PKE.Regev.GameWords

/-!
# The random oracle of the Regev problem, on the shared history

The problem's oracle is the join of the one random oracle: an implementation satisfying its
properties answers the first two algorithms with the lazy table (`model`, read through its
history, `StatefulOracle.toImpl`). On a history whose posterior table is a point mass (`Rep`), a
query of `Hash` is the lazy table's step, and the posterior after the answer is again a point mass.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.DSL Cslib
open Regev.Math (unif matrixBits)

noncomputable section

/-- The table of the random oracle at `κ`. -/
abbrev ROTable (κ : ℕ) := Bits ⇀ BitVec (matrixBits κ)

/-- The lazy random oracle of the problem at `κ`. -/
abbrev model (κ : ℕ) : StatefulOracle 2 (ROTable κ) :=
  Oracles.RandomOracle.model matrixBits κ

/-- The view of the problem's oracle implemented by `I`, as in the games of the primitive. -/
abbrev roExt (I : ℕ → OracleImpl Regev.Math.oracle.ops) (κ : ℕ) : Ext :=
  Ext.of Regev.Math.oracle (I κ)

/-- An implementation family of the problem's oracle satisfying its properties is the lazy random
oracle, joined with an implementation of no oracle. -/
theorem holds_eq {I : ℕ → OracleImpl Regev.Math.oracle.ops} (hI : Regev.Math.oracle.Holds I) :
    ∃ K : ℕ → OracleImpl 0, I = fun κ => (model κ).toImpl.append (K κ) := by
  obtain ⟨J, K, hJ, -, rfl⟩ := hI
  change J = fun κ => (model κ).toImpl at hJ
  exact ⟨K, by subst hJ; rfl⟩

/-- The history the lazy table reads: the entries of the random oracle's two algorithms. -/
def hist (L : List ExtEntry) : List (Fin 2 × Bits × Bits) :=
  OracleImpl.leftPart (a := 2) (b := 0)
    (L.filterMap fun e => if h : e.1 < 2 + 0 then some (⟨e.1, h⟩, e.2) else none)

@[simp] theorem hist_nil : hist [] = [] := rfl

theorem hist_append (L : List ExtEntry) (x a : Bits) :
    hist (L ++ [(0, x, a)]) = hist L ++ [(0, x, a)] := by
  simp only [hist, List.filterMap_append, OracleImpl.leftPart]
  rfl

theorem answer_zero {I : ℕ → OracleImpl Regev.Math.oracle.ops} {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (κ : ℕ) (L : List ExtEntry) (x : Bits) :
    (roExt I κ).answer L (0, x) = (model κ).toImpl (hist L) (0, x) := by
  subst hI
  rfl

/-- One query of `Hash` on the table `T`. -/
theorem step_hash (κ : ℕ) (x : Bits) (T : ROTable κ) :
    (model κ).step 0 x T = match (T.get x : Option (BitVec (matrixBits κ))) with
      | some y => (PMF.pure (bits y, T) : PMF (Bits × ROTable κ))
      | none => (unif (BitVec (matrixBits κ))).map fun y => (bits y, T.set x y) := by
  simp only [model, Oracles.RandomOracle.model, Matrix.cons_val_zero,
    StatefulOracle.inputs_one, Prog.fromBits_word, StatefulOracle.encode]
  cases T.get x with
  | some y => simp
  | none =>
    simp only [PMF.map_bind, PMF.pure_map]
    rfl

/-- The posterior is a point mass when the answer determines the next state. -/
theorem observe_eq_pure {σ : Type} (d : PMF (Bits × σ)) (a : Bits) (s₀ : σ)
    (hs : ∀ s, (a, s) ∈ d.support → s = s₀) (ha : (a, s₀) ∈ d.support) :
    StatefulOracle.observe d a = PMF.pure s₀ := by
  have hm : (d.map Prod.fst) a ≠ 0 :=
    (PMF.mem_support_iff _ _).mp ((PMF.mem_support_map_iff _ _ _).mpr ⟨_, ha, rfl⟩)
  ext s
  have h := StatefulOracle.observe_mul d a s
  by_cases e : s = s₀
  · subst e
    have h₀ := h
    have hsum := (StatefulOracle.observe d a).tsum_coe
    rw [tsum_eq_single s] at hsum
    · rw [hsum, PMF.pure_apply, ite_eq_left rfl]
    · intro s' hs'
      have h' := StatefulOracle.observe_mul d a s'
      have hz : d (a, s') = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm' => hs' (hs s' hm')
      rw [hz] at h'
      exact (mul_eq_zero.mp h').resolve_left hm
  · have hz : d (a, s) = 0 := (PMF.apply_eq_zero_iff _ _).mpr fun hm' => e (hs s hm')
    rw [hz] at h
    rw [(mul_eq_zero.mp h).resolve_left hm, PMF.pure_apply, ite_eq_right e]

/-- The posterior table after the history is the point mass `T`. -/
def Rep (κ : ℕ) (L : List ExtEntry) (T : ROTable κ) : Prop :=
  (model κ).replay (hist L) = PMF.pure T

theorem rep_nil (κ : ℕ) : Rep κ [] ∅ := rfl

theorem step_hash_det (κ : ℕ) (x : Bits) (T : ROTable κ) (a : Bits) (T₁ T₂ : ROTable κ)
    (h₁ : (a, T₁) ∈ ((model κ).step 0 x T).support)
    (h₂ : (a, T₂) ∈ ((model κ).step 0 x T).support) : T₁ = T₂ := by
  rw [step_hash] at h₁ h₂
  cases hT : T.get x with
  | some y =>
    rw [hT] at h₁ h₂
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h₁ h₂
    rw [h₁.2, h₂.2]
  | none =>
    rw [hT] at h₁ h₂
    obtain ⟨y₁, -, e₁⟩ := (PMF.mem_support_map_iff _ _ _).mp h₁
    obtain ⟨y₂, -, e₂⟩ := (PMF.mem_support_map_iff _ _ _).mp h₂
    simp only [Prod.mk.injEq] at e₁ e₂
    have hy : y₁ = y₂ := HasBits.bits_injective (e₁.1.trans e₂.1.symm)
    rw [← e₁.2, ← e₂.2, hy]

/-- After a query of `Hash`, the posterior table is the table the lazy step reached. -/
theorem rep_append {κ : ℕ} {L : List ExtEntry} {T : ROTable κ} (hT : Rep κ L T) (x : Bits)
    {a : Bits} {T' : ROTable κ} (h : (a, T') ∈ ((model κ).step 0 x T).support) :
    Rep κ (L ++ [(0, x, a)]) T' := by
  unfold Rep at hT ⊢
  rw [hist_append, StatefulOracle.replay_append, hT, PMF.pure_bind]
  exact observe_eq_pure _ a T' (fun s hs => step_hash_det κ x T a s T' hs h) h

/-- A query of `Hash` on a history with a point-mass posterior. -/
theorem query_hash {I : ℕ → OracleImpl Regev.Math.oracle.ops} {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) {κ : ℕ} (E : Ext)
    (hops : E.ops = 2) (hpub : E.isPublic 0 = true) (hans : E.answer = (roExt I κ).answer)
    (priv : Bool) {L : List ExtEntry} {T : ROTable κ} (hT : Rep κ L T) (x : Bits) :
    E.query priv 0 x L = ((model κ).step 0 x T).map fun r => (r.1, L ++ [(0, x, r.1)]) := by
  have hc : 0 < E.ops ∧ (priv = true ∨ E.isPublic 0 = true) := ⟨by omega, Or.inr hpub⟩
  unfold Ext.query
  simp only [hc]
  rw [hans, answer_zero hI, StatefulOracle.toImpl, hT,
    PMF.pure_bind, PMF.map_comp]
  rfl

end

end SigabaNeo.Lattices.PKE.Regev
