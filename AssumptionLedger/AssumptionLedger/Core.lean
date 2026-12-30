import SigabaNeo.Trusted.Assumption
import SigabaNeo.Trusted.Submission
import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoStd.Lattices.Regimes
import Mathlib.Order.WithBot

/-!
# Core types and monotonicity theorems of `AssumptionLedger`

`AssumptionLedger` is an independent, append-only Lake package outside `SigabaNeoStd`. Projects
never import it; only the harness and `sigaba` read it to evaluate the current strength of frozen
assumptions and determine submission eligibility.

1. **Approved heuristic catalog (`HeuristicSpec`, `HeuristicCatalog`)**: human-reviewed heuristic
   propositions (such as GSA + lattice sieving or Arora–Ge algebraic linearization).
2. **Conditional attack certificates (`AttackEntry`)**: each attack entry supplies
   * `approved : ApprovedOnly catalog heuristics` — a decidable certificate that every heuristic ID
     it cites belongs to the approved catalog; and
   * `proof : HeuristicsHold catalog heuristics → ∀ θ t, cost θ = some t → Broken (problem θ) t` —
     a kernel-checked conditional proof of `Broken` under those approved heuristics (unconditional
     when `heuristics = []`).
3. **Dual strengths via `min` (`provedStrength` and `effectiveStrength`)**:
   * `provedStrength`: minimum across unconditional (`heuristics = []`) entries only;
   * `effectiveStrength`: minimum across all entries (conservative; used for eligibility).
   Both take values in `WithTop (Size .bound)` (`⊤` when no attack in the ledger covers `θ`) and satisfy
   `effectiveStrength ≤ provedStrength` as well as append-only monotonicity (`entries₁ <+: entries₂`
   implies `strength₂ θ ≤ strength₁ θ`).
4. **Fail-closed, monotone eligibility (`EligibleAt`)**: a premise `(θ, σ, T)` is eligible when
   `effectiveStrength θ = ↑g` for a concrete bound `g : Size .bound` and `g.covers σ T`. Once `θ` is
   bounded in the ledger (`effectiveStrength θ ≠ ⊤`), appending new attacks can only shrink the
   eligible set.
-/

namespace AssumptionLedger

open SigabaNeo Filter Topology

/-! ### Order and coverage monotonicity on `Size .bound` -/

/-- Explicit lexicographic strict order characterization of `Size .bound` (`(d, e, c)`), proved from
the public `Size.separates` interface without touching internal `Size .bound` details. -/
def BoundLexLt (t u : Size .bound) : Prop :=
  t.d < u.d ∨ t.d = u.d ∧ (t.e < u.e ∨ t.e = u.e ∧ t.c < u.c)

private theorem scale_ratio_zero {t u : Size .bound}
    (h : t.d < u.d ∨ t.d = u.d ∧ t.e < u.e) :
    Tendsto (fun n => t.scale n / u.scale n) atTop (𝓝 0) := by
  have hlarge : ∀ᶠ n : ℕ in atTop, 1 < (n : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  rcases h with hd | ⟨hd, he⟩
  · have hp : 0 < (u.d : ℝ) - t.d := sub_pos.mpr (by exact_mod_cast hd)
    let r : ℝ := t.e - u.e
    have hlim := ((isLittleO_log_rpow_rpow_atTop r hp).tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2 ^ r)
    rw [zero_div] at hlim
    apply hlim.congr'
    filter_upwards [hlarge] with n hn
    have hpos : 0 < (n : ℝ) := by linarith
    have hl := Real.log_pos hn
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [Function.comp_def, Size.scale, Real.logb, r]
    rw [Real.rpow_sub hpos, Real.rpow_sub hl, Real.rpow_sub hl2,
      Real.div_rpow hl.le hl2.le, Real.div_rpow hl.le hl2.le]
    field_simp
  · have hp : 0 < (u.e : ℝ) - t.e := sub_pos.mpr (by exact_mod_cast he)
    have hlim := (tendsto_rpow_neg_atTop hp).comp
      ((Real.tendsto_logb_atTop (by norm_num : (1 : ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
    apply hlim.congr'
    filter_upwards [hlarge] with n hn
    have hl := Real.logb_pos (by norm_num : (1 : ℝ) < 2) hn
    simp only [Function.comp_apply, neg_sub, Real.rpow_sub hl, Size.scale, hd]
    field_simp

private theorem not_gt_of_lexLt {t u : Size .bound} (hlex : BoundLexLt t u) : ¬ (u < t) := by
  intro hgt
  obtain ⟨δ, η, hδ, hη, _, hsep⟩ := Size.separates hgt zero_lt_one
  have hexp : ∀ᶠ n in atTop,
      ((u.c : ℝ) + δ) * u.scale n < ((t.c : ℝ) - η) * t.scale n := by
    filter_upwards [hsep] with n hn
    have h2 : (1 : ℝ) < 2 := by norm_num
    have := (Real.rpow_lt_rpow_left_iff h2).mp hn
    simpa [Size.bound, sub_eq_add_neg] using this
  rcases hlex with hd | ⟨hd, he | ⟨he, hc⟩⟩
  · have huc : 0 < (u.c : ℝ) + δ := by
      have : 0 < (u.c : ℝ) := by exact_mod_cast u.c_pos
      linarith
    have hlim := (scale_ratio_zero (Or.inl hd)).const_mul ((t.c : ℝ) - η)
    rw [mul_zero] at hlim
    have hsmall := hlim.eventually (gt_mem_nhds huc)
    obtain ⟨n, h1, h2, hup⟩ := (hexp.and (hsmall.and u.scale_pos)).exists
    have hdiv : (u.c : ℝ) + δ < ((t.c : ℝ) - η) * (t.scale n / u.scale n) := by
      rw [← mul_div_assoc, lt_div_iff₀ hup]
      exact h1
    linarith
  · have huc : 0 < (u.c : ℝ) + δ := by
      have : 0 < (u.c : ℝ) := by exact_mod_cast u.c_pos
      linarith
    have hlim := (scale_ratio_zero (Or.inr ⟨hd, he⟩)).const_mul ((t.c : ℝ) - η)
    rw [mul_zero] at hlim
    have hsmall := hlim.eventually (gt_mem_nhds huc)
    obtain ⟨n, h1, h2, hup⟩ := (hexp.and (hsmall.and u.scale_pos)).exists
    have hdiv : (u.c : ℝ) + δ < ((t.c : ℝ) - η) * (t.scale n / u.scale n) := by
      rw [← mul_div_assoc, lt_div_iff₀ hup]
      exact h1
    linarith
  · obtain ⟨n, h1, htp⟩ := (hexp.and t.scale_pos).exists
    have hsc : u.scale n = t.scale n := by simp [Size.scale, hd, he]
    rw [hsc] at h1
    have hcoef : (u.c : ℝ) + δ < (t.c : ℝ) - η :=
      lt_of_mul_lt_mul_right h1 htp.le
    have hc' : (t.c : ℝ) < u.c := by exact_mod_cast hc
    linarith

theorem growth_lt_iff_lex (t u : Size .bound) : t < u ↔ BoundLexLt t u := by
  constructor
  · intro hlt
    rcases lt_trichotomy t.d u.d with hd | hd | hd
    · exact Or.inl hd
    · rcases lt_trichotomy t.e u.e with he | he | he
      · exact Or.inr ⟨hd, Or.inl he⟩
      · rcases lt_trichotomy t.c u.c with hc | hc | hc
        · exact Or.inr ⟨hd, Or.inr ⟨he, hc⟩⟩
        · exfalso; exact hlt.ne (Size.ext hc hd he)
        · exfalso; exact not_gt_of_lexLt (Or.inr ⟨hd.symm, Or.inr ⟨he.symm, hc⟩⟩) hlt
      · exfalso; exact not_gt_of_lexLt (Or.inr ⟨hd.symm, Or.inl he⟩) hlt
    · exfalso; exact not_gt_of_lexLt (Or.inl hd) hlt
  · intro hlex
    rcases lt_trichotomy t u with hlt | rfl | hgt
    · exact hlt
    · exfalso
      rcases hlex with hd | ⟨_, he | ⟨_, hc⟩⟩ <;> exact lt_irrefl _ ‹_›
    · exfalso; exact not_gt_of_lexLt hlex hgt

/-- Lowering an assumption's strength can only shrink the set of premises it covers. -/
theorem covers_mono_left {t₁ t₂ : Size .bound} {s : Subst} {u : Size .bound}
    (hle : t₁ ≤ t₂) (hc : t₁.covers s u) : t₂.covers s u := by
  rcases hle.lt_or_eq with hlt | rfl
  · have hlex := (growth_lt_iff_lex t₁ t₂).mp hlt
    unfold Size.covers at hc ⊢
    dsimp only at hc ⊢
    rcases hlex with hd | ⟨hd, he | ⟨he, hcc⟩⟩
    · have hk : s.k * t₁.d < s.k * t₂.d := mul_lt_mul_of_pos_left hd s.k_pos
      rcases hc with h1 | ⟨h1, _⟩
      · exact Or.inl (h1.trans hk)
      · exact Or.inl (h1 ▸ hk)
    · have hde : s.k * t₁.d = s.k * t₂.d := by rw [hd]
      have hee : s.m * t₁.d + t₁.e < s.m * t₂.d + t₂.e := by rw [hd]; linarith
      rcases hc with h1 | ⟨h1, h2 | ⟨h2, _⟩⟩
      · exact Or.inl (hde ▸ h1)
      · exact Or.inr ⟨hde ▸ h1, Or.inl (h2.trans hee)⟩
      · exact Or.inr ⟨hde ▸ h1, Or.inl (h2 ▸ hee)⟩
    · rcases hc with h1 | ⟨h1, h2 | ⟨h2, hcoef⟩⟩
      · exact Or.inl (hd ▸ h1)
      · exact Or.inr ⟨hd ▸ h1, Or.inl (by rw [← hd, ← he]; exact h2)⟩
      · refine Or.inr ⟨hd ▸ h1, Or.inr ⟨by rw [← hd, ← he]; exact h2, ?_⟩⟩
        rw [Size.coeffLe_iff _ _ _ u.c_pos] at hcoef ⊢
        refine hcoef.trans ?_
        unfold Size.substCoeff
        rw [← hd, ← he]
        have ha : 0 < (s.α : ℝ) := by exact_mod_cast s.α_pos
        have hk : 0 < (s.k : ℝ) := by exact_mod_cast s.k_pos
        have hc' : (t₁.c : ℝ) ≤ t₂.c := by exact_mod_cast hcc.le
        have hpos : 0 ≤ (s.α : ℝ) ^ (t₁.d : ℝ) * (s.k : ℝ) ^ (t₁.e : ℝ) := by positivity
        nlinarith
  · exact hc

/-! ### Approved heuristic catalog -/

/-- One human-approved heuristic proposition in the ledger. -/
structure HeuristicSpec where
  id : String
  title : String
  citation : String
  statement : Prop

abbrev HeuristicCatalog := List HeuristicSpec

/-- Whether `id` belongs to `catalog`. -/
def IsApprovedHeuristic (catalog : HeuristicCatalog) (id : String) : Bool :=
  catalog.any (·.id == id)

/-- Certificate obligation (1): every heuristic cited by an attack is in the approved catalog. -/
def ApprovedOnly (catalog : HeuristicCatalog) (ids : List String) : Prop :=
  ∀ id ∈ ids, IsApprovedHeuristic catalog id = true

instance (catalog : HeuristicCatalog) (ids : List String) :
    Decidable (ApprovedOnly catalog ids) := by
  unfold ApprovedOnly; infer_instance

/-- Proposition of one heuristic ID in `catalog` (`False` if absent). -/
def HeuristicProp (catalog : HeuristicCatalog) (id : String) : Prop :=
  match catalog.find? (·.id == id) with
  | some h => h.statement
  | none => False

/-- Conjunction of the approved heuristic propositions named in `ids`. Reduces definitionally to
`True` on `[]` and to `h₁.statement ∧ … ∧ True` on concrete IDs. -/
def HeuristicsHold (catalog : HeuristicCatalog) : List String → Prop
  | [] => True
  | id :: rest => HeuristicProp catalog id ∧ HeuristicsHold catalog rest

/-- Every heuristic in `catalog` holds. -/
def CatalogHolds (catalog : HeuristicCatalog) : Prop :=
  ∀ h ∈ catalog, h.statement

theorem CatalogHolds.heuristicProp {catalog : HeuristicCatalog} (hc : CatalogHolds catalog)
    {id : String} (happ : IsApprovedHeuristic catalog id = true) :
    HeuristicProp catalog id := by
  unfold HeuristicProp
  unfold IsApprovedHeuristic at happ
  rcases hfind : catalog.find? (·.id == id) with _ | h
  · exfalso
    rw [List.find?_eq_none] at hfind
    rw [List.any_eq_true] at happ
    obtain ⟨x, hx, hxeq⟩ := happ
    exact hfind x hx hxeq
  · rw [hfind]
    exact hc h (List.mem_of_find?_eq_some hfind)

theorem CatalogHolds.heuristicsHold {catalog : HeuristicCatalog} (hc : CatalogHolds catalog) :
    ∀ {ids : List String}, ApprovedOnly catalog ids → HeuristicsHold catalog ids
  | [], _ => trivial
  | id :: _rest, happ =>
    ⟨hc.heuristicProp (happ id List.mem_cons_self),
      hc.heuristicsHold (fun x hx => happ x (List.mem_cons_of_mem id hx))⟩

/-! ### Attack entries and dual `min` strengths -/

/-- Explicit conversion from `Option (Size .bound)` (`none` = outside attack domain) to `WithTop (Size .bound)`
(`⊤` = no bound). -/
def optToWithTop : Option (Size .bound) → WithTop (Size .bound)
  | some g => (g : WithTop (Size .bound))
  | none => ⊤

@[simp] theorem optToWithTop_some (g : Size .bound) : optToWithTop (some g) = (g : WithTop (Size .bound)) := rfl
@[simp] theorem optToWithTop_none : optToWithTop none = (⊤ : WithTop (Size .bound)) := rfl

theorem optToWithTop_eq_coe {o : Option (Size .bound)} {t : Size .bound} :
    optToWithTop o = (t : WithTop (Size .bound)) ↔ o = some t := by
  cases o with
  | none => simp [optToWithTop]
  | some g => simp [optToWithTop]

/-- One immutable attack record on `(Shape, problem)` in `AssumptionLedger`:
1. `approved` proves all cited heuristic IDs belong to `catalog`;
2. `proof` proves `Broken (problem θ) t` whenever `cost θ = some t` and those heuristics hold. -/
structure AttackEntry (catalog : HeuristicCatalog) (Shape : Type)
    (problem : Shape → ℕ → Problem) where
  id : String
  name : String
  citation : String := ""
  heuristics : List String := []
  approved : ApprovedOnly catalog heuristics := by decide
  cost : Shape → Option (Size .bound)
  proof : HeuristicsHold catalog heuristics →
    ∀ (θ : Shape) (t : Size .bound), cost θ = some t → Broken (problem θ) t

/-- Fold a list of entries at `θ` via `min` in `WithTop (Size .bound)` (`⊤` when empty). -/
def minCostAt {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem)) (θ : Shape) : WithTop (Size .bound) :=
  entries.foldr (fun e acc => min (optToWithTop (e.cost θ)) acc) ⊤

/-- Unconditionally proved strength: minimum over entries with `heuristics = []`. -/
def provedStrength {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem)) (θ : Shape) : WithTop (Size .bound) :=
  minCostAt (entries.filter (fun e => e.heuristics.isEmpty)) θ

/-- Effective (conservative) strength: minimum over all entries, including conditional proofs under
approved heuristics. -/
def effectiveStrength {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem)) (θ : Shape) : WithTop (Size .bound) :=
  minCostAt entries θ

theorem minCostAt_append {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (xs ys : List (AttackEntry catalog Shape problem)) (θ : Shape) :
    minCostAt (xs ++ ys) θ = min (minCostAt xs θ) (minCostAt ys θ) := by
  induction xs with
  | nil => simp [minCostAt]
  | cons e rest ih =>
    simp only [List.cons_append, minCostAt, List.foldr_cons] at ih ⊢
    rw [ih, min_assoc]

/-- Effective strength is the `min` of the old strength and the newly appended entries' strength. -/
theorem effectiveStrength_append {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (xs ys : List (AttackEntry catalog Shape problem)) (θ : Shape) :
    effectiveStrength (xs ++ ys) θ = min (effectiveStrength xs θ) (effectiveStrength ys θ) :=
  minCostAt_append xs ys θ

/-- Proved strength is the `min` of the old proved strength and newly appended unconditional
entries. -/
theorem provedStrength_append {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (xs ys : List (AttackEntry catalog Shape problem)) (θ : Shape) :
    provedStrength (xs ++ ys) θ = min (provedStrength xs θ) (provedStrength ys θ) := by
  unfold provedStrength
  rw [List.filter_append, minCostAt_append]

/-- Appending entries to the ledger never increases `effectiveStrength`. -/
theorem effectiveStrength_prefix_le {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {xs zs : List (AttackEntry catalog Shape problem)} (h : xs <+: zs) (θ : Shape) :
    effectiveStrength zs θ ≤ effectiveStrength xs θ := by
  obtain ⟨ys, rfl⟩ := h
  rw [effectiveStrength_append]
  exact min_le_left _ _

/-- Appending entries to the ledger never increases `provedStrength`. -/
theorem provedStrength_prefix_le {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {xs zs : List (AttackEntry catalog Shape problem)} (h : xs <+: zs) (θ : Shape) :
    provedStrength zs θ ≤ provedStrength xs θ := by
  obtain ⟨ys, rfl⟩ := h
  rw [provedStrength_append]
  exact min_le_left _ _

/-- Effective strength (which includes heuristic attacks) is always at most proved strength. -/
theorem effectiveStrength_le_provedStrength {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem)) (θ : Shape) :
    effectiveStrength entries θ ≤ provedStrength entries θ := by
  induction entries with
  | nil => rfl
  | cons e rest ih =>
    unfold effectiveStrength provedStrength minCostAt at ih ⊢
    cases he : e.heuristics.isEmpty with
    | false =>
      simp only [List.filter_cons, he, List.foldr_cons]
      exact le_trans (min_le_right _ _) ih
    | true =>
      simp only [List.filter_cons, he, List.foldr_cons]
      exact min_le_min_left _ ih

/-- Any concrete value `↑t` produced by `minCostAt` is witnessed by some entry in `entries`. -/
theorem exists_entry_of_minCostAt_eq_coe {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {θ : Shape} {t : Size .bound}
    (h : minCostAt entries θ = (t : WithTop (Size .bound))) :
    ∃ e ∈ entries, e.cost θ = some t := by
  induction entries with
  | nil =>
    simp [minCostAt] at h
  | cons e rest ih =>
    change min (optToWithTop (e.cost θ)) (minCostAt rest θ) = (t : WithTop (Size .bound)) at h
    rcases min_choice (optToWithTop (e.cost θ)) (minCostAt rest θ) with hmin | hmin
    · rw [hmin, optToWithTop_eq_coe] at h
      exact ⟨e, List.mem_cons_self, h⟩
    · rw [hmin] at h
      obtain ⟨e', hmem, hcost⟩ := ih h
      exact ⟨e', List.mem_cons_of_mem e hmem, hcost⟩

/-- Every entry's cost at `θ` bounds `effectiveStrength` from above. -/
theorem effectiveStrength_le_entry {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {e : AttackEntry catalog Shape problem}
    (hmem : e ∈ entries) (θ : Shape) :
    effectiveStrength entries θ ≤ optToWithTop (e.cost θ) := by
  induction entries with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [effectiveStrength, minCostAt, List.foldr_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih htl)

/-- Unconditional soundness: `provedStrength entries θ = ↑t` yields a kernel-checked proof of
`Broken (problem θ) t` with no heuristic hypotheses. -/
theorem provedStrength_broken {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {θ : Shape} {t : Size .bound}
    (h : provedStrength entries θ = (t : WithTop (Size .bound))) :
    Broken (problem θ) t := by
  obtain ⟨e, hmem, hcost⟩ := exists_entry_of_minCostAt_eq_coe h
  have hnil : e.heuristics = [] := List.isEmpty_iff.mp (List.mem_filter.mp hmem).2
  have hhold : HeuristicsHold catalog e.heuristics := by rw [hnil]; trivial
  exact e.proof hhold θ t hcost

/-- Unconditional refutation of any hardness claim strictly above `provedStrength`. -/
theorem provedStrength_not_hard {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {θ : Shape} {t u : Size .bound}
    (h : provedStrength entries θ = (t : WithTop (Size .bound))) (hlt : t < u) :
    ¬ Hard (problem θ) u :=
  (provedStrength_broken h).not_hard hlt

/-- Conditional soundness: under `CatalogHolds catalog`, `effectiveStrength entries θ = ↑t` yields
`Broken (problem θ) t`. -/
theorem effectiveStrength_broken {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {θ : Shape} {t : Size .bound}
    (hc : CatalogHolds catalog)
    (h : effectiveStrength entries θ = (t : WithTop (Size .bound))) :
    Broken (problem θ) t := by
  obtain ⟨e, hmem, hcost⟩ := exists_entry_of_minCostAt_eq_coe h
  exact e.proof (hc.heuristicsHold e.approved) θ t hcost

/-- Conditional refutation of any hardness claim strictly above `effectiveStrength`. -/
theorem effectiveStrength_not_hard {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {θ : Shape} {t u : Size .bound}
    (hc : CatalogHolds catalog)
    (h : effectiveStrength entries θ = (t : WithTop (Size .bound))) (hlt : t < u) :
    ¬ Hard (problem θ) u :=
  (effectiveStrength_broken hc h).not_hard hlt

/-! ### Ledger assumptions and fail-closed monotone eligibility -/

/-- A frozen assumption registered in `AssumptionLedger`, identified by its canonical value hash
`definitionHash` (`SigabaNeoStd.AssumptionHash`) together with its append-only attack list. -/
structure LedgerAssumption (catalog : HeuristicCatalog) where
  id : String
  definitionHash : String
  family : Lattices.Regimes.FrozenFamily
  entries : List (AttackEntry catalog family.Shape family.problem)

def LedgerAssumption.proved {catalog : HeuristicCatalog} (L : LedgerAssumption catalog)
    (θ : L.family.Shape) : WithTop (Size .bound) :=
  provedStrength L.entries θ

def LedgerAssumption.effective {catalog : HeuristicCatalog} (L : LedgerAssumption catalog)
    (θ : L.family.Shape) : WithTop (Size .bound) :=
  effectiveStrength L.entries θ

/-- Fail-closed eligibility against a `WithTop (Size .bound)` strength bound: requires a concrete bound
`b = ↑g` from the ledger (unanalyzed regimes `b = ⊤` are not eligible) and `g.covers σ T`. -/
def EligibleAt (b : WithTop (Size .bound)) (σ : Subst) (T : Size .bound) : Prop :=
  match b with
  | (g : Size .bound) => g.covers σ T
  | ⊤ => False

instance (b : WithTop (Size .bound)) (σ : Subst) (T : Size .bound) : Decidable (EligibleAt b σ T) := by
  cases b using WithTop.recTopCoe <;> unfold EligibleAt <;> infer_instance

/-- Every entry's cost at `θ` bounds `minCostAt` from above. -/
theorem minCostAt_le_entry {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {entries : List (AttackEntry catalog Shape problem)} {e : AttackEntry catalog Shape problem}
    (hmem : e ∈ entries) (θ : Shape) :
    minCostAt entries θ ≤ optToWithTop (e.cost θ) :=
  effectiveStrength_le_entry hmem θ

/-- Pointwise check that one attack entry's cost at `θ` (if defined) covers `(σ, T)`. -/
def EntryCovers {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (e : AttackEntry catalog Shape problem) (θ : Shape) (σ : Subst) (T : Size .bound) : Prop :=
  match e.cost θ with
  | none => True
  | some g => g.covers σ T

instance {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (e : AttackEntry catalog Shape problem) (θ : Shape) (σ : Subst) (T : Size .bound) :
    Decidable (EntryCovers e θ σ T) := by
  unfold EntryCovers
  cases e.cost θ with
  | none => exact isTrue trivial
  | some _ => exact inferInstance

/-- Pointwise characterization of `EligibleAt (minCostAt entries θ) σ T`. Checking each entry
directly avoids comparing leading coefficients `c` across entries when both entries strictly
dominate `T` in exponent `(d, e)`, allowing WHNF decision even when `θ` carries an `opaque`
constant parameter (such as `GrowingBranchingProgram.positiveWidth` in `ExpLUT`). -/
def EntriesCover {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem))
    (θ : Shape) (σ : Subst) (T : Size .bound) : Prop :=
  (entries.any fun e => (e.cost θ).isSome) = true ∧
  ∀ e ∈ entries, EntryCovers e θ σ T

instance {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem))
    (θ : Shape) (σ : Subst) (T : Size .bound) :
    Decidable (EntriesCover entries θ σ T) := by
  unfold EntriesCover
  infer_instance

theorem minCostAt_ne_top_iff {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem)) (θ : Shape) :
    minCostAt entries θ ≠ ⊤ ↔ (entries.any fun e => (e.cost θ).isSome) = true := by
  induction entries with
  | nil => simp [minCostAt]
  | cons e rest ih =>
    rw [show minCostAt (e :: rest) θ = min (optToWithTop (e.cost θ)) (minCostAt rest θ) from rfl,
      List.any_cons]
    cases hc : e.cost θ with
    | none =>
      simp only [optToWithTop_none, min_eq_right le_top, Option.isSome_none, Bool.false_or]
      exact ih
    | some g =>
      simp only [optToWithTop_some, Option.isSome_some, Bool.true_or, iff_true]
      exact ne_of_lt (lt_of_le_of_lt (min_le_left _ _) (WithTop.coe_lt_top g))

theorem eligibleAt_minCostAt_iff {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem))
    (θ : Shape) (σ : Subst) (T : Size .bound) :
    EligibleAt (minCostAt entries θ) σ T ↔ EntriesCover entries θ σ T := by
  constructor
  · intro hel
    cases hm : minCostAt entries θ using WithTop.recTopCoe with
    | top =>
      rw [hm] at hel
      cases hel
    | coe g =>
      have hne : minCostAt entries θ ≠ ⊤ := by rw [hm]; exact WithTop.coe_ne_top
      refine ⟨(minCostAt_ne_top_iff entries θ).mp hne, fun e hmem => ?_⟩
      unfold EntryCovers
      cases hc : e.cost θ with
      | none => trivial
      | some ge =>
        have hle := minCostAt_le_entry hmem θ
        rw [hm, hc, optToWithTop_some] at hle
        rw [hm] at hel
        exact covers_mono_left (WithTop.coe_le_coe.mp hle) hel
  · rintro ⟨hany, hall⟩
    have hne := (minCostAt_ne_top_iff entries θ).mpr hany
    cases hm : minCostAt entries θ using WithTop.recTopCoe with
    | top => exact (hne hm).elim
    | coe g =>
      obtain ⟨e, hmem, hc⟩ := exists_entry_of_minCostAt_eq_coe hm
      have hcov := hall e hmem
      unfold EntryCovers at hcov
      rw [hc] at hcov
      exact hcov

theorem LedgerAssumption.eligibleAt_effective_iff {catalog : HeuristicCatalog}
    (L : LedgerAssumption catalog) (θ : L.family.Shape) (σ : Subst) (T : Size .bound) :
    EligibleAt (L.effective θ) σ T ↔ EntriesCover L.entries θ σ T :=
  eligibleAt_minCostAt_iff L.entries θ σ T

/-- Executable `Bool` counterpart of `EntryCovers` avoiding runtime `Decidable` synthesis. -/
def entryCoversB {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (e : AttackEntry catalog Shape problem) (θ : Shape) (σ : Subst) (T : Size .bound) : Bool :=
  match e.cost θ with
  | none => true
  | some g => decide (g.covers σ T)

theorem entryCoversB_eq_true_iff {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (e : AttackEntry catalog Shape problem) (θ : Shape) (σ : Subst) (T : Size .bound) :
    entryCoversB e θ σ T = true ↔ EntryCovers e θ σ T := by
  unfold entryCoversB EntryCovers
  cases e.cost θ <;> simp

/-- Executable `Bool` counterpart of `EntriesCover`. -/
def entriesCoverB {catalog : HeuristicCatalog} {Shape : Type} {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem))
    (θ : Shape) (σ : Subst) (T : Size .bound) : Bool :=
  entries.any (fun e => (e.cost θ).isSome) &&
  entries.all (fun e => entryCoversB e θ σ T)

theorem entriesCoverB_eq_true_iff {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    (entries : List (AttackEntry catalog Shape problem))
    (θ : Shape) (σ : Subst) (T : Size .bound) :
    entriesCoverB entries θ σ T = true ↔ EntriesCover entries θ σ T := by
  unfold entriesCoverB EntriesCover
  simp [Bool.and_eq_true, List.all_eq_true, entryCoversB_eq_true_iff]

/-- Executable `Bool` decision procedure for `EligibleAt (L.effective θ) σ T`. -/
def LedgerAssumption.effectiveCoversB {catalog : HeuristicCatalog}
    (L : LedgerAssumption catalog) (θ : L.family.Shape) (σ : Subst) (T : Size .bound) : Bool :=
  entriesCoverB L.entries θ σ T

theorem LedgerAssumption.eligibleAt_effective_iff_bool {catalog : HeuristicCatalog}
    (L : LedgerAssumption catalog) (θ : L.family.Shape) (σ : Subst) (T : Size .bound) :
    EligibleAt (L.effective θ) σ T ↔ L.effectiveCoversB θ σ T = true :=
  (L.eligibleAt_effective_iff θ σ T).trans (entriesCoverB_eq_true_iff L.entries θ σ T).symm

/-- Once a shape has a concrete bound in the ledger (`b₂ ≠ ⊤`), lowering the bound (`b₁ ≤ b₂`)
can only disqualify premises, never make an ineligible premise eligible. -/
theorem EligibleAt.mono_of_ne_top {b₁ b₂ : WithTop (Size .bound)} {σ : Subst} {T : Size .bound}
    (hle : b₁ ≤ b₂) (hb₂ : b₂ ≠ ⊤) (hel : EligibleAt b₁ σ T) :
    EligibleAt b₂ σ T := by
  cases b₂ using WithTop.recTopCoe with
  | top => exact (hb₂ rfl).elim
  | coe g₂ =>
    cases b₁ using WithTop.recTopCoe with
    | top => cases hel
    | coe g₁ =>
      have hg : g₁ ≤ g₂ := WithTop.coe_le_coe.mp hle
      exact covers_mono_left hg hel

/-- Appending attacks to a `LedgerAssumption` preserves non-emptiness of bounds and only shrinks
eligibility on already-bounded shapes. -/
theorem EligibleAt.anti_prefix {catalog : HeuristicCatalog} {Shape : Type}
    {problem : Shape → ℕ → Problem}
    {xs zs : List (AttackEntry catalog Shape problem)}
    (hpref : xs <+: zs) {θ : Shape} (hdom : effectiveStrength xs θ ≠ ⊤)
    {σ : Subst} {T : Size .bound}
    (hel : EligibleAt (effectiveStrength zs θ) σ T) :
    EligibleAt (effectiveStrength xs θ) σ T :=
  EligibleAt.mono_of_ne_top (effectiveStrength_prefix_le hpref θ) hdom hel

/-- Ledger-backed eligibility of a submission `u : Submission P R` given a mapping `bound` from
problem registry entries `(n, θ)` to `WithTop (Size .bound)` (computed from `AssumptionLedger`). -/
def SubmissionEligible {P : Primitive} {R : Registry} (u : Submission P R)
    (bound : (n : R.Name) → R.Shape n → WithTop (Size .bound)) : Prop :=
  ∀ i, ∀ d ∈ u.deps i, EligibleAt (bound d.n d.θ) d.σ d.T

instance {P : Primitive} {R : Registry} [Fintype P.PropIndex] (u : Submission P R)
    (bound : (n : R.Name) → R.Shape n → WithTop (Size .bound)) :
    Decidable (SubmissionEligible u bound) := by
  unfold SubmissionEligible; infer_instance

/-- Apply ledger eligibility before ranking certified NAND cost functions. -/
def rankLedgerSubmissions {P : Primitive} {R : Registry} {params : Circuit.NandParameters} [Fintype P.PropIndex]
    (bound : (n : R.Name) → R.Shape n → WithTop (Size .bound))
    (entries : List (CheckedSubmission P R)) (order : List String)
    (evidence : ∀ e ∈ entries, Option (e.submission.NandCosts params)) :
    Option (List (CheckedSubmission P R)) :=
  rankSubmissions entries order (fun e ↦ decide (SubmissionEligible e.submission bound)) evidence

end AssumptionLedger
