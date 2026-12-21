import PE.ExpLUT.Practical.ExtensionCounts

/-! Independent, capped retries for the signed extension sampler. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
open Cslib Cslib.Probability
open BlockSampler (gather)
open scoped ENNReal
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2400000

section

variable {α ι : Type}

/-- Each trial is a complete coefficient draw including any cutoff check.
The continuation receives fresh, independent randomness. -/
def retry (p : PMF (Option α)) : ℕ → PMF (Option α)
  | 0 => PMF.pure none
  | r+1 => p.bind fun z => match z with
    | none => retry p r
    | some x => PMF.pure (some x)

def scale (p : PMF (Option α)) (r : ℕ) := ∑ j ∈ Finset.range r, p none ^ j

variable [Fintype ι] [DecidableEq ι] [Fintype α]

def batch (p : ι → PMF (Option α)) := BlockSampler.independent p

/-- Joint laws, including the failure atom of the entire batch. -/
def BatchLaw : Prop :=
  ∀ (ι α : Type) [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF (Option α)) (r : ℕ),
    let P := batch fun i => retry (p i) r
    (∀ x, P (some x) = (∏ i, scale (p i) r) * batch p (some x)) ∧
    P none + ∏ i, (1 - p i none ^ r) = 1

theorem splitOption {α : Type} (f : Option α → ℝ≥0∞) :
    ∑' x, f x = f none + ∑' x, f (some x) := by
  rw [← (Equiv.optionEquivSumPUnit.{0, _} α).symm.tsum_eq f]
  rw [CompleteLattice.summable.tsum_sum CompleteLattice.summable]
  simp [add_comm]

private theorem retry_mass {α : Type} (p : PMF (Option α)) (r : ℕ) :
    retry p r none = p none ^ r ∧
    ∀ x, retry p r (some x) = scale p r * p (some x) := by
  classical
  induction r with
  | zero => simp [retry, scale, PMF.pure_apply]
  | succ r ih =>
    constructor
    · rw [retry, PMF.bind_apply, splitOption]
      simp [PMF.pure_apply, ih.1, pow_succ']
    · intro x
      rw [retry, PMF.bind_apply, splitOption]
      simp only [ih.2, PMF.pure_apply, Option.some.injEq, mul_ite, mul_one, mul_zero]
      rw [tsum_eq_single x]
      · simp [scale, Finset.sum_range_succ', pow_succ', ← Finset.mul_sum, add_mul, mul_assoc]
      · intro y hy
        simp [Ne.symm hy]

theorem batch_mass {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α]
    (p : ι → PMF (Option α)) (x : ι → α) :
    batch p (some x) = ∏ i, p i (some (x i)) := by
  classical
  rw [batch, BlockSampler.independent, PMF.map_apply, tsum_eq_single (fun i => some (x i))]
  · simp [gather]
  · intro y hy
    have ne : some x ≠ gather y := by
      unfold gather
      split
      · rename_i h
        intro e
        have hx := Option.some.inj e
        apply hy
        funext i
        rw [hx]
        exact (Option.some_get (h i)).symm
      · simp
    simp [ne]

theorem batch_law : BatchLaw := by
  intro ι α _ _ _ p r
  classical
  constructor
  · intro x
    rw [batch_mass, batch_mass]
    simp_rw [fun i => (retry_mass (p i) r).2]
    exact Finset.prod_mul_distrib
  · let q := fun i => retry (p i) r
    have hs (i : ι) : (∑ a : α, q i (some a)) = 1 - p i none ^ r := by
      have h := (q i).tsum_coe
      rw [splitOption, tsum_fintype] at h
      rw [← (retry_mass (p i) r).1, ← h]
      exact (ENNReal.add_sub_cancel_left (PMF.apply_ne_top (q i) none)).symm
    have h := (batch q).tsum_coe
    rw [splitOption, tsum_fintype] at h
    simp_rw [batch_mass] at h
    rw [← Fintype.prod_sum (fun i a => q i (some a))] at h
    simp_rw [hs] at h
    exact h

end

section

scoped instance : NeZero unit := ⟨by decide⟩

variable {α : Type}

def trial (p : Profile) : PMF (Option ℤ) :=
  (PMF.uniformOfFintype Triple).map (attempt p)

/-- Check the signed sample only after the first accepted triple. -/
def applyCut (p : Profile) (encode : ℤ → α) (a : Option ℤ) : Option α := do
  let z ← a
  if p.cutoff < z.natAbs then none else some (encode z)

def candidate (p : Profile) (encode : ℤ → α) (k : ℕ) : PMF (Option α) :=
  (retry (trial p) k).map (applyCut p encode)

def extension [Fintype α] (p : Profile) (encode : ℤ → α) (n r : ℕ) :=
  batch (fun _ : Fin n => retry (candidate p encode 128) r)

/-- Distribution on signed, encoded coefficients, before anchor generation. -/
def WordLaw : Prop :=
  ∀ (α : Type) [Fintype α] (encode : ℤ → α),
  (∀ p, p = short ∨ p = long →
    (∀ k, (candidate p encode k none).toReal = miss p k) ∧
    (∀ n r, (extension p encode n r none).toReal = risk p n r) ∧
    (∀ n r (x : Fin n → α), extension p encode n r (some x) =
      scale (candidate p encode 128) r ^ n *
        batch (fun _ : Fin n => candidate p encode 128) (some x)) ∧
    (∀ n ≤ 22911254528, (extension p encode n 5 none).toReal ≤ 1/2^128)) ∧
  1/2 < (extension long encode 22911254528 1 none).toReal

private def yes (p : Profile) (t : Triple) : Bool :=
  hits p (fun z => decide (z ≤ p.cutoff)) t

private def no (p : Profile) (t : Triple) : Bool :=
  hits p (fun z => decide (p.cutoff < z)) t

private def later (p : Profile) (t : Triple) : Bool :=
  (attempt p t).isNone

private noncomputable def prob (f : Triple → Bool) : ℝ≥0∞ :=
  ∑ t : Triple, if f t then PMF.uniformOfFintype Triple t else 0

private theorem prob_eq (f : Triple → Bool) :
    prob f = ↑(Finset.univ.filter fun t => f t).card / (↑(unit^3 : ℕ) : ℝ≥0∞) := by
  have hc : Fintype.card Triple = unit^3 := by
    simp only [Triple, Word, Fintype.card_prod, Fintype.card_fin]
    ring
  rw [prob, ← Finset.sum_filter]
  simp only [PMF.uniformOfFintype_apply, hc, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]

private theorem prob_ne (f : Triple → Bool) : prob f ≠ ∞ := by
  rw [prob_eq]
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by norm_num [unit])

private theorem total (p : Profile) : prob (yes p) + prob (no p) + prob (later p) = 1 := by
  unfold prob
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    ← (PMF.uniformOfFintype Triple).tsum_coe, tsum_fintype]
  refine Finset.sum_congr rfl fun t _ => ?_
  unfold yes no later hits
  cases attempt p t with
  | none => simp
  | some z =>
    by_cases h : z.natAbs ≤ p.cutoff
    · simp [h, Nat.not_lt.mpr h]
    · simp [h, Nat.lt_of_not_ge h]

private theorem probabilities (hc : TripleCounts) (p : Profile)
    (hp : p = short ∨ p = long) :
    (prob (no p)).toReal = bad p ∧ (prob (later p)).toReal = 1 - good p - bad p := by
  have h (f : ℕ → Bool) : (prob (hits p f)).toReal =
      (volume p f : ℝ) / ↑(unit^3 : ℕ) := by
    rw [prob_eq, (hc p hp).2 f, ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_natCast]
  have hy : (prob (yes p)).toReal = good p := h _
  have hn : (prob (no p)).toReal = bad p := h _
  refine ⟨hn, ?_⟩
  have e := congrArg ENNReal.toReal (total p)
  rw [ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨prob_ne _, prob_ne _⟩) (prob_ne _),
    ENNReal.toReal_add (prob_ne _) (prob_ne _), hy, hn, ENNReal.toReal_one] at e
  linarith

variable {α : Type}

private theorem recurrence (p : Profile) (encode : ℤ → α) (k : ℕ) :
    candidate p encode (k+1) none =
      prob (no p) + prob (later p) * candidate p encode k none := by
  rw [candidate, retry, trial, PMF.map_bind, PMF.bind_map, PMF.bind_apply, tsum_fintype,
    prob, prob, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun t _ => ?_
  simp only [Function.comp_apply, no, hits, later]
  split
  · rename_i e
    simp [candidate, trial, e]
  · rename_i z e
    by_cases h : p.cutoff < z.natAbs
    · simp [PMF.pure_apply, applyCut, h, e]
    · simp [PMF.pure_apply, applyCut, h, e]

private theorem capped (hc : TripleCounts) (p : Profile)
    (hp : p = short ∨ p = long) (encode : ℤ → α) (k : ℕ) :
    (candidate p encode k none).toReal = miss p k := by
  induction k with
  | zero => simp [candidate, retry, applyCut, PMF.pure_apply, miss]
  | succ k ih =>
    obtain ⟨hn,hl⟩ := probabilities hc p hp
    rw [recurrence, ENNReal.toReal_add (prob_ne _)
      (ENNReal.mul_ne_top (prob_ne _) (PMF.apply_ne_top _ _)), ENNReal.toReal_mul, hn, hl,
      ih, miss]

variable [Fintype α]

private theorem grouped (hs : BatchLaw) (hc : TripleCounts)
    (p : Profile) (hp : p = short ∨ p = long) (encode : ℤ → α) (n r : ℕ) :
    (extension p encode n r none).toReal = risk p n r := by
  let q := candidate p encode 128
  have h := (hs (Fin n) α (fun _ => q) r).2
  change extension p encode n r none + (∏ _i : Fin n, (1 - q none ^ r)) = 1 at h
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at h
  have hq : q none ^ r ≤ 1 := pow_le_one₀ bot_le (PMF.coe_le_one _ _)
  have hv : (1 - q none ^ r)^n ≠ ∞ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (pow_le_one₀ bot_le tsub_le_self)
  have e := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (PMF.apply_ne_top _ _) hv, ENNReal.toReal_pow,
    ENNReal.toReal_sub_of_le hq ENNReal.one_ne_top, ENNReal.toReal_one, ENNReal.toReal_pow,
    show (q none).toReal = miss p 128 from capped hc p hp encode 128] at e
  exact eq_sub_of_add_eq e

theorem word_law : WordLaw := by
  have hs := batch_law
  have hc := triple_counts
  have hr := risk_bounds
  intro α _ encode
  constructor
  · intro p hp
    refine ⟨capped hc p hp encode, grouped hs hc p hp encode, ?_, ?_⟩
    · intro n r x
      have e := (hs (Fin n) α (fun _ => candidate p encode 128) r).1 x
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at e
      exact e
    · intro n hn
      rw [grouped hs hc p hp]
      exact ((hr.2 p hp).2.2 n hn).2
  · rw [grouped hs hc long (Or.inr rfl)]
    exact hr.1

end

#print axioms batch_law
#print axioms word_law

end
end AdvancedEncryption.ExpLUT.Practical.Extension
