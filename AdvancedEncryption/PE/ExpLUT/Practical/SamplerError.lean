import PE.ExpLUT.Practical.Assumptions
import SigabaNeoStd.Lattices.Stat
import SigabaNeoStd.Lattices.Gaussian.Facts
import SigabaNeoStd.Foundations.Game

/-! Truncation, numerical error and adaptive query composition.

`CloseTo` is total variation bounded by its last argument, in the event
convention (half the L1 distance). Numerical errors are explicit hypotheses.
-/
namespace AdvancedEncryption.ExpLUT.Practical.SamplerError

open SigabaNeo.Lattices SigabaNeo.Foundations Cslib.Probability
open scoped ENNReal
noncomputable section
variable {α : Type}

/-- Conditioning on acceptance costs at most the rejected mass. -/
theorem rejection_tv (μ : PMF α) (s : Set α) (hs : ∃ x ∈ s, x ∈ μ.support) :
    CloseTo (μ.filter s hs) μ (μ.toOuterMeasure sᶜ) := by
  classical
  apply CloseTo.symm
  rw [closeTo_iff_tsum_tsub_le, PMF.toOuterMeasure_apply]
  refine tsum_le_tsum fun x => ?_
  by_cases hx : x ∈ s
  · have h : 1 ≤ (μ.toOuterMeasure s)⁻¹ :=
      ENNReal.one_le_inv.mpr (toOuterMeasure_le_one μ s)
    rw [PMF.filter_apply, Set.indicator_of_mem hx, ← PMF.toOuterMeasure_apply]
    rw [tsub_eq_zero_of_le (le_mul_of_one_le_right (by positivity) h)]
    exact zero_le
  · rw [Set.indicator_of_mem (Set.mem_compl hx)]
    exact tsub_le_self

def integerNoise (σ : ℚ) : PMF ℤ :=
  let s := Real.sqrt (2 * Real.pi) * σ
  if h : 0 < s then gaussZ s h else PMF.pure 0

def accepted (c : ℕ) : Set ℤ := {z | z.natAbs ≤ c}

theorem accepts_zero (σ : ℚ) (c : ℕ) :
    ∃ z ∈ accepted c, z ∈ (integerNoise σ).support := by
  refine ⟨0, by simp [accepted], ?_⟩
  unfold integerNoise
  dsimp only
  split_ifs with h
  · rw [PMF.mem_support_iff, gaussZ_apply h, gw_zero, ENNReal.ofReal_one]
    exact (ENNReal.div_pos one_ne_zero ENNReal.ofReal_ne_top).ne'
  · simp

/-- Rejection and resampling on the integers precede reduction modulo m. -/
def truncatedNoise (m : ℕ) (σ : ℚ) (c : ℕ) : PMF (ZMod m) :=
  ((integerNoise σ).filter (accepted c) (accepts_zero σ c)).map fun z : ℤ => (z : ZMod m)

def errorDraw (p : Params) := truncatedNoise p.Q p.sigmaChi p.errorCutoff
def keyCoordinateDraw (p : Params) := truncatedNoise p.q p.sigma p.keyCutoff

def tail (σ : ℚ) (c : ℕ) : ℝ :=
  ((integerNoise σ).toOuterMeasure (accepted c)ᶜ).toReal

/-- For a correlated preimage sampler, apply rejection_tv to the joint
law and the simultaneous coordinate cutoff. The one-dimensional key
coordinate model alone does not describe the preimage distribution. -/
theorem sampler_tv (m : ℕ) (σ : ℚ) (c : ℕ) (impl : PMF (ZMod m))
    {δ : ℝ} (hδ : 0 ≤ δ)
    (fp : CloseTo impl (truncatedNoise m σ c) (ENNReal.ofReal δ)) :
    CloseTo impl (noise m σ) (ENNReal.ofReal (δ + tail σ c)) := by
  have eq : (integerNoise σ).map (fun z : ℤ => (z : ZMod m)) = noise m σ := by
    unfold integerNoise noise
    dsimp only
    split_ifs
    · exact (PMF.map_id _).symm
    · simp
  rw [← eq, tail, ENNReal.ofReal_add hδ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _)]
  exact fp.trans ((rejection_tv _ _ (accepts_zero σ c)).map (fun z : ℤ => (z : ZMod m)))

/-- Rejection of a whole correlated key, with no independence assumption.
The coordinates range over the coefficients of the complete key. -/
def keyBox (p : Params) : Set (Fin (p.keyLength * p.n) → ℤ) :=
  {k | ∀ i, (k i).natAbs ≤ p.keyCutoff}

theorem jointKey_tv (p : Params)
    (impl ideal : PMF (Fin (p.keyLength * p.n) → ℤ))
    (ha : ∃ k ∈ keyBox p, k ∈ ideal.support)
    {δ : ℝ} (fp : CloseTo impl (ideal.filter (keyBox p) ha) (ENNReal.ofReal δ)) :
    CloseTo impl ideal (ENNReal.ofReal δ + ideal.toOuterMeasure (keyBox p)ᶜ) :=
  fp.trans (rejection_tv ideal (keyBox p) ha)

/-- The failure probability includes an extra allowance for an abort
outside the law of completed executions. Set it to zero for total samplers. -/
theorem correctness_transfer {impl ideal : PMF α} (fail : α → Prop)
    {δ abort actual : ℝ} (hδ : 0 ≤ δ)
    (tv : CloseTo impl ideal (ENNReal.ofReal δ))
    (habort : actual ≤ prob impl fail + abort) :
    actual ≤ prob ideal fail + δ + abort := by
  have h : |prob impl fail - prob ideal fail| ≤ δ :=
    CloseTo.abs_toReal_sub_le hδ tv {x | fail x}
  linarith [(abs_le.mp h).2]

theorem failure_probability_le {impl ideal : PMF α} (fail : α → Prop)
    {δ : ℝ} (hδ : 0 ≤ δ) (h : CloseTo impl ideal (ENNReal.ofReal δ)) :
    prob impl fail ≤ prob ideal fail + δ := by
  simpa using correctness_transfer fail hδ h (abort := 0)
    (actual := prob impl fail) (by simp)

/-- State includes any transcript, adaptive query choices and private memory.
Halted states may be padded by identity transitions. -/
def queries (step : ℕ → α → PMF α) (init : PMF α) : ℕ → PMF α
  | 0 => init
  | n+1 => (queries step init n).bind (step n)

theorem queries_tv {impl ideal : ℕ → α → PMF α} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ n a, CloseTo (impl n a) (ideal n a) (ENNReal.ofReal δ))
    (init : PMF α) (Q : ℕ) :
    CloseTo (queries impl init Q) (queries ideal init Q) (ENNReal.ofReal (Q * δ)) := by
  induction Q with
  | zero => intro E; simp [queries]
  | succ n ih =>
    rw [queries, queries, Nat.cast_succ, add_mul, one_mul,
      ENNReal.ofReal_add (by positivity) hδ]
    exact ih.bind fun a _ => h n a

def advantage (world : Bool → PMF α) (accept : α → Prop) : ℝ :=
  |prob (world true) accept - prob (world false) accept|

theorem advantage_transfer {impl ideal : Bool → PMF α} (accept : α → Prop)
    {δ : Bool → ℝ} (hδ : ∀ b, 0 ≤ δ b)
    (h : ∀ b, CloseTo (impl b) (ideal b) (ENNReal.ofReal (δ b))) :
    |advantage impl accept - advantage ideal accept| ≤ δ true + δ false := by
  have bound (b : Bool) : |prob (impl b) accept - prob (ideal b) accept| ≤ δ b :=
    CloseTo.abs_toReal_sub_le (hδ b) (h b) {x | accept x}
  unfold advantage
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans ?_
  rw [sub_sub_sub_comm]
  exact (abs_sub _ _).trans (add_le_add (bound true) (bound false))

/-- Unnormalized distinguishing advantage pays for both worlds. If only
one world changes, its budget alone remains. -/
theorem query_advantage_transfer {impl ideal : Bool → ℕ → α → PMF α}
    (accept : α → Prop) (init : Bool → PMF α) (Q : ℕ)
    {δ : Bool → ℝ} (hδ : ∀ b, 0 ≤ δ b)
    (h : ∀ b n a, CloseTo (impl b n a) (ideal b n a) (ENNReal.ofReal (δ b))) :
    |advantage (fun b => queries (impl b) (init b) Q) accept -
     advantage (fun b => queries (ideal b) (init b) Q) accept| ≤
      Q * (δ true + δ false) := by
  rw [mul_add]
  exact advantage_transfer accept (δ := fun b => Q * δ b)
    (fun b => mul_nonneg (Nat.cast_nonneg _) (hδ b))
    (fun b => queries_tv (hδ b) (h b) (init b) Q)

end
end AdvancedEncryption.ExpLUT.Practical.SamplerError
