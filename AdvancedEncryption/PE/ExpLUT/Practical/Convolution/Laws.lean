import PE.ExpLUT.Practical.Convolution.Square

/-! Probability laws on the full integer lattice, before reduction modulo q. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Cslib.Probability

-- Finite products of countable sums, as in Gadget.Projection.
private theorem prod_tsum_fin (n : ℕ) (f : Fin n → ℤ → ℝ≥0∞) :
    (∏ i, ∑' z, f i z) = ∑' x : Fin n → ℤ, ∏ i, f i (x i) := by
  induction n with
  | zero =>
    rw [tsum_eq_single (fun _ => 0)]
    · simp
    · intro x hx; exact (hx (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i => f i.succ),
      ← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq, tsum_prod',
      ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro z
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

private theorem prod_tsum {α : Type} [Fintype α] (f : α → ℤ → ℝ≥0∞) :
    (∏ i, ∑' z, f i z) = ∑' x : α → ℤ, ∏ i, f i (x i) := by
  let e := (Fintype.equivFin α).symm
  rw [← e.prod_comp (fun i => ∑' z, f i z), prod_tsum_fin,
    ← (Equiv.arrowCongr e (Equiv.refl ℤ)).tsum_eq]
  apply tsum_congr
  intro x
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]


def variance (s : ℚ) := (s : ℝ)^2
def width (s : ℚ) := Real.sqrt (2 * Real.pi) * (s : ℝ)
theorem width_pos {s : ℚ} (hs : 0 < s) : 0 < width s := by unfold width; positivity
theorem variance_pos {s : ℚ} (hs : 0 < s) : 0 < variance s := by unfold variance; positivity

def spherical (s : ℚ) (x : ι → ℤ) :=
  kernel (realVec x ⬝ᵥ realVec x / variance s)

theorem spherical_eq {s : ℚ} (hs : 0 < s) (x : ι → ℤ) :
    spherical s x = ∏ i, ENNReal.ofReal (gw (width s) (x i)) := by
  unfold gw
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le)]
  unfold spherical kernel width variance
  rw [← Real.exp_sum]
  congr 2
  rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)]
  unfold dotProduct realVec
  rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i _
  have hp := Real.pi_pos
  have hr : 0 < (s:ℝ) := by exact_mod_cast hs
  field_simp

theorem spherical_finite {s : ℚ} (hs : 0 < s) :
    (∑' x : ι → ℤ, spherical s x) ≠ ∞ := by
  simp_rw [spherical_eq hs]
  rw [← prod_tsum (fun _ : ι => fun z => ENNReal.ofReal (gw (width s) z))]
  simp_rw [tsum_gw (width_pos hs)]
  simp

def sphereLaw (ι : Type) [Fintype ι] {s : ℚ} (hs : 0 < s) : PMF (ι → ℤ) :=
  ⟨fun x => ∏ i, gaussZ (width s) (width_pos hs) (x i), by
    have e : (∑' x : ι → ℤ, ∏ i, gaussZ (width s) (width_pos hs) (x i)) = 1 := by
      rw [← prod_tsum (fun _ : ι => ⇑(gaussZ (width s) (width_pos hs)))]
      simp
    exact e ▸ CompleteLattice.summable.hasSum⟩

def normFactor (ι : Type) [Fintype ι] (s : ℚ) :=
  (ENNReal.ofReal (Mz (width s)))⁻¹ ^ Fintype.card ι

theorem sphereLaw_apply {s : ℚ} (hs : 0 < s) (x : ι → ℤ) :
    sphereLaw ι hs x = spherical s x * normFactor ι s := by
  change (∏ i, gaussZ (width s) (width_pos hs) (x i)) = _
  simp only [gaussZ_apply, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, spherical_eq hs, normFactor]

theorem sphereLaw_mod {m : ℕ} [NeZero m] {s : ℚ} (hs : 0 < s) :
    (sphereLaw ι hs).map (fun x i => (x i : ZMod m)) = PMF.pi (fun _ => noise m s) := by
  classical
  have he (u : ZMod m) : noise m s u =
      ∑' a : ℤ, if u = (a : ZMod m) then gaussZ (width s) (width_pos hs) a else 0 := by
    have hw := width_pos hs
    unfold width at hw
    simp only [noise, hw, ↓reduceDIte]
    change (((gaussZ _ hw).map fun z : ℤ => (z : ZMod m)).map id) u = _
    rw [PMF.map_id, PMF.map_apply]
    apply tsum_congr
    intro z
    split <;> simp_all [width]
  ext u
  rw [PMF.map_apply, PMF.pi_apply]
  simp_rw [he]
  rw [prod_tsum]
  apply tsum_congr
  intro x
  by_cases h : u = (fun i => (x i : ZMod m))
  · rw [ite_eq_left h]
    change (∏ i, gaussZ (width s) (width_pos hs) (x i)) = _
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

variable [DecidableEq ι]
def weight (Q : Matrix ι ι ℝ) (x : ι → ℤ) := kernel (quad Q⁻¹ (realVec x))

theorem weight_pos (Q : Matrix ι ι ℝ) : (∑' x, weight Q x) ≠ 0 :=
  ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
    (le_tsum (weight Q) 0))

variable {s t : ℚ} {A : Matrix ι κ ℝ}

theorem weight_finite (hs : 0 < s) (ht : 0 < t)
    (h : (cov A (variance s) (variance t)).PosDef) :
    (∑' x, weight (cov A (variance s) (variance t)) x) ≠ ∞ := by
  refine ne_of_lt (lt_of_le_of_lt (tsum_le_tsum ?_)
    (lt_top_iff_ne_top.mpr (spherical_finite (ι := ι) hs)))
  intro x
  apply ENNReal.ofReal_le_ofReal
  apply Real.exp_le_exp.mpr
  exact div_le_div_of_nonneg_right
    (neg_le_neg (dominate (variance_pos hs) (variance_pos ht) h (realVec x))) (by norm_num)

def perturbLaw (hs : 0 < s) (ht : 0 < t)
    (h : (cov A (variance s) (variance t)).PosDef) : PMF (ι → ℤ) :=
  PMF.normalize _ (weight_pos _) (weight_finite hs ht h)

end
end AdvancedEncryption.ExpLUT.Practical.Convolution
