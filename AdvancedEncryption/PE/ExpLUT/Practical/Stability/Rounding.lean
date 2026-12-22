import PE.ExpLUT.Practical.ConvolutionChecks

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix SigabaNeo.Lattices Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! Independent Gaussian rounding at arbitrary real centers on the full integer lattice. -/
open CenterError PreimageSampling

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

theorem prod_tsum {α : Type} [Fintype α] (f : α → ℤ → ℝ≥0∞) :
    (∏ i, ∑' z, f i z) = ∑' x : α → ℤ, ∏ i, f i (x i) := by
  let e := (Fintype.equivFin α).symm
  rw [← e.prod_comp (fun i => ∑' z, f i z), prod_tsum_fin,
    ← (Equiv.arrowCongr e (Equiv.refl ℤ)).tsum_eq]
  apply tsum_congr
  intro x
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]



variable {s : ℚ}
def rounding (hs : 0 < s) (c : ι → ℝ) : PMF (ι → ℤ) :=
  ⟨fun x => ∏ i, scalar (width_pos hs) (c i) (x i), by
    have e : (∑' x : ι → ℤ, ∏ i, scalar (width_pos hs) (c i) (x i)) = 1 := by
      rw [← prod_tsum (fun i => ⇑(scalar (width_pos hs) (c i)))]
      simp
    exact e ▸ CompleteLattice.summable.hasSum⟩

theorem mod_round {m : ℕ} [NeZero m] (hs : 0 < s) (c : ι → ℝ) :
    (rounding hs c).map (fun x i => (x i : ZMod m)) =
      PMF.pi (fun i => (scalar (width_pos hs) (c i)).map (fun z : ℤ => (z : ZMod m))) := by
  classical
  ext u
  rw [PMF.map_apply, PMF.pi_apply]
  simp_rw [PMF.map_apply]
  rw [prod_tsum]
  apply tsum_congr
  intro x
  by_cases h : u = (fun i => (x i : ZMod m))
  · rw [ite_eq_left h]
    change (∏ i, scalar (width_pos hs) (c i) (x i)) = _
    exact Finset.prod_congr rfl fun i _ => (ite_eq_left (congrFun h i)).symm
  · rw [ite_eq_right h]
    obtain ⟨i,hi⟩ := not_forall.mp (mt funext h)
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

theorem round_project {p : Params} [NeZero p.q] (hs : 0 < s) (a : Coordinate p → ℤ) (f : ℕ) :
    (rounding hs (fun i => (a i : ℝ) / 2^f)).map projectCol =
      roundAll a (fun z => CDT.roundIdeal (width_pos hs) z f) := by
  rw [roundAll, show projectCol (p := p) = pack ∘ (fun x i => (x i : ZMod p.q)) from rfl,
    ← PMF.map_comp, mod_round]
  rfl

variable [DecidableEq ι]
def iso (ι : Type) [DecidableEq ι] (s : ℚ) := (variance s)⁻¹ • (1 : Matrix ι ι ℝ)

theorem iso_quad (s : ℚ) (x : ι → ℝ) : quad (iso ι s) x = (x ⬝ᵥ x)/variance s := by
  rw [quad, iso, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul, div_eq_inv_mul]

omit [Fintype ι] in
theorem iso_wide (hs : 0 < s) (hu : 16 ≤ variance s) : Wide (iso ι s) := by
  intro i
  simp only [iso, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  have hp := variance_pos hs
  refine ⟨by positivity, ?_⟩
  rw [inv_eq_one_div, div_le_div_iff₀ hp (by norm_num)]
  nlinarith [Real.pi_gt_three]

theorem iso_finite (hs : 0 < s) (hu : 16 ≤ variance s) (c : ι → ℝ) : theta (iso ι s) c ≠ ∞ :=
  theta_finite (iso_wide hs hu) hs (fun y => (iso_quad s y).ge) c

theorem rounding_apply (hs : 0 < s) (hu : 16 ≤ variance s) (c : ι → ℝ) (x : ι → ℤ) :
    rounding hs c x = kernel (quad (iso ι s) (realVec x - c)) * (theta (iso ι s) c)⁻¹ := by
  let C := ∏ i, (ENNReal.ofReal (ZLattice.gaussianMass (perp B0) (width s)
    (pt (c i))))⁻¹
  have aux (y : ι → ℤ) : rounding hs c y =
      kernel (quad (iso ι s) (realVec y - c)) * C := by
    have he (i : ι) : scalar (width_pos hs) (c i) (y i) =
        ENNReal.ofReal (Real.exp (-Real.pi * ((y i:ℝ) - c i)^2 / width s ^ 2)) *
        (ENNReal.ofReal (ZLattice.gaussianMass (perp B0) (width s) (pt (c i))))⁻¹ := by
      rw [← ENNReal.ofReal_toReal ((scalar (width_pos hs) (c i)).apply_ne_top _),
        CenterError.scalar_apply, ENNReal.ofReal_div_of_pos (ZLattice.gaussianMass_pos _ _ (width_pos hs) _),
        div_eq_mul_inv]
    change (∏ i, scalar (width_pos hs) (c i) (y i)) = _
    simp_rw [he]
    rw [Finset.prod_mul_distrib]
    congr 1
    rw [iso_quad, ← ENNReal.ofReal_prod_of_nonneg (fun _ _ => (Real.exp_pos _).le),
      ← Real.exp_sum, Convolution.kernel]
    unfold width variance
    rw [mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2*Real.pi)]
    congr 2
    unfold dotProduct realVec
    rw [Finset.sum_div, ← Finset.sum_neg_distrib, Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Pi.sub_apply]
    have hp := Real.pi_pos
    have hr : 0 < (s:ℝ) := by exact_mod_cast hs
    field_simp
  have he : theta (iso ι s) c * C = 1 := by
    rw [theta, ← ENNReal.tsum_mul_right]
    simp_rw [← aux, PMF.tsum_coe]
  rw [aux]
  congr 1
  calc
    C = (theta (iso ι s) c)⁻¹ * (theta (iso ι s) c * C) := by
      rw [← mul_assoc, ENNReal.inv_mul_cancel (theta_pos _ _).ne' (iso_finite hs hu c), one_mul]
    _ = _ := by rw [he, mul_one]

end
end AdvancedEncryption.ExpLUT.Practical.Stability
