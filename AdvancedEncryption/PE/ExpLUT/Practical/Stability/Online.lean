import PE.ExpLUT.Practical.Stability.Project

namespace AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

/-! The exact real linear operator with the same quantized roots and
offline LDL coefficients as SpectralSampler. Only the online arithmetic
is replaced by exact operations in this operator. -/
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}

open scoped ComplexConjugate
variable (I : Input p) (P : Profile p)

abbrev Spectrum (p : Params) := SpectralSampler.Row p → Fin p.n → ℂ

def forward : (Seed p → ℝ) →ₗ[ℝ] Spectrum p where
  toFun v a j := ∑ k, P.roots j k * (v (index a k) : ℂ)
  map_add' x y := by
    ext1 a; funext j
    simp [mul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    ext1 a; funext j
    simp only [Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _

def coeff (j : Fin p.n) (a k : Fin p.mBar) :=
  LDL.scaled (bits P) ((offline I P j).D k) ((offline I P j).L k a)

def blocks : Spectrum p →ₗ[ℝ] Spectrum p where
  toFun w a j := match a with
    | .inr k => w (.inr k) j * (bottomRoot P : ℂ)
    | .inl i => (∑ k, block I P j k i * w (.inr k) j) * (SpectralSampler.cross P : ℂ) +
        ∑ k, coeff I P j i k * w (.inl k) j
  map_add' x y := by
    funext a j
    cases a <;> simp [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext a j
    cases a <;> simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, mul_add,
      Finset.mul_sum, ← mul_assoc, Finset.sum_mul];
      simp only [mul_comm _ (r:ℂ), mul_assoc, ← Finset.mul_sum]

def inverse : Spectrum p →ₗ[ℝ] (Coordinate p → ℝ) where
  toFun w i := (∑ j, conj (P.roots j i.2) * w i.1 j).re / p.n
  map_add' x y := by
    funext i
    simp [mul_add, Finset.sum_add_distrib, add_div]
  map_smul' r x := by
    funext i
    simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul,
      mul_left_comm _ (r:ℂ), ← Finset.mul_sum, Complex.re_ofReal_mul]
    ring

def model := (inverse P).comp ((blocks I P).comp (forward P))

def matrix : Transform p := Matrix.of fun i j => model I P (Pi.single j 1) i

theorem matrix_apply (x : Seed p → ℝ) : matrix I P *ᵥ x = model I P x := by
  have hx : (∑ j, x j • (Pi.single j 1 : Seed p → ℝ)) = x := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← hx, map_sum]
  ext i
  simp [matrix, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

def input (z : Seed p → ℤ) := ((grid:ℝ)⁻¹) • realVec z

theorem perUnit_apply (z : Seed p → ℤ) :
    perUnit (matrix I P) *ᵥ realVec z = model I P (input z) := by
  rw [perUnit, smul_mulVec, ← mulVec_smul, matrix_apply, input]

def residues (z : Seed p → ℤ) : Seeds P := fun j => (z j : ZMod (2*P.seedCut+1))

theorem decoded_input (hg : P.grid = 48) (hc : P.seedCut = radius)
    {z : Seed p → ℤ} (hz : z ∈ good (Seed p)) (j : Seed p) :
    FixedPoint.decode P.grid (residues P z j).valMinAbs = input z j := by
  let _ : NeZero (2*P.seedCut+1) := ⟨by omega⟩
  have h := hz j
  have e : (residues P z j).valMinAbs = z j := by
    apply (ZMod.valMinAbs_spec _ _).mpr
    refine ⟨rfl, ?_⟩
    change (z j).natAbs ≤ radius at h
    rw [Set.mem_Ioc]
    constructor <;> omega
  rw [e, FixedPoint.decode, hg, div_eq_inv_mul]
  simp [input, realVec, grid]

theorem round_err (f : ℕ) (a : ℂ) : ‖LDL.roundC f a - a‖ ≤ 2 * LDL.ulp f := by
  rw [two_mul]
  exact (Complex.norm_le_abs_re_add_abs_im _).trans
    (add_le_add (FixedPoint.quantize_error f a.re) (FixedPoint.quantize_error f a.im))

theorem times_err (f : ℕ) (a b : ℂ) : ‖LDL.times f a b - a*b‖ ≤ 4 * LDL.ulp f := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [LDL.times, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
  rw [sub_sub_sub_comm, add_sub_add_comm, show 4 * LDL.ulp f =
    (LDL.ulp f + LDL.ulp f) + (LDL.ulp f + LDL.ulp f) by ring]
  exact add_le_add ((abs_sub _ _).trans (add_le_add (FixedPoint.quantize_error f _) (FixedPoint.quantize_error f _)))
    ((abs_add_le _ _).trans (add_le_add (FixedPoint.quantize_error f _) (FixedPoint.quantize_error f _)))

def whiteLoss := (p.n:ℝ) * (2 * LDL.ulp (bits P))

theorem forward_err (hg : P.grid = 48) (hc : P.seedCut = radius)
    {z : Seed p → ℤ} (hz : z ∈ good (Seed p)) (a : SpectralSampler.Row p) (j : Fin p.n) :
    ‖white P (residues P z) a j - forward P (input z) a j‖ ≤ whiteLoss P := by
  simp only [white, SpectralSampler.embed, decoded_input P hg hc hz, forward, LinearMap.coe_mk,
    AddHom.coe_mk, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun k _ => round_err _ _).trans ?_)
  simp [whiteLoss]

end
end AdvancedEncryption.ExpLUT.Practical.Stability
