import PE.ExpLUT.Practical.IR.WordRange

/-! Bound every unscaled inverse partial sum by joint spectral energy before the final division. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform

open SpectralSampler Source ConcreteTV ConcreteSpectral
open scoped ComplexConjugate Matrix
variable {P : Profile p} {I : Input p} {d : ℕ} {s γ K L U e : ℝ} {u : Output}


variable (o : OnlineDomain P I d) (x : Seeds P) (i : SpectralSampler.Row p) (k : Fin p.n)

def invPrefix (I : Input p) (P : Profile p) (x : Seeds P) (i : SpectralSampler.Row p) (k : Fin p.n)
    (S : Finset (Fin p.n)) :=
  ∑ j ∈ S, LDL.times 64 (conj (P.roots j k)) (transformed I P x i j)

include o

theorem l1_bound : ∑ j, ‖transformed I P x i j‖ ≤ 6*10^18 := by
  apply le_of_sq_le_sq _ (by norm_num)
  exact (complex_limit (transformed I P x i)).trans ((mul_le_mul o.length_bound
    (o.colors x i) (en_pos _) (by norm_num)).trans (by norm_num))

theorem inv_prefix (S : Finset (Fin p.n)) : ‖invPrefix I P x i k S‖ < 2^64 := by
  let y := transformed I P x i
  let bound (j : Fin p.n) := 2*‖y j‖ + 4*LDL.ulp 64
  have norm (j) : ‖LDL.times 64 (conj (P.roots j k)) (y j)‖ ≤ bound j := by
    refine (times_bound _ _).trans ?_
    rw [Complex.norm_conj]
    exact add_le_add (mul_le_mul_of_nonneg_right (o.unit j k) (norm_nonneg _)) le_rfl
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum (fun j _ => norm j)).trans_lt ?_)
  have h : ∑ j ∈ S, bound j ≤ ∑ j, bound j := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ _) (fun _ _ _ => by unfold bound LDL.ulp;positivity)
  apply h.trans_lt
  rw [show ∑ j, bound j = 2*(∑ j, ‖y j‖) + p.n*(4*LDL.ulp 64) by
    simp [bound,Finset.sum_add_distrib,Finset.mul_sum]]
  exact (add_le_add (mul_le_mul_of_nonneg_left (l1_bound o x i) (by norm_num))
    (mul_le_mul_of_nonneg_right o.length_bound (by unfold LDL.ulp;positivity))).trans_lt
    (by norm_num [LDL.ulp])

theorem inv_term (j : Fin p.n) :
    ‖conj (P.roots j k)‖ * ‖transformed I P x i j‖ ≤ 2^63 := by
  rw [Complex.norm_conj]
  exact (mul_le_mul (o.unit j k) (o.color_bound x i j) (norm_nonneg _) (by norm_num)).trans
    (by norm_num)

theorem inv_center :
    |quantize 64 ((invPrefix I P x i k Finset.univ).re / p.n)| < 2^64 := by
  have hp : 1 ≤ (p.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  refine (FastWords.trunc_abs _).trans_lt ?_
  rw [abs_div,abs_of_nonneg (by positivity : 0 ≤ (p.n:ℝ))]
  exact (div_le_self (abs_nonneg _) hp).trans_lt
    ((Complex.abs_re_le_norm _).trans_lt (inv_prefix o x i k Finset.univ))

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR
