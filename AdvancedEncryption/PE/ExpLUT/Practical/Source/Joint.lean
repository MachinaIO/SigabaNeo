import PE.ExpLUT.Practical.Source.Online

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {I : Input p} {P : Profile p} {A : Data p} {d : ℕ} {e t M : ℝ}

theorem pull_row (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (x : Coordinate p → ℝ) (a : SpectralSampler.Row p) :
    ∑ j, p.n*‖pull P x a j‖^2 ≤ 1.003 * ∑ i, x (a,i)*x (a,i) := by
  let y := fun k => x (a,k)
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  have eq (j) : p.n*‖pull P x a j‖^2 =
      (conj (ft P.roots y j) * ft P.roots y j).re / p.n := by
    have hx : pull P x a j = ft P.roots y j / (p.n:ℂ) := by
      simp [pull,ft,y,Finset.sum_div,mul_div_assoc]
    rw [hx,norm_div, Complex.norm_natCast, mul_comm (conj _), Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    field_simp
  simp_rw [eq]
  rw [← Finset.sum_div,← row_dot]
  have he := (abs_le.mp (gram_pair ht hs hp hu y y)).2
  change _ ≤ 1.003*(y ⬝ᵥ y)
  linarith [mul_le_mul_of_nonneg_right hu (dot_nonneg y),dot_nonneg y]

theorem inverse_energy (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (w : Spectrum p) (hw : ∀ a j, ‖w a j‖ ≤ M) :
    inverse P w ⬝ᵥ inverse P w ≤ 1.004*p.mB*M^2 := by
  let x := inverse P w
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  have he (a j) : 2*(conj (pull P x a j)*w a j).re ≤ p.n*‖pull P x a j‖^2 + M^2/p.n := by
    have hx := (Complex.re_le_norm (conj (pull P x a j)*w a j))
    rw [norm_mul,Complex.norm_conj] at hx
    have hl := hx.trans (mul_le_mul_of_nonneg_left (hw a j) (norm_nonneg _))
    rw [← sub_le_iff_le_add',le_div_iff₀ hn]
    linarith [sq_nonneg ((p.n:ℝ)*‖pull P x a j‖-M), mul_le_mul_of_nonneg_right hl hn.le]
  have hx (a) : ∑ j, 2*(conj (pull P x a j)*w a j).re ≤
      1.003*(∑ k, x (a,k)*x (a,k)) + M^2 := by
    refine (Finset.sum_le_sum fun j _ => he a j).trans ?_
    rw [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      mul_div_cancel₀ _ hn.ne']
    exact add_le_add (pull_row ht hs hp hu x a) le_rfl
  have hb : 2*(x ⬝ᵥ inverse P w) ≤ 1.003*(x ⬝ᵥ x) + p.mB*M^2 := by
    conv_lhs => rw [inverse_dot,pairSum, Finset.sum_comm,Finset.mul_sum]
    rw [dotProduct,Fintype.sum_prod_type]
    simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
      ← Finset.mul_sum, SpectralSampler.Row,Fintype.card_sum,Fintype.card_fin,Params.mB] using
      Finset.sum_le_sum (s := Finset.univ) fun a _ => hx a
  change x ⬝ᵥ x ≤ _
  change 2*(x ⬝ᵥ x) ≤ _ at hb
  linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.mB) (sq_nonneg M)]

theorem last_round (I : Input p) (P : Profile p) (z : Seed p → ℤ) (i : Coordinate p) :
    |decoded I P z i - inverse P (transformed I P (residues P z)) i| ≤ 5*LDL.ulp (bits P) := by
  let y := transformed I P (residues P z) i.1
  let r j := conj (P.roots j i.2)
  let a := ∑ j, LDL.times (bits P) (r j) (y j)
  let b := ∑ j, r j * y j
  have hn : 0 < (p.n : ℝ) := by exact_mod_cast (Nat.zero_le i.2.val).trans_lt i.2.isLt
  change |quantize (bits P) (a.re / p.n) - b.re / p.n| ≤ _
  refine (abs_sub_le _ (a.re / p.n) _).trans ((add_le_add (quantize_error _ _) ?_).trans
    (show LDL.ulp (bits P) + 4*LDL.ulp (bits P) ≤ 5*LDL.ulp (bits P) by linarith))
  rw [← sub_div, abs_div, abs_of_pos hn, ← Complex.sub_re, div_le_iff₀ hn]
  refine (Complex.abs_re_le_norm _).trans ?_
  unfold a b
  rw [← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun j _ =>
    times_err (bits P) (r j) (y j)).trans ?_)
  simp [mul_comm]

theorem joint {u : Accuracy} (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (hg : P.grid = 48) (hc : P.seedCut = radius)
    (hb : ∀ a j, blockLoss I P a j ≤ M)
    (hm : 1001*((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 +
      1.001*(1.004*p.mB*M^2) ≤ 2*u.c^2) :
    ErrorBound u I P (perUnit (matrix I P)) := by
  intro z hz
  let v := transformed I P (residues P z)
  let w := blocks I P (forward P (input z))
  let a := decoded I P z - inverse P v
  let b := inverse P (v-w)
  have h : decoded I P z - perUnit (matrix I P) *ᵥ realVec z = a+b := by
    rw [perUnit_apply]; unfold a b; rw [map_sub,sub_add_sub_cancel]
    rfl
  have ha : a ⬝ᵥ a ≤ ((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 := by
    have hl (i : Coordinate p) : a i * a i ≤ (5*LDL.ulp (bits P))^2 := by
      rw [← sq,← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (last_round I P z i) 2
    simpa [dotProduct,Coordinate,Params.mB] using Finset.sum_le_sum (s := Finset.univ) fun i _ => hl i
  have he : b ⬝ᵥ b ≤ 1.004*p.mB*M^2 := inverse_energy ht hs hp hu (v-w)
    (fun i j => (blocks_err I P hg hc hz i j).trans (hb i j))
  dsimp only
  rw [h]
  have hn := dot_nonneg ((1000:ℝ) • a - b)
  simp only [add_dotProduct,dotProduct_add,sub_dotProduct,dotProduct_sub,smul_dotProduct,
    dotProduct_smul,smul_eq_mul] at hn ⊢
  linarith

end
end AdvancedEncryption.ExpLUT.Practical.Source
