import PE.ExpLUT.Practical.FastTransform.Dual
import PE.ExpLUT.Practical.FastTransform.Affinity
import PE.ExpLUT.Practical.FastTransform.Energy

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {ι : Type} [Fintype ι]

theorem Ortho.complex {V : ι → ι → ℝ} (v : Ortho V) (A : ι → ℂ) :
    (∑ i, ‖∑ j, A j*(V i j:ℂ)‖^2) = energy A := by
  simp only [energy,Complex.sq_norm,Complex.normSq_apply,Complex.re_sum,Complex.im_sum,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,
    zero_add,← sq,Finset.sum_add_distrib]
  have he (a : ι → ℝ) : ∑ i, (∑ j, a j*V i j)^2 = ∑ j, a j^2 := by
    rw [← show a ⬝ᵥ a = ∑ j, a j^2 by simp only [dotProduct,sq],← v.sum]
    exact Finset.sum_congr rfl fun i _ => congrArg (· ^ 2) (dotProduct_comm a (V i))
  exact congrArg₂ (· + ·) (he (fun i => (A i).re)) (he (fun i => (A i).im))

theorem spectral_row_error {M : Fin n → CV n} {t : ℝ} (h : Spectral M t) (j : Fin n) :
    energy (M j) ≤ t^2*n := by
  have he := h.dual (unitVec j)
  rw [show energy (unitVec j) = 1 from en_single _,mul_one] at he
  simpa [action,Source.dual,energy,unitVec,Pi.single_apply,mul_ite] using he

def loadCoeff (X : CV p.mBar) (Y : CV p.n) (k : Fin p.tau) (a : Coordinate p) :=
  match a.1 with
  | .inl i => conj (X i) * Y a.2
  | .inr l => if l = k then Y a.2 else 0

theorem load_eq (X : Coefs p) (Y : Fin p.n → CV p.n) (z : Coordinate p → ℝ)
    (j : Fin p.n) (k : Fin p.tau) :
    stacked X (ftRows Y z) j k =
      ∑ a : Coordinate p, loadCoeff (p := p) (X k) (Y j) k a * (z a : ℂ) := by
  rw [Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [stacked,resp,ftRows,upperV,lowerV,ft,loadCoeff,Finset.mul_sum,mul_assoc,
    ite_mul]

theorem load_diff (X X' : CV p.mBar) (Y Y' : CV p.n) (k : Fin p.tau) :
    energy (loadCoeff (p := p) X Y k - loadCoeff (p := p) X' Y' k) =
      (∑ i, energy (fun l => conj (X i)*Y l - conj (X' i)*Y' l)) + energy (Y-Y') := by
  rw [energy,Fintype.sum_prod_type,Fintype.sum_sum_type]
  congr 1
  rw [Finset.sum_eq_single k]
  · simp [loadCoeff,energy]
  · intro l _ hl;simp [loadCoeff,hl]
  · simp

theorem entry_diff (x x' : ℂ) (Y Y' : CV n) :
    energy (fun l => conj x*Y l - conj x'*Y' l) ≤
      2*‖x-rot*x'‖^2*energy Y' + 2*‖x‖^2*energy (Y-rot • Y') := by
  have hr : conj rot*rot=1 := unimodular _ rot_unit
  let z := conj x * rot - conj x'
  have hz : ‖z‖ = ‖x-rot*x'‖ := by
    rw [show z=conj (x-rot*x')*rot by
      rw [map_sub,map_mul];unfold z;linear_combination conj x' * hr,
      norm_mul,Complex.norm_conj,rot_unit,mul_one]
  have hx : (fun l => conj x*Y l - conj x'*Y' l) =
      z • Y' + conj x • (Y-rot • Y') := by
    funext i; simp only [Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,z];ring
  have es (a : ℂ) (u : CV n) : energy (a • u) = ‖a‖^2*energy u := by
    simp only [energy,Pi.smul_apply,smul_eq_mul,norm_mul,mul_pow,Finset.mul_sum]
  rw [hx]
  exact (en_add _ _).trans (by rw [es,es,hz,Complex.norm_conj];exact le_of_eq (by ring))

def systemError (T : Trap p) (d : ℕ) (z : Coordinate p → ℝ) (j : Fin p.n) :=
  stacked (slots d T j) (ftRows (S p d) z) j -
    stacked (exactBlock T d j) (ftRows (idealRoots p d) z) j

variable {V : Coordinate p → Coordinate p → ℝ}
theorem system_row (v : Ortho V) (T : Trap p) (d : ℕ) (j : Fin p.n) (k : Fin p.tau) :
    (∑ i, ‖systemError T d (V i) j k‖^2) ≤
      2*energy (slots d T j k - rot • exactBlock T d j k)*energy (idealRoots p d j) +
      2*energy (slots d T j k)*energy (S p d j-rot • idealRoots p d j) +
      energy (S p d j-idealRoots p d j) := by
  have he := v.complex (loadCoeff (p := p) (slots d T j k) (S p d j) k -
      loadCoeff (p := p) (exactBlock T d j k) (idealRoots p d j) k)
  simp only [systemError,Pi.sub_apply,load_eq,← Finset.sum_sub_distrib,← sub_mul]
  simp only [Pi.sub_apply] at he
  rw [he,load_diff]
  refine add_le_add (le_trans (Finset.sum_le_sum fun i _ => entry_diff _ _ _ _) ?_) le_rfl
  rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
    ← Finset.mul_sum,← Finset.mul_sum]
  exact le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
