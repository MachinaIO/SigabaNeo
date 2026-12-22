import PE.ExpLUT.Practical.Source.Fourier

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

abbrev Vec (p : Params) := Fin p.n → ℝ
def ft (R : Fin p.n → Fin p.n → ℂ) (x : Vec p) (j : Fin p.n) :=
  ∑ i, R j i * (x i : ℂ)

theorem plancherel {d : ℕ} (hn : p.n = 2*2^d) (x y : Vec p) :
    ∑ j, (conj (ft (idealRoots p d) x j) * ft (idealRoots p d) y j).re =
      p.n * (x ⬝ᵥ y) := by
  let R := idealRoots p d
  have h (j) : conj (ft R x j) * ft R y j = ∑ i, ∑ k,
      conj (R j i) * R j k * ((x i:ℂ) * y k) := by
    simp only [ft, map_sum, Finset.sum_mul, Finset.mul_sum, map_mul, Complex.conj_ofReal]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  change ∑ j, (conj (ft R x j) * ft R y j).re = _
  rw [← Complex.re_sum]
  simp_rw [h]
  rw [Finset.sum_comm]
  have h' (i : Fin p.n) : ∑ j, ∑ k, conj (R j i) * R j k * ((x i:ℂ) * y k) =
      p.n * ((x i:ℂ) * y i) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, R, orthogonal hn, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp_rw [h']
  simp [dotProduct, Complex.re_sum, Complex.mul_re, Finset.mul_sum]

theorem plancherel_sq {d : ℕ} (hn : p.n = 2*2^d) (x : Vec p) :
    ∑ j, ‖ft (idealRoots p d) x j‖^2 = p.n * (x ⬝ᵥ x) := by
  rw [← plancherel hn]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_comm, Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]

variable {P : Profile p} {d : ℕ} {e t : ℝ}

theorem ft_error (ht : Table P d e) (hs : p.n*e^2 ≤ t^2) (x : Vec p) (j : Fin p.n) :
    ‖ft P.roots x j - ft (idealRoots p d) x j‖^2 ≤ t^2 * (x ⬝ᵥ x) := by
  unfold ft
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  let f := fun i => ‖P.roots j i - idealRoots p d j i‖
  have hf : ∑ i, f i ^ 2 ≤ t^2 := by
    refine le_trans (Finset.sum_le_sum (g := fun _ => e^2) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ht.near j i) 2) ?_
    simpa using hs
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f (fun i => |x i|)).trans ?_
  simp only [sq_abs]
  exact mul_le_mul_of_nonneg_right hf (by positivity) |>.trans (by simp [dotProduct,sq])

def rowGram (P : Profile p) (x : Vec p) (k : Fin p.n) :=
  (∑ j, (conj (ft P.roots x j) * P.roots j k).re) / p.n

theorem row_dot (P : Profile p) (x y : Vec p) :
    (rowGram P x ⬝ᵥ y) =
      (∑ j, (conj (ft P.roots x j) * ft P.roots y j).re) / p.n := by
  unfold dotProduct rowGram
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [ft, Finset.mul_sum, Complex.re_sum, ← mul_assoc, Complex.re_mul_ofReal]

theorem product_err (x y a b : ℂ) (hp : 0 < t) (hs : t ≤ 1/1000) :
    2*t * |(conj x * y).re - (conj a * b).re| ≤
      1.001 * (‖x-a‖^2 + ‖y-b‖^2) + t^2 * (‖a‖^2 + ‖b‖^2) := by
  rw [← Complex.sub_re]
  have h : ‖conj x*y-conj a*b‖ ≤ ‖x-a‖*‖b‖ + ‖a‖*‖y-b‖ + ‖x-a‖*‖y-b‖ := by
    rw [show conj x*y-conj a*b = conj (x-a)*b + conj a*(y-b) + conj (x-a)*(y-b) by
      rw [map_sub]; ring]
    refine (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans ?_)
    simp only [norm_mul,Complex.norm_conj,le_refl]
  refine (mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans h) (by positivity)).trans ?_
  linarith [sq_nonneg (‖x-a‖-t*‖b‖), sq_nonneg (‖y-b‖-t*‖a‖),
    mul_le_mul_of_nonneg_right hs (mul_nonneg (norm_nonneg (x-a)) (norm_nonneg (y-b))),
    sq_nonneg (‖x-a‖-‖y-b‖)]

theorem gram_pair (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (x y : Vec p) :
    |rowGram P x ⬝ᵥ y - x ⬝ᵥ y| ≤ 1.001 * t * (x ⬝ᵥ x + y ⬝ᵥ y) := by
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  rw [row_dot, div_sub' hn.ne', abs_div, abs_of_pos hn, div_le_iff₀ hn,
    ← plancherel ht.size x y, ← Finset.sum_sub_distrib]
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 2*t)).mp
  let R := idealRoots p d
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
  rw [Finset.mul_sum]
  refine (Finset.sum_le_sum fun j _ =>
    product_err (ft P.roots x j) (ft P.roots y j) (ft R x j) (ft R y j) hp hu).trans ?_
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, R, plancherel_sq ht.size]
  have h (z : Vec p) : (∑ j, ‖ft P.roots z j - ft R z j‖ ^ 2) ≤
      p.n * (t^2 * (z ⬝ᵥ z)) := by
    simpa using Finset.sum_le_sum (s := Finset.univ) fun j _ => ft_error ht hs z j
  unfold R at *
  linarith [h x, h y, mul_nonneg hn.le (mul_nonneg (sq_nonneg t) (dot_nonneg x)),
    mul_nonneg hn.le (mul_nonneg (sq_nonneg t) (dot_nonneg y))]

theorem gram_norm (ht : Table P d e) (hs : p.n*e^2 ≤ t^2)
    (hp : 0 < t) (hu : t ≤ 1/1000) (x : Vec p) :
    |rowGram P x ⬝ᵥ rowGram P x - x ⬝ᵥ x| ≤ 4.02*t*(x ⬝ᵥ x) := by
  have h := gram_pair ht hs hp hu x (rowGram P x)
  rw [dotProduct_comm x (rowGram P x)] at h
  have k := (abs_sub_le _ _ _).trans (add_le_add h (gram_pair ht hs hp hu x x))
  have f : 0 ≤ 4.02*t*(x ⬝ᵥ x) := mul_nonneg (by positivity) (dot_nonneg x)
  apply (mul_le_mul_iff_right₀ (show 0 < 1 - 1.001*t by linarith)).mp
  linarith [mul_le_mul_of_nonneg_left (le_abs_self
    (rowGram P x ⬝ᵥ rowGram P x - x ⬝ᵥ x)) hp.le, mul_le_mul_of_nonneg_right hu f]

end
end AdvancedEncryption.ExpLUT.Practical.Source
