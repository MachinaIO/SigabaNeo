import PE.ExpLUT.Practical.Source.ExactCap.Block

/-! A complete Schur step. A zero pivot is permitted precisely when its remaining row vanishes and the tail is nonnegative. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

noncomputable section
open LDL

theorem square (z b : ℂ) (d : ℝ) : ‖(d:ℂ)*z+b‖^2 =
    d^2*‖z‖^2 + d*2*(conj z*b).re + ‖b‖^2 := by
  simp only [← Complex.normSq_eq_norm_sq,Complex.normSq_apply,Complex.add_re,Complex.add_im,
    Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,Complex.conj_im,Complex.conj_re]
  ring

theorem identity {A : LDL.Mat (n+1)} (ha : Herm A) {d : ℝ} (hd : (A 0 0).re = d)
    (hp : 0 < d) (z : ℂ) (x : LDL.Vec n) :
    d * form A (Fin.cons z x) =
      ‖(d:ℂ)*z+row A x‖^2 + d * form (schur A d) x := by
  rw [split ha,reduction ha,hd,square,mul_sub,mul_div_cancel₀ _ hp.ne']
  ring

theorem positive {A : LDL.Mat (n+1)} (ha : Herm A) {d : ℝ} (hd : (A 0 0).re = d)
    (hp : 0 < d) : Nonnegative A ↔ Nonnegative (schur A d) := by
  constructor
  · intro h x
    let z := -row A x/(d:ℂ)
    have hz : (d:ℂ)*z+row A x = 0 := by
      unfold z
      rw [mul_div_cancel₀ _ (by exact_mod_cast hp.ne' : (d:ℂ) ≠ 0)]
      exact neg_add_cancel _
    have ht := mul_nonneg hp.le (h (Fin.cons z x))
    rw [identity ha hd hp,hz,norm_zero,zero_pow (by decide : 2 ≠ 0),zero_add] at ht
    exact nonneg_of_mul_nonneg_right ht hp
  · intro h v
    rw [← Fin.cons_self_tail v]
    apply nonneg_of_mul_nonneg_right _ hp
    rw [identity ha hd hp]
    exact add_nonneg (sq_nonneg _) (mul_nonneg hp.le (h _))

theorem corner_nonneg {A : LDL.Mat (n+1)} (h : Nonnegative A) : 0 ≤ (A 0 0).re := by
  simpa [form,Fin.sum_univ_succ] using h (Fin.cons 1 0)

theorem null_cross {A : LDL.Mat (n+1)} (ha : Herm A) (h : Nonnegative A)
    (hd : (A 0 0).re = 0) (x : LDL.Vec n) : row A x = 0 := by
  by_contra hb
  have hn := pow_ne_zero 2 (norm_ne_zero_iff.mpr hb)
  let t := (form (tail A) x+1)/(2*‖row A x‖^2)
  have ht : t*(2*‖row A x‖^2) = form (tail A) x+1 :=
    div_mul_cancel₀ _ (mul_ne_zero (by norm_num) hn)
  have he := h (Fin.cons (-(t:ℂ)*row A x) x)
  have hz : (conj (-(t:ℂ)*row A x)*row A x).re = -t * ‖row A x‖^2 := by
    rw [map_mul,map_neg,Complex.conj_ofReal,mul_assoc,mul_comm (conj _),Complex.mul_conj,
      ← Complex.ofReal_neg,← Complex.ofReal_mul,Complex.ofReal_re,Complex.normSq_eq_norm_sq]
  rw [split ha,hd,hz] at he
  linarith only [he,ht]

theorem zero {A : LDL.Mat (n+1)} (ha : Herm A) (hd : (A 0 0).re = 0) :
    Nonnegative A ↔ (∀ i : Fin n, A 0 i.succ = 0) ∧ Nonnegative (tail A) := by
  constructor
  · intro h
    constructor
    · intro i
      simpa [row] using null_cross ha h hd (fun j => if j = i then 1 else 0)
    · intro x
      simpa [split ha] using h (Fin.cons 0 x)
  · rintro ⟨h₀,ht⟩ v
    rw [← Fin.cons_self_tail v,split ha,hd]
    simpa [row,h₀] using ht (Fin.tail v)

#print axioms positive
#print axioms zero
end

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
