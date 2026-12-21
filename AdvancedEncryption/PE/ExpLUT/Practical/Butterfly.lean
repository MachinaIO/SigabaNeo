import PE.ExpLUT.Practical.LDL

/-!
Range and error through a radix-two butterfly network. Each output follows
a tree of sums and signed twiddle products. A twist uses a zero left input.
Inputs are decoded grid values. The reference uses the same wiring with
unit twiddles and exact arithmetic.
-/
namespace AdvancedEncryption.ExpLUT.Practical.Butterfly

open FixedPoint
noncomputable section

/-- Twiddles can include the sign of a subtraction or inverse conjugation. -/
inductive Trace (M : ℝ) : ℕ → ℂ → ℂ → Prop
  | input (z : ℂ) (h : ‖z‖ ≤ M) : Trace M 0 z z
  | step {d : ℕ} {x y X Y w W : ℂ}
      (left : Trace M d x X) (right : Trace M d y Y)
      (unit : ‖W‖ = 1) (approx : ‖w-W‖ ≤ 1/10^9) :
      Trace M (d+1) (x + LDL.times 64 y w) (X + Y*W)

def limit (M : ℝ) (d : ℕ) := M * (201/100)^d

private theorem product_error (a b : ℂ) :
    ‖LDL.times 64 a b - a*b‖ ≤ 1/10^18 := by
  have t : ‖LDL.times 64 a b - a*b‖ ≤ 4 * LDL.ulp 64 := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    simp only [LDL.times, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im]
    rw [sub_sub_sub_comm, add_sub_add_comm, show 4 * LDL.ulp 64 =
      (LDL.ulp 64 + LDL.ulp 64) + (LDL.ulp 64 + LDL.ulp 64) by ring]
    exact add_le_add ((abs_sub _ _).trans (add_le_add (quantize_error 64 _) (quantize_error 64 _)))
      ((abs_add_le _ _).trans (add_le_add (quantize_error 64 _) (quantize_error 64 _)))
  exact t.trans (by norm_num [LDL.ulp])

variable {M : ℝ} {d : ℕ} {x X : ℂ}

private theorem one_le (h : 1 ≤ M) (d : ℕ) : 1 ≤ limit M d :=
  one_le_mul_of_one_le_of_one_le h (one_le_pow₀ (by norm_num))

theorem propagation (h : 1 ≤ M) (t : Trace M d x X) :
    ‖x‖ ≤ limit M d ∧ ‖x-X‖ ≤ d * limit M d / 10^9 := by
  induction t with
  | input z hz => simpa [limit] using hz
  | @step d x y X Y w W _ _ hu hw hx hy =>
    have hl := one_le h d
    have hp : ‖LDL.times 64 y w - y*W‖ ≤ limit M d / 10^9 + 1/10^18 := by
      refine (norm_sub_le_norm_sub_add_norm_sub _ (y*w) _).trans ?_
      rw [← mul_sub, norm_mul, add_comm]
      refine add_le_add ?_ (product_error y w)
      rw [div_eq_mul_one_div (limit M d)]
      exact mul_le_mul hy.1 hw (norm_nonneg _) (by linarith)
    have hs : limit M (d+1) = limit M d * (201/100) := by
      unfold limit
      rw [pow_succ, mul_assoc]
    rw [hs]
    constructor
    · have hn := norm_sub_norm_le (LDL.times 64 y w) (y*W)
      rw [norm_mul, hu, mul_one] at hn
      exact (norm_add_le _ _).trans (by linarith [hx.1, hy.1])
    · rw [add_sub_add_comm]
      have hv : ‖y*W - Y*W‖ ≤ d * limit M d / 10^9 := by
        rw [← sub_mul, norm_mul, hu, mul_one]
        exact hy.2
      refine (norm_add_le _ _).trans ((add_le_add hx.2
        ((norm_sub_le_norm_sub_add_norm_sub _ (y*W) _).trans (add_le_add hp hv))).trans ?_)
      push_cast
      nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) d) (show 0 ≤ limit M d by linarith)]

/-- Depth 16 covers one twist and all 15 stages of the larger profile. -/
theorem range (hm : 1 ≤ M) (hb : M ≤ 2^47) (hd : d ≤ 16) (t : Trace M d x X) :
    ‖x‖ < 2^64 := by
  apply (propagation hm t).1.trans_lt
  unfold limit
  exact (mul_le_mul hb (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 201/100) hd)
    (by positivity) (by positivity)).trans_lt (by norm_num)

/-- Product before the add/subtract, including a bound for any component
product since both real and imaginary projections contract the norm. -/
theorem intermediate (hm : 1 ≤ M) (hb : M ≤ 2^47) (hd : d < 16)
    (t : Trace M d x X) {w W : ℂ} (hu : ‖W‖ = 1) (hw : ‖w-W‖ ≤ 1/10^9) :
    ‖x‖ * ‖w‖ < 2^64 ∧ ‖LDL.times 64 x w‖ < 2^64 := by
  have ha : ‖x‖ ≤ (2:ℝ)^47 * (201/100)^15 :=
    (propagation hm t).1.trans (mul_le_mul hb
      (pow_le_pow_right₀ (by norm_num) (show d ≤ 15 by omega)) (by positivity) (by positivity))
  have hw' : ‖w‖ ≤ 1 + 1/10^9 := by linarith [norm_sub_norm_le w W]
  have h := mul_le_mul ha hw' (norm_nonneg _) (by positivity)
  have he := norm_sub_norm_le (LDL.times 64 x w) (x*w)
  rw [norm_mul] at he
  constructor <;> linarith [product_error x w]

end
end AdvancedEncryption.ExpLUT.Practical.Butterfly
