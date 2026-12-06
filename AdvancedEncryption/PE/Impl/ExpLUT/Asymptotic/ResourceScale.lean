import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial

/-! A calibration for lifting finite register-analysis certificates to parameter families.
The cutoff is the unrolling threshold of the checked register analyzer. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale

def lift (base v : ℕ) : ℕ := v * base^(v-64)

@[simp] theorem small {v : ℕ} (b : ℕ) (h : v ≤ 64) : lift b v = v := by
  simp [lift,Nat.sub_eq_zero_of_le h]
@[simp] theorem zero (b : ℕ) : lift b 0 = 0 := small b (by decide)
@[simp] theorem one (b : ℕ) : lift b 1 = 1 := small b (by decide)

theorem mono {b : ℕ} (hb : 0 < b) : Monotone (lift b) := by
  intro a c h
  exact Nat.mul_le_mul h (Nat.pow_le_pow_right hb (Nat.sub_le_sub_right h 64))

theorem extens {b : ℕ} (hb : 0 < b) (x : ℕ) : x ≤ lift b x :=
  (Nat.le_mul_of_pos_right _ (Nat.pow_pos hb))

theorem add {b : ℕ} (hb : 0 < b) (x y : ℕ) :
    lift b x + lift b y ≤ lift b (x+y) := by
  unfold lift
  rw [Nat.add_mul]
  apply Nat.add_le_add <;> apply Nat.mul_le_mul_left <;> apply Nat.pow_le_pow_right hb <;> omega

theorem mul {b : ℕ} (hb : 0 < b) (x y : ℕ) :
    lift b x * lift b y ≤ lift b (x*y) := by
  by_cases hx : x = 0
  · simp [hx]
  by_cases hy : y = 0
  · simp [hy]
  have hxy : x ≤ x*y := Nat.le_mul_of_pos_right x (by omega)
  have hyx : y ≤ x*y := Nat.le_mul_of_pos_left y (by omega)
  have ex : x-64 + (y-64) ≤ x*y-64 := by
    by_cases hx' : x ≤ 64 <;> by_cases hy' : y ≤ 64 <;> try omega
    have h1 := Nat.mul_le_mul_left x (show 2 ≤ y by omega)
    have h2 := Nat.mul_le_mul_right y (show 2 ≤ x by omega)
    omega
  unfold lift
  calc x*b^(x-64)*(y*b^(y-64)) = (x*y)*(b^(x-64)*b^(y-64)) := by ring
       _ ≤ _ := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hb ex)

theorem pow_le {b : ℕ} (hb : 0 < b) (x k : ℕ) : (lift b x)^k ≤ lift b (x^k) := by
  induction k with
  | zero => simp
  | succ k ih => simpa only [pow_succ] using (Nat.mul_le_mul_right _ ih).trans (mul hb (x^k) x)

theorem max_eq {b : ℕ} (hb : 0 < b) (x y : ℕ) :
    lift b (max x y) = max (lift b x) (lift b y) := (mono hb).map_max

theorem base_le (b v : ℕ) (hb : 0 < b) (hv : 64 < v) : b ≤ lift b v := by
  calc b = b^1 := (pow_one _).symm
       _ ≤ b^(v-64) := Nat.pow_le_pow_right hb (by omega)
       _ ≤ _ := Nat.le_mul_of_pos_left _ (by omega)

theorem polynomial {b : ℕ → ℕ} (h : Cslib.PolynomiallyBounded b) (v : ℕ) :
    Cslib.PolynomiallyBounded (fun n => lift (b n) v) := (Cslib.PolynomiallyBounded.const v).mul (h.pow _)

end AdvancedEncryption.ExpLUT.Asymptotic.ResourceScale
