import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# Word arithmetic for `Wide<L>` in `cuda/fixed.cuh`

The low limb is `x % B` and the rest of the buffer is `x / B`. Each
operation reads its operands before overwriting them. The specification
lemmas let the division and cutoff proofs use the packed operations of
`Fixed`, including the 14-by-14 word square in each refinement.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Fixed.Wide

set_option exponentiation.threshold 512

private abbrev B : ℕ := 2^32

/-- Add a single word, stopping as soon as the incoming carry is zero. -/
def add : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, v =>
    if v = 0 then x % B^(n+1) else
    let low := (x % B + v) % B
    low + B * add n (x/B) (if low < v then 1 else 0)

theorem add_eq (n x v : ℕ) (hv : v < 2^32) : add n x v = Fixed.add n x v := by
  unfold Fixed.add
  rw [pow_mul]
  induction n generalizing x v with
  | zero => simp [add, Nat.mod_one]
  | succ n ih =>
    rw [add]
    split
    · subst v
      simp [B]
    have h : (x+v) / B = x/B + if (x % B + v) % B < v then 1 else 0 := by
      unfold B
      split <;> omega
    dsimp only
    have hh : (if (x % B + v) % B < v then 1 else 0) < 2^32 := by split <;> decide
    rw [ih _ _ hh, pow_succ' (2^32) n, Nat.mod_mul, Nat.mod_add_mod]
    rw [show (x+v) / 2^32 = _ from h, Nat.mod_add_mod]

/-- The high bit of a wrapped unsigned subtraction is the outgoing borrow. -/
def sub : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _ => 0
  | n+1, x, y, c =>
    let t := (x % B + 2^64 - y % B - c) % 2^64
    t % B + B * sub n (x/B) (y/B) (t / 2^63)

private theorem drop_lt {x n : ℕ} (h : x < B*B^n) : x/B < B^n :=
  (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [Nat.mul_comm])

private theorem sub_aux (n x y c : ℕ) (hx : x < B^n) (hy : y < B^n) (hc : c ≤ 1) :
    sub n x y c = (x + B^n - y - c) % B^n := by
  induction n generalizing x y c with
  | zero => simp [sub, Nat.mod_one]
  | succ n ih =>
    rw [pow_succ'] at hx hy ⊢
    let t := (x % B + 2^64 - y % B - c) % 2^64
    have hb : t / 2^63 ≤ 1 := by unfold t; omega
    have hdiv : (x + B*B^n - y - c) / B = x/B + B^n - y/B - t/2^63 := by
      dsimp only [t, B] at *
      omega
    have hmod : (x + B*B^n - y - c) % B = t % B := by
      dsimp only [t, B] at *
      omega
    simp only [sub]
    rw [ih _ _ _ (drop_lt hx) (drop_lt hy) hb, Nat.mod_mul (a := B) (b := B^n), hdiv, hmod]

theorem sub_eq (n x y : ℕ) (hx : x < 2^(32*n)) (hy : y < 2^(32*n)) :
    sub n x y 0 = Fixed.sub n x y := by
  unfold Fixed.sub
  rw [pow_mul] at hx hy ⊢
  exact sub_aux n x y 0 hx hy (by decide)

/-- Each limb receives the previous limb's most significant bit. The
descending CUDA loop reads the previous limb before overwriting it. -/
def shl : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | n+1, x, c => ((2*(x%B) % B) ||| c) + B * shl n (x/B) (x%B / 2^31)

private theorem shl_aux (n x c : ℕ) (hc : c < 2) :
    shl n x c = (2*x+c) % B^n := by
  induction n generalizing x c with
  | zero => simp [shl, Nat.mod_one]
  | succ n ih =>
    have h : 2*(x%B) % B = 2^1 * (x % 2^31) := by unfold B; omega
    have hdiv : (2*x+c) / B = 2*(x/B) + x%B / 2^31 := by unfold B; omega
    have hmod : (2*x+c) % B = 2^1 * (x % 2^31) + c := by unfold B; omega
    rw [shl, ih _ _ (by unfold B; omega), h, ← Nat.two_pow_add_eq_or_of_lt (i := 1) hc,
      pow_succ' B n, Nat.mod_mul, hdiv, hmod]

theorem shl_eq (n x : ℕ) : shl n x 0 = Fixed.shl n x := by
  rw [Fixed.shl, pow_mul]
  exact shl_aux n x 0 (by decide)

/-- One row of schoolbook multiplication. The last word is the final
carry, stored above the previously accumulated partial product. -/
def row : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, _, c => c % B
  | n+1, a, y, z, c =>
    let v := (a * (y%B) + z%B + c) % 2^64
    v%B + B * row n a (y/B) (z/B) (v/B)

private theorem row_eq (n a y z c : ℕ) (ha : a < 2^32) (hy : y < B^n)
    (hz : z < B^n) (hc : c < 2^32) :
    row n a y z c = a*y + z + c := by
  induction n generalizing y z c with
  | zero =>
    simp only [pow_zero, Nat.lt_one_iff] at hy hz
    subst y
    subst z
    simpa only [row, Nat.mul_zero, zero_add] using Nat.mod_eq_of_lt hc
  | succ n ih =>
    rw [pow_succ'] at hy hz
    let v := a * (y%B) + z%B + c
    have hv : v < 2^64 := by
      have := Nat.mul_le_mul (show a ≤ 2^32-1 by omega) (show y%B ≤ 2^32-1 by unfold B; omega)
      unfold v B at *
      omega
    have he : v % B + B * (v / B) = v := Nat.mod_add_div v B
    have hb : v/B < 2^32 := (Nat.div_lt_iff_lt_mul (by decide)).mpr hv
    simp only [row]
    rw [Nat.mod_eq_of_lt hv, ih _ _ _ (drop_lt hy) (drop_lt hz) hb]
    change v%B + B * (a * (y/B) + z/B + v/B) = _
    calc
      _ = v%B + B * (v/B) + B * (a * (y/B) + z/B) := by ring
      _ = a*(y%B + B*(y/B)) + (z%B + B*(z/B)) + c := by rw [he]; unfold v; ring
      _ = _ := by rw [Nat.mod_add_div, Nat.mod_add_div]

/-- Each new row starts at offset `i`, leaving the low `i` words intact. -/
def product (n x y : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 =>
    let z := product n x y i
    z % B^i + B^i * row n (word x i) y (z/B^i) 0

private theorem product_eq (n x y : ℕ) (hy : y < 2^(32*n)) (i : ℕ) :
    product n x y i = x % B^i * y := by
  rw [pow_mul] at hy
  induction i with
  | zero => simp [product, Nat.mod_one]
  | succ i ih =>
    have hp : 0 < B^i := by unfold B; positivity
    have hz : (x % B^i * y)/B^i < B^n :=
      (Nat.div_lt_iff_lt_mul hp).mpr (by
        rw [Nat.mul_comm (B^n)]
        exact Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt x hp) hy)
    have hw : word x i < 2^32 := Nat.mod_lt _ (by decide)
    rw [product, ih, row_eq _ _ _ _ 0 hw hy hz (by decide), pow_succ B i,
      Nat.mod_mul (a := B^i) (b := B), word, pow_mul]
    have he := Nat.mod_add_div (x % B^i * y) (B^i)
    change x % B^i * y % B^i + B^i * (x / B^i % B * y + x % B^i * y / B^i + 0) =
      (x % B^i + B^i * (x / B^i % B)) * y
    rw [Nat.add_zero, Nat.mul_add, Nat.add_comm (B^i * (x / B^i % B * y)), ← Nat.add_assoc, he,
      Nat.add_mul, Nat.mul_assoc]

theorem mul_eq (n x y : ℕ) (hx : x < 2^(32*n)) (hy : y < 2^(32*n)) :
    product n x y n = x*y := by
  rw [product_eq n x y hy, Nat.mod_eq_of_lt (show x < B^n by rwa [pow_mul] at hx)]

/-- Compare the most significant words first. -/
def ge : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | i+1, x, y =>
    if word x i = word y i then ge i x y else decide (word y i < word x i)

private theorem ordered (x y p a b : ℕ) (hp : 0 < p) (h : a < b) :
    x%p + p*a < y%p + p*b := by
  calc
    _ < p + p*a := Nat.add_lt_add_right (Nat.mod_lt x hp) _
    _ = p*(a+1) := by ring
    _ ≤ p*b := Nat.mul_le_mul_left _ h
    _ ≤ _ := Nat.le_add_left _ _

theorem ge_iff (n x y : ℕ) : ge n x y = true ↔ y % 2^(32*n) ≤ x % 2^(32*n) := by
  rw [pow_mul]
  induction n with
  | zero => simp [ge, Nat.mod_one]
  | succ n ih =>
    have hp : 0 < B^n := by unfold B; positivity
    rw [ge, pow_succ (2^32) n, Nat.mod_mul (x := y), Nat.mod_mul (x := x)]
    change _ ↔ y % B^n + B^n * (y / B^n % B) ≤ x % B^n + B^n * (x / B^n % B)
    simp only [word, pow_mul]
    split
    next h => rw [h, Nat.add_le_add_iff_right, ih]
    next h =>
      rw [decide_eq_true_eq]
      exact ⟨fun lt ↦ (ordered y x _ _ _ hp lt).le, fun le ↦
        (lt_or_gt_of_ne h).resolve_left fun lt ↦ (ordered x y _ _ _ hp lt).not_ge le⟩

/-- The square used by the tie breaker reads the upper 14 words of
the exact 28-word product. -/
theorem square_eq (x : ℕ) (h : x < 2^448) :
    slice (product 14 x x 14) 14 14 = square x := by
  rw [mul_eq 14 _ _ h h, square]

/-- All three buffers in the construction of the initial value, including
the propagation of both unit increments. -/
theorem initial_eq (r : ℕ) :
    sub 14 0 (add 14 (slice (product 8 piUp (add 8 r 1) 8) 7 8) 1) 0 = initial r := by
  have hb : ∀ n x, Fixed.add n x 1 < 2^(32*n) := fun _ _ ↦ Nat.mod_lt _ (by positivity)
  rw [add_eq 8 _ 1 (by decide), mul_eq 8 piUp _ (by norm_num [piUp]) (hb _ _),
    add_eq 14 _ 1 (by decide), sub_eq 14 0 _ (by decide) (hb _ _), initial]

/-- Unfold a division step to the high-to-low comparison, word shifts
and unsigned borrow chain used by the CUDA quotient loop. -/
theorem divide_step (b i n a : ℕ) (hb : b < 2^384) :
    divide b (i+1) n a =
      if ge 12 (shl 12 n 0) b then divide b i (sub 12 (shl 12 n 0) b 0) (a ||| 2^i)
      else divide b i (shl 12 n 0) a := by
  have hs : Fixed.shl 12 n < 2^(32*12) := Nat.mod_lt _ (by positivity)
  have hg : ge 12 (Fixed.shl 12 n) b = true ↔ b ≤ Fixed.shl 12 n := by
    rw [ge_iff, Nat.mod_eq_of_lt hs, Nat.mod_eq_of_lt (show b < 2^(32*12) from hb)]
  simp only [divide, shl_eq, hg, sub_eq _ _ _ hs hb]

/-- All successive products in the exponentiation, with a carry at each
multiply-accumulate and truncation only after the last row. -/
theorem squares_eq (k x : ℕ) (h : x < 2^448) :
    (fun a ↦ slice (product 14 a a 14) 14 14)^[k] x = square^[k] x := by
  induction k with
  | zero => simp only [Function.iterate_zero]
  | succ k ih =>
    simp only [Function.iterate_succ_apply', ih, square_eq _ (square_iterate k h).2]

end SigabaNeo.Lattices.GPU.Trapdoor.Fixed.Wide
