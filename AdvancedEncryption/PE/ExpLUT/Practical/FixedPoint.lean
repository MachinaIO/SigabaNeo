module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Size
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
Signed fixed point with truncation toward zero. A raw signed integer `z`
denotes `z / 2^f`. The limb operations keep the final carry or borrow
explicit. Their identities hold before narrowing to a bounded destination.
-/

@[expose] public section

namespace AdvancedEncryption.ExpLUT.Practical.FixedPoint

namespace Limbs

abbrev radix : ℕ := 2 ^ 64
abbrev Word := Fin radix

/-- Low limb followed by high limb. -/
structure Pair where
  lo : Word
  hi : Word

def Pair.val (x : Pair) := x.lo.val + radix * x.hi.val

def signed (neg : Bool) (x : Pair) : ℤ :=
  if neg then -(x.val : ℤ) else x.val

def addWord (a b : Word) : Word × ℕ :=
  let lo := a + b
  (lo, if lo.val < a.val then 1 else 0)

def subWord (a b : Word) : Word × ℕ :=
  (a - b, if a.val < b.val then 1 else 0)

theorem addWord_spec (a b : Word) :
    (addWord a b).1.val + radix * (addWord a b).2 = a.val + b.val := by
  simp only [addWord, Fin.val_add]
  have := a.isLt
  have := b.isLt
  unfold radix at *
  split <;> omega

theorem subWord_spec (a b : Word) :
    (subWord a b).1.val + b.val = a.val + radix * (subWord a b).2 := by
  simp only [subWord, Fin.val_sub]
  have := a.isLt
  have := b.isLt
  unfold radix at *
  split <;> omega

/-- Two 64-bit additions on the high word allow the incoming carry
to be handled without a hardware carry register. -/
def add (a b : Pair) : Pair × ℕ :=
  let l := addWord a.lo b.lo
  let h := addWord a.hi b.hi
  let s := addWord h.1 (if l.2 = 0 then 0 else 1)
  (⟨l.1, s.1⟩, h.2 + s.2)

def sub (a b : Pair) : Pair × ℕ :=
  let l := subWord a.lo b.lo
  let h := subWord a.hi b.hi
  let s := subWord h.1 (if l.2 = 0 then 0 else 1)
  (⟨l.1, s.1⟩, h.2 + s.2)

private theorem addBit (a b : Word) :
    ((if (addWord a b).2 = 0 then 0 else 1 : Word)).val = (addWord a b).2 := by
  unfold addWord
  dsimp only
  split <;> simp

private theorem subBit (a b : Word) :
    ((if (subWord a b).2 = 0 then 0 else 1 : Word)).val = (subWord a b).2 := by
  unfold subWord
  dsimp only
  split <;> simp

theorem add_spec (a b : Pair) :
    (add a b).1.val + radix ^ 2 * (add a b).2 = a.val + b.val := by
  have lo := addWord_spec a.lo b.lo
  have hi := addWord_spec a.hi b.hi
  have c := addWord_spec (addWord a.hi b.hi).1 (if (addWord a.lo b.lo).2 = 0 then 0 else 1)
  rw [addBit] at c
  simp only [add, Pair.val]
  unfold radix at *
  omega

theorem sub_spec (a b : Pair) :
    (sub a b).1.val + b.val = a.val + radix ^ 2 * (sub a b).2 := by
  have lo := subWord_spec a.lo b.lo
  have hi := subWord_spec a.hi b.hi
  have c := subWord_spec (subWord a.hi b.hi).1 (if (subWord a.lo b.lo).2 = 0 then 0 else 1)
  rw [subBit] at c
  simp only [sub, Pair.val]
  unfold radix at *
  omega

/-- Semantics of unsigned low/high multiplication. -/
def wide (a b : Word) : Pair :=
  ⟨a * b, ⟨a.val * b.val / radix, by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
    exact Nat.mul_lt_mul_of_lt_of_lt a.isLt b.isLt⟩⟩

theorem wide_spec (a b : Word) : (wide a b).val = a.val * b.val := by
  exact Nat.mod_add_div (a.val * b.val) radix

/-- The full product as a weighted sum of four wide partial products. -/
def product (a b : Pair) : ℕ :=
  (wide a.lo b.lo).val + radix * ((wide a.hi b.lo).val +
    (wide a.lo b.hi).val + radix * (wide a.hi b.hi).val)

theorem product_spec (a b : Pair) : product a b = a.val * b.val := by
  simp only [product, wide_spec]
  unfold Pair.val
  ring

end Limbs

/-- Greedily set the `bits` low bits, most significant first. -/
def search (n : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k+1, r =>
      let s := r + 2^k
      search n k (if s^2 ≤ n then s else r)

theorem search_spec (n bits r : ℕ) (lo : r^2 ≤ n) (hi : n < (r + 2^bits)^2) :
    (search n bits r)^2 ≤ n ∧ n < (search n bits r + 1)^2 := by
  induction bits generalizing r with
  | zero => simpa [search] using And.intro lo hi
  | succ k ih =>
    rw [search]
    split
    · rename_i h
      apply ih _ h
      rwa [show r + 2^k + 2^k = r + 2^(k+1) by ring]
    · rename_i h
      exact ih r lo (lt_of_not_ge h)

def isqrt (n : ℕ) := search n n.size 0

theorem isqrt_spec (n : ℕ) : (isqrt n)^2 ≤ n ∧ n < (isqrt n + 1)^2 := by
  apply search_spec
  · simp
  · rw [zero_add]
    exact (Nat.lt_size_self n).trans_le (Nat.le_self_pow (by decide) _)

theorem isqrt_eq (n : ℕ) : isqrt n = Nat.sqrt n := Nat.eq_sqrt'.mpr (isqrt_spec n)

/-- Integer operations on raw signed numerators. -/
def mul (f : ℕ) (a b : ℤ) : ℤ := (a * b).tdiv (2 ^ f)
def div (f : ℕ) (a b : ℤ) : ℤ := (a * 2 ^ f).tdiv b
def sqrtRaw (f : ℕ) (a : ℕ) := isqrt (a * 2 ^ f)

namespace Limbs

theorem Pair.bound (a : Pair) : a.val < radix ^ 2 := by
  have := a.lo.isLt
  have := a.hi.isLt
  unfold Pair.val
  unfold radix at *
  omega

/-- Narrowing is total exactly on magnitudes below the storage bound. -/
def pack (n : ℕ) : Option Pair :=
  if h : n < radix ^ 2 then
    some ⟨⟨n % radix, Nat.mod_lt _ (by decide)⟩,
      ⟨n / radix, (Nat.div_lt_iff_lt_mul (by decide : 0 < radix)).mpr
        (by simpa [pow_two] using h)⟩⟩
  else none

theorem pack_spec (n : ℕ) :
    (pack n).map Pair.val = if n < radix ^ 2 then some n else none := by
  unfold pack
  split
  · exact congrArg some (Nat.mod_add_div n radix)
  · rfl

def sumMag (a b : Pair) := (add a b).1.val + radix^2 * (add a b).2

def diffMag (a b : Pair) := (sub a b).1.val

theorem diffMag_spec (a b : Pair) (h : b.val ≤ a.val) :
    (diffMag a b : ℤ) = (a.val : ℤ) - b.val := by
  have hs := sub_spec a b
  have ha := a.bound
  have hd := (sub a b).1.bound
  unfold diffMag
  unfold radix at *
  omega

def withSign (s : Bool) (n : ℕ) : ℤ := if s then -(n : ℤ) else n

/-- For equal signs retain the extra bit. For different signs subtract
the smaller magnitude from the larger to avoid unsigned underflow. -/
def signedAdd (s t : Bool) (a b : Pair) : ℤ :=
  if s = t then withSign s (sumMag a b)
  else if b.val ≤ a.val then withSign s (diffMag a b)
  else withSign t (diffMag b a)

theorem signedAdd_spec (s t : Bool) (a b : Pair) :
    signedAdd s t a b = signed s a + signed t b := by
  by_cases h : b.val ≤ a.val
  · cases s <;> cases t <;>
      simp [signedAdd, withSign, signed, h, sumMag, add_spec, diffMag_spec _ _ h] <;> omega
  · cases s <;> cases t <;>
      simp [signedAdd, withSign, signed, h, sumMag, add_spec, diffMag_spec _ _ (le_of_not_ge h)] <;>
      omega

theorem signedSub_spec (s t : Bool) (a b : Pair) :
    signedAdd s (!t) a b = signed s a - signed t b := by
  rw [signedAdd_spec]
  cases t <;> simp [signed, sub_eq_add_neg]

def signedMul (f : ℕ) (s t : Bool) (a b : Pair) : ℤ :=
  withSign (s != t) (product a b / 2^f)

theorem signedMul_spec (f : ℕ) (s t : Bool) (a b : Pair) :
    signedMul f s t a b = mul f (signed s a) (signed t b) := by
  cases s <;> cases t <;>
    simp [signedMul, product_spec, withSign, mul, signed] <;>
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]

/-- Lexicographic comparison of the two unsigned limbs. -/
def less (a b : Pair) : Prop :=
  a.hi.val < b.hi.val ∨ (a.hi = b.hi ∧ a.lo.val < b.lo.val)

theorem less_iff (a b : Pair) : less a b ↔ a.val < b.val := by
  have := a.lo.isLt
  have := b.lo.isLt
  simp only [less, Fin.ext_iff, Pair.val]
  unfold radix at *
  omega

theorem add_overflow (a b : Pair) :
    less (add a b).1 a ↔ radix^2 ≤ a.val + b.val := by
  have := add_spec a b
  have := a.bound
  have := b.bound
  have := (add a b).1.bound
  rw [less_iff]
  unfold radix at *
  omega

/-- Bits 64 through 191, accompanied by the overflow condition from
the high partial product and the two unsigned additions. -/
def middle (a b : Pair) : Pair × Prop :=
  let x : Pair := ⟨(wide a.lo b.lo).hi, (wide a.hi b.hi).lo⟩
  let y := (add x (wide a.hi b.lo)).1
  let z := (add y (wide a.lo b.hi)).1
  (z, (wide a.hi b.hi).hi.val ≠ 0 ∨ less y x ∨ less z y)

theorem middle_spec (a b : Pair) :
    ((middle a b).2 ↔ radix^2 ≤ a.val * b.val / radix) ∧
    (middle a b).1.val = a.val * b.val / radix % (radix^2) := by
  let ll := wide a.lo b.lo
  let hh := wide a.hi b.hi
  let x : Pair := ⟨ll.hi, hh.lo⟩
  let u := wide a.hi b.lo
  let v := wide a.lo b.hi
  let y := (add x u).1
  let z := (add y v).1
  have eq : a.val * b.val / radix = x.val + u.val + v.val + radix^2 * hh.hi.val := by
    rw [← product_spec]
    have hl := ll.lo.isLt
    change (ll.val + radix * (u.val + v.val + radix * hh.val)) / radix = _
    have h : x.val = ll.hi.val + radix * hh.lo.val := rfl
    rw [h, show ll.val = ll.lo.val + radix * ll.hi.val by rfl,
      show hh.val = hh.lo.val + radix * hh.hi.val by rfl]
    unfold radix at *
    omega
  have hy : y.val + radix^2 * (add x u).2 = x.val + u.val := add_spec x u
  have hz : z.val + radix^2 * (add y v).2 = y.val + v.val := add_spec y v
  have := x.bound
  have := u.bound
  have := v.bound
  have := y.bound
  have := z.bound
  rw [eq]
  change (hh.hi.val ≠ 0 ∨ less y x ∨ less z y ↔ _) ∧ z.val = _
  rw [less_iff, less_iff]
  unfold radix at *
  omega

theorem middle_signed (s t : Bool) (a b : Pair) (h : ¬ (middle a b).2) :
    signed (s != t) (middle a b).1 = mul 64 (signed s a) (signed t b) := by
  rw [← signedMul_spec, signedMul, product_spec]
  have bound := lt_of_not_ge (mt (middle_spec a b).1.mpr h)
  unfold signed withSign
  rw [(middle_spec a b).2, Nat.mod_eq_of_lt bound]

/-- Exact comparison in the 96-step integer square root. The ignored
low word matters when the middle product equals the input. -/
theorem square_test (t a : Pair) :
    (¬ (middle t t).2 ∧ (less (middle t t).1 a ∨
      (¬ less a (middle t t).1 ∧ (wide t.lo t.lo).lo.val = 0))) ↔
      t.val^2 ≤ a.val * radix := by
  have := a.bound
  have low : (wide t.lo t.lo).lo.val = t.val * t.val % radix := by
    rw [← product_spec]
    unfold product
    have := (wide t.lo t.lo).lo.isLt
    unfold Pair.val
    unfold radix at *
    omega
  rw [low, less_iff, less_iff, (middle_spec t t).1, (middle_spec t t).2, pow_two t.val]
  unfold radix at *
  omega

theorem search_scaled (a : Pair) :
    search (a.val * radix) 96 0 = sqrtRaw 64 a.val := by
  rw [sqrtRaw, isqrt_eq, Nat.eq_sqrt']
  apply search_spec
  · simp
  · have := a.bound
    unfold radix at *
    omega

/-- A restoring division step shifts in one bit and conditionally
subtracts the divisor. The state consists of quotient and remainder. -/
def restore (d bit : ℕ) (qr : ℕ × ℕ) : ℕ × ℕ :=
  let r := 2 * qr.2 + bit
  if d ≤ r then (2 * qr.1 + 1, r - d) else (2 * qr.1, r)

theorem restore_spec (n d bit : ℕ) (qr : ℕ × ℕ)
    (hq : qr.1 * d + qr.2 = n) (hr : qr.2 < d) (hbit : bit < 2) :
    (restore d bit qr).1 * d + (restore d bit qr).2 = 2 * n + bit ∧
    (restore d bit qr).2 < d := by
  unfold restore
  dsimp only
  split
  · simp only [Nat.add_mul, one_mul, mul_assoc]
    omega
  · simp only [mul_assoc]
    omega

/-- The high bit of the shifted remainder is the only extra bit needed.
The wrapped subtraction reconstructs the exact nonnegative difference. -/
theorem restore_sub (d r : Pair) (top : ℕ) (h : r.val + radix^2 * top < 2 * d.val) :
    (top ≠ 0 ∨ ¬ less r d ↔ d.val ≤ r.val + radix^2 * top) ∧
    (d.val ≤ r.val + radix^2 * top →
      (sub r d).1.val = r.val + radix^2 * top - d.val) := by
  rw [less_iff]
  have := sub_spec r d
  have := d.bound
  have := (sub r d).1.bound
  unfold radix at *
  omega

/-- The high bit shifted out of the quotient is the overflow bit,
with a sticky flag for previously discarded high bits. -/
theorem restore_overflow (q bit : ℕ) (hb : bit < 2) :
    ((2 * (q % radix^2) + bit) % radix^2 = (2*q + bit) % radix^2) ∧
    (radix^2 ≤ q ∨ 2^127 ≤ q % radix^2 ↔ radix^2 ≤ 2*q + bit) := by
  constructor
  · rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
  · unfold radix
    omega

def quotient (d : ℕ) : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (0, 0)
  | k+1, n => restore d (n % 2) (quotient d k (n / 2))

theorem quotient_spec (n d bits : ℕ) (hd : 0 < d) (hn : n < 2^bits) :
    (quotient d bits n).1 * d + (quotient d bits n).2 = n ∧ (quotient d bits n).2 < d := by
  induction bits generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [quotient, show n = 0 by omega, hd]
  | succ k ih =>
    rw [pow_succ] at hn
    obtain ⟨hq, hr⟩ := ih (n / 2) ((Nat.div_lt_iff_lt_mul (by decide)).mpr hn)
    have hs := restore_spec _ _ _ _ hq hr (Nat.mod_lt n (by decide : 0 < 2))
    rw [Nat.div_add_mod] at hs
    exact hs

theorem quotient_eq (n d bits : ℕ) (hd : 0 < d) (hn : n < 2^bits) :
    (quotient d bits n).1 = n / d := by
  obtain ⟨hq, hr⟩ := quotient_spec n d bits hd hn
  symm
  apply Nat.div_eq_of_lt_le
  · omega
  · rw [Nat.add_mul, one_mul]
    omega

def signedDiv (f : ℕ) (s t : Bool) (a b : Pair) : ℤ :=
  withSign (s != t) (quotient b.val (128 + f) (a.val * 2^f)).1

theorem signedDiv_spec (f : ℕ) (s t : Bool) (a b : Pair) (hb : 0 < b.val) :
    signedDiv f s t a b = div f (signed s a) (signed t b) := by
  have hn : a.val * 2^f < 2^(128 + f) := by
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right a.bound (by positivity)
  unfold signedDiv
  rw [quotient_eq _ _ _ hb hn]
  cases s <;> cases t <;>
    simp [withSign, div, signed] <;>
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]

end Limbs

noncomputable section

def decode (f : ℕ) (z : ℤ) : ℝ := (z : ℝ) / 2 ^ f

def trunc (x : ℝ) := if 0 ≤ x then ⌊x⌋ else -⌊-x⌋

def quantize (f : ℕ) (x : ℝ) := decode f (trunc (x * 2 ^ f))

theorem quantize_error (f : ℕ) (x : ℝ) : |quantize f x - x| ≤ (2:ℝ)⁻¹ ^ f := by
  have e (y : ℝ) : |(trunc y : ℝ) - y| ≤ 1 := by
    rw [abs_le]
    unfold trunc
    split
    · constructor <;> linarith [Int.floor_le y, Int.lt_floor_add_one y]
    · rw [Int.cast_neg]
      constructor <;> linarith [Int.floor_le (-y), Int.lt_floor_add_one (-y)]
  unfold quantize decode
  rw [inv_pow, ← one_div, div_sub' (by positivity), mul_comm (2^f : ℝ) x,
    abs_div, abs_of_pos (by positivity : (0:ℝ) < 2^f)]
  exact div_le_div_of_nonneg_right (e _) (by positivity)

theorem add_exact (f : ℕ) (a b : ℤ) :
    decode f (a + b) = decode f a + decode f b := by
  simp [decode, add_div]

theorem sub_exact (f : ℕ) (a b : ℤ) :
    decode f (a - b) = decode f a - decode f b := by
  simp [decode, sub_div]

private theorem trunc_neg (x : ℝ) : trunc (-x) = -trunc x := by
  rcases lt_trichotomy x 0 with h | h | h
  · simp [trunc, h.le, h.not_ge]
  · simp [h, trunc]
  · simp [trunc, h.le, h.not_ge]

private theorem trunc_div_pos (a b : ℤ) (hb : 0 < b) :
    trunc ((a : ℝ) / b) = a.tdiv b := by
  have hn (z : ℤ) (hz : 0 ≤ z) : trunc ((z : ℝ) / b) = z.tdiv b := by
    rw [trunc, ite_eq_left (by positivity), Int.floor_div_cast_of_nonneg hb.le,
      Int.floor_intCast, Int.tdiv_eq_ediv_of_nonneg hz]
  rcases le_total 0 a with ha | ha
  · exact hn _ ha
  · have := hn (-a) (neg_nonneg.mpr ha)
    rwa [Int.cast_neg, neg_div, trunc_neg, Int.neg_tdiv, neg_inj] at this

theorem trunc_div (a b : ℤ) (hb : b ≠ 0) :
    trunc ((a : ℝ) / b) = a.tdiv b := by
  rcases hb.lt_or_gt with h | h
  · have := trunc_div_pos a (-b) (neg_pos.mpr h)
    rwa [Int.cast_neg, div_neg, trunc_neg, Int.tdiv_neg, neg_inj] at this
  · exact trunc_div_pos _ _ h

theorem mul_eq (f : ℕ) (a b : ℤ) :
    decode f (mul f a b) = quantize f (decode f a * decode f b) := by
  unfold mul quantize
  rw [← trunc_div (a*b) (2^f) (by positivity)]
  congr 2
  unfold decode
  push_cast
  field_simp

theorem div_eq (f : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    decode f (div f a b) = quantize f (decode f a / decode f b) := by
  unfold div quantize
  rw [← trunc_div (a * 2^f) b hb]
  congr 2
  unfold decode
  push_cast
  field_simp

theorem mul_error (f : ℕ) (a b : ℤ) :
    |decode f (mul f a b) - decode f a * decode f b| ≤ (2:ℝ)⁻¹ ^ f := by
  rw [mul_eq]
  exact quantize_error _ _

theorem div_error (f : ℕ) (a b : ℤ) (hb : b ≠ 0) :
    |decode f (div f a b) - decode f a / decode f b| ≤ (2:ℝ)⁻¹ ^ f := by
  rw [div_eq _ _ _ hb]
  exact quantize_error _ _

/-- Scale by the square of the denominator before integer square root.
On a fixed-point input this is exactly one left shift by `f` bits. -/
def root (f : ℕ) (x : ℝ) : ℝ :=
  (isqrt ⌊x * (2 ^ f)^2⌋₊ : ℝ) / 2 ^ f

theorem root_decode (f : ℕ) (a : ℕ) :
    root f (decode f a) = decode f (sqrtRaw f a) := by
  unfold root decode sqrtRaw
  rw [show ((a : ℤ) : ℝ) / 2^f * (2^f)^2 = ((a * 2^f : ℕ) : ℝ) by
    push_cast
    field_simp, Nat.floor_natCast, Int.cast_natCast]

theorem root_nonneg (f : ℕ) (x : ℝ) : 0 ≤ root f x := by
  unfold root
  positivity

theorem root_eq (f : ℕ) {x : ℝ} (hx : 0 ≤ x) : root f x = quantize f (Real.sqrt x) := by
  let y := Real.sqrt x * 2^f
  have hy : 0 ≤ y := by unfold y; positivity
  have sq : y^2 = x * (2^f)^2 := by unfold y; rw [mul_pow, Real.sq_sqrt hx]
  have eq : isqrt ⌊y^2⌋₊ = ⌊y⌋₊ := by
    rw [isqrt_eq, eq_comm, Nat.eq_sqrt']
    constructor
    · apply Nat.le_floor
      rw [Nat.cast_pow]
      exact pow_le_pow_left₀ (by positivity) (Nat.floor_le hy) _
    · rw [Nat.floor_lt (by positivity), Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact pow_lt_pow_left₀ (Nat.lt_floor_add_one y) hy (by decide)
  unfold root quantize decode trunc
  rw [← sq, eq, ite_eq_left hy, ← Int.natCast_floor_eq_floor hy, Int.cast_natCast]

theorem root_le (f : ℕ) {x : ℝ} (hx : 0 ≤ x) : root f x ≤ Real.sqrt x := by
  rw [root_eq f hx, quantize, decode, trunc, ite_eq_left (by positivity)]
  exact (div_le_iff₀ (by positivity)).mpr (Int.floor_le _)

theorem root_error (f : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    |root f x - Real.sqrt x| ≤ (2:ℝ)⁻¹ ^ f := by
  rw [root_eq f hx]
  exact quantize_error _ _

end
end AdvancedEncryption.ExpLUT.Practical.FixedPoint
