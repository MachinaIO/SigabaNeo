import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Limbs

/-!
# The seed of the cutoff squaring loop in `Reference/decision_refill.ptx`

Lines 1780 to 1889 of `Reference/decision_refill.ptx` turn words `7..14` of the product
`pi_up * (r + 1)` into the fourteen limbs of `Fixed.initial r`, the value that the squaring
loop at `$L__BB20_17` starts from. The statements are, in order,

* the increment `a = p + 1` of `Wide<14>::add`, compiled to a carry chain over the eight
  product words that leaves through `$L__BB20_16` as soon as a carry is clear and records a
  carry out of the eighth word as `%rd1205 = -1`,
* the negation `b = 0 - a`, compiled to eight 64-bit accumulators `%rd1219, …, %rd1212` whose
  arithmetic shift by 63 is the borrow of the next word,
* the ninth limb `%rd1211 = %rd1205 + borrow` and its sign `%rd1206`, copied to
  `%rd1207, …, %rd1210`.

The input words are `p 0 = %r93` and `p 1, …, p 7 = %r119, …, %r125` as they stand after
line 1780. `sum`, `carry`, `acc`, `top`, `high` and `sign` are the register values of these
statements as natural numbers, and `limb p i` is the 64-bit register that holds limb `i`.
The squaring loop reads the low half of every limb, and `word_eq` identifies that half with
`Fixed.word (Fixed.initial r) i`. No bound on `r` is needed: the chain is exact even when the
eight product words are all ones.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

set_option exponentiation.threshold 512

open Limbs

/-! ## The increment -/

/-- The pair of the incremented word `k` and the carry out of it. Word 0 is `%r38 = %r93 + 1`
with the carry `%p7 = (%r38 == 0)`. Word `k + 1` is `%r39, …, %r45`, the sum of the product
word and the previous carry in 32 bits, with the carry `%p8, …, %p13, %p29`, the unsigned
comparison of the sum with the product word. -/
def inc (p : ℕ → ℕ) : ℕ → ℕ × ℕ
  | 0 => ((p 0 + 1) % 2 ^ 32, if (p 0 + 1) % 2 ^ 32 = 0 then 1 else 0)
  | k + 1 =>
    ((p (k + 1) + (inc p k).2) % 2 ^ 32,
      if (p (k + 1) + (inc p k).2) % 2 ^ 32 < p (k + 1) then 1 else 0)

/-- Word `k` of `a = p + 1` at `$L__BB20_16`: `%r38` for `k = 0` and `%r119, …, %r125` for
`k = 1, …, 7`. -/
def sum (p : ℕ → ℕ) (k : ℕ) : ℕ := (inc p k).1

/-- The carry out of word `k`, as the `selp` operand `0` or `1`. -/
def carry (p : ℕ → ℕ) (k : ℕ) : ℕ := (inc p k).2

theorem sum_zero (p : ℕ → ℕ) : sum p 0 = (p 0 + 1) % 2 ^ 32 := rfl

theorem carry_zero (p : ℕ → ℕ) : carry p 0 = if sum p 0 = 0 then 1 else 0 := rfl

theorem sum_succ (p : ℕ → ℕ) (k : ℕ) : sum p (k + 1) = (p (k + 1) + carry p k) % 2 ^ 32 := rfl

theorem carry_succ (p : ℕ → ℕ) (k : ℕ) :
    carry p (k + 1) = if sum p (k + 1) < p (k + 1) then 1 else 0 := rfl

theorem sum_lt (p : ℕ → ℕ) (k : ℕ) : sum p k < 2 ^ 32 := by
  cases k with
  | zero => exact Nat.mod_lt _ (by positivity)
  | succ k => exact Nat.mod_lt _ (by positivity)

theorem carry_le (p : ℕ → ℕ) (k : ℕ) : carry p k ≤ 1 := by
  cases k with
  | zero => rw [carry_zero]; split <;> omega
  | succ k => rw [carry_succ]; split <;> omega

/-- A clear carry leaves the next word unchanged and keeps the carry clear. This is the
early exit to `$L__BB20_16`: the words that the skipped statements would have written keep
their product values. -/
theorem carry_clear {p : ℕ → ℕ} {k : ℕ} (hp : p (k + 1) < 2 ^ 32) (h : carry p k = 0) :
    sum p (k + 1) = p (k + 1) ∧ carry p (k + 1) = 0 := by
  have hs : sum p (k + 1) = p (k + 1) := by
    rw [sum_succ, h, Nat.add_zero, Nat.mod_eq_of_lt hp]
  exact ⟨hs, by rw [carry_succ, hs, ite_eq_right (lt_irrefl _)]⟩

/-- Once a carry is clear, every later word is its product word and every later carry is
clear. -/
theorem carry_stable {p : ℕ → ℕ} {k : ℕ} (h : carry p k = 0) (d : ℕ)
    (hp : ∀ j, k < j → j ≤ k + d → p j < 2 ^ 32) :
    carry p (k + d) = 0 ∧ ∀ j, k < j → j ≤ k + d → sum p j = p j := by
  induction d with
  | zero => exact ⟨h, fun j h1 h2 ↦ by omega⟩
  | succ d ih =>
    obtain ⟨hc, hw⟩ := ih fun j h1 h2 ↦ hp j h1 (by omega)
    obtain ⟨h1, h2⟩ := carry_clear (hp (k + d + 1) (by omega) (by omega)) hc
    refine ⟨h2, fun j hj hj' ↦ ?_⟩
    rcases Nat.lt_or_ge j (k + d + 1) with hlt | hge
    · exact hw j hj (by omega)
    · rw [show j = k + d + 1 by omega]
      exact h1

/-- The carry chain adds one to the packed product words. -/
theorem inc_pack {p : ℕ → ℕ} (k : ℕ) (hp : ∀ i ≤ k, p i < 2 ^ 32) :
    pack (sum p) (k + 1) + 2 ^ (32 * (k + 1)) * carry p k = pack p (k + 1) + 1 := by
  induction k with
  | zero =>
    have h0 := hp 0 le_rfl
    simp only [pack, Finset.sum_range_one, Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add,
      carry_zero]
    have := sum_zero p
    split <;> omega
  | succ k ih =>
    have hi := ih fun i hi ↦ hp i (by omega)
    have hk := hp (k + 1) le_rfl
    have hc := carry_le p k
    have hl : sum p (k + 1) + 2 ^ 32 * carry p (k + 1) = p (k + 1) + carry p k := by
      rw [carry_succ, sum_succ]
      split <;> omega
    rw [pack_succ, pack_succ p, pow_step (k + 1)]
    generalize 2 ^ (32 * (k + 1)) = P at hi ⊢
    linear_combination hi + P * hl

/-! ## The negation -/

/-- `shr.s64 _, v, 63`: zero, or all ones for a set sign bit. -/
def ext (v : ℕ) : ℕ := if v < 2 ^ 63 then 0 else 2 ^ 64 - 1

/-- The 64-bit accumulator of word `k` of `b = 0 - a`. `acc p 0` is `%rd1219`, the negation
of the zero-extended `%r38`. `acc p (k + 1)` is `%rd1218, …, %rd1212`, the sign of the
previous accumulator minus the zero-extended word `k + 1` of `a`. -/
def acc (p : ℕ → ℕ) : ℕ → ℕ
  | 0 => (2 ^ 64 - sum p 0) % 2 ^ 64
  | k + 1 => (ext (acc p k) + 2 ^ 64 - sum p (k + 1)) % 2 ^ 64

/-- `%rd1205` at `$L__BB20_16`: all ones exactly when the carry left the eighth word. -/
def top (p : ℕ → ℕ) : ℕ := if carry p 7 = 1 then 2 ^ 64 - 1 else 0

/-- `%rd1211`, limb 8: `%rd1205` plus the sign of `%rd1212`. -/
def high (p : ℕ → ℕ) : ℕ := (top p + ext (acc p 7)) % 2 ^ 64

/-- `%rd1206`, copied to `%rd1207, …, %rd1210`: the sign of `%rd1211`. -/
def sign (p : ℕ → ℕ) : ℕ := ext (high p)

/-- The 64-bit register of limb `i` on entry to `$L__BB20_17`: `%rd1219, …, %rd1212` for
`i = 0, …, 7`, `%rd1211` for `i = 8` and `%rd1210, …, %rd1206` for `i = 9, …, 13`. -/
def limb (p : ℕ → ℕ) (i : ℕ) : ℕ := if i < 8 then acc p i else if i = 8 then high p else sign p

theorem acc_zero (p : ℕ → ℕ) : acc p 0 = (2 ^ 64 - sum p 0) % 2 ^ 64 := rfl

theorem acc_succ (p : ℕ → ℕ) (k : ℕ) :
    acc p (k + 1) = (ext (acc p k) + 2 ^ 64 - sum p (k + 1)) % 2 ^ 64 := rfl

theorem limb_low (p : ℕ → ℕ) {i : ℕ} (hi : i < 8) : limb p i = acc p i := ite_eq_left hi

theorem limb_eight (p : ℕ → ℕ) : limb p 8 = high p := by
  rw [limb, ite_eq_right (by decide), ite_eq_left rfl]

theorem limb_high (p : ℕ → ℕ) {i : ℕ} (hi : 8 < i) : limb p i = sign p := by
  rw [limb, ite_eq_right (by omega), ite_eq_right (by omega)]

/-- One when the value is nonzero: the borrow out of a block of words. -/
def nz (x : ℕ) : ℕ := if x = 0 then 0 else 1

private theorem borrow_step (s b : ℕ) (hs : s < 2 ^ 32) (hb : b ≤ 1) :
    ((2 ^ 64 - 1) * b + 2 ^ 64 - s) % 2 ^ 64 % 2 ^ 32 + s + b =
        2 ^ 32 * (if b = 0 ∧ s = 0 then 0 else 1) ∧
      ext (((2 ^ 64 - 1) * b + 2 ^ 64 - s) % 2 ^ 64) =
        (2 ^ 64 - 1) * (if b = 0 ∧ s = 0 then 0 else 1) := by
  unfold ext
  obtain rfl | rfl : b = 0 ∨ b = 1 := by omega
  · by_cases h : s = 0
    · subst h
      norm_num
    · rw [ite_eq_right (by omega)]
      constructor
      · omega
      · rw [ite_eq_right (by omega), Nat.mul_one]
  · rw [ite_eq_right (by omega)]
    constructor
    · omega
    · rw [ite_eq_right (by omega), Nat.mul_one]

/-- The accumulators hold the two's complement of the incremented words, and the sign of the
last one is the borrow out of them. -/
theorem acc_pack (p : ℕ → ℕ) (k : ℕ) :
    pack (fun i ↦ acc p i % 2 ^ 32) (k + 1) + pack (sum p) (k + 1) =
        2 ^ (32 * (k + 1)) * nz (pack (sum p) (k + 1)) ∧
      ext (acc p k) = (2 ^ 64 - 1) * nz (pack (sum p) (k + 1)) := by
  induction k with
  | zero =>
    have hs := sum_lt p 0
    have h := borrow_step (sum p 0) 0 hs (by omega)
    simp only [Nat.mul_zero, Nat.zero_add, true_and] at h
    simp only [pack, Finset.sum_range_one, Nat.mul_zero, pow_zero, Nat.one_mul, Nat.zero_add,
      Nat.mul_one, acc_zero, nz]
    exact h
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    have hs := sum_lt p (k + 1)
    have hb : nz (pack (sum p) (k + 1)) ≤ 1 := by unfold nz; split <;> omega
    have h := borrow_step (sum p (k + 1)) (nz (pack (sum p) (k + 1))) hs hb
    have hn : nz (pack (sum p) (k + 1 + 1)) =
        if nz (pack (sum p) (k + 1)) = 0 ∧ sum p (k + 1) = 0 then 0 else 1 := by
      rw [pack_succ]
      unfold nz
      by_cases ha : pack (sum p) (k + 1) = 0 <;> by_cases hz : sum p (k + 1) = 0 <;>
        simp [ha, hz]
    rw [acc_succ, h2, hn]
    refine ⟨?_, h.2⟩
    rw [pack_succ, pack_succ (sum p), pow_step (k + 1), acc_succ, h2]
    have hl := h.1
    generalize 2 ^ (32 * (k + 1)) = P at h1 ⊢
    linear_combination h1 + P * hl

/-! ## The seed -/

/-- The low half of limb `i`, the word that the squaring loop reads. -/
def out (p : ℕ → ℕ) (i : ℕ) : ℕ := limb p i % 2 ^ 32

theorem out_lt (p : ℕ → ℕ) (i : ℕ) : out p i < 2 ^ 32 := Nat.mod_lt _ (by positivity)

/-- The hypothesis of the register proof: the eight input words are words `7..14` of the
product. -/
def Product (r : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ i < 8, p i = Fixed.word (piUp * Fixed.add 8 r 1) (7 + i)

theorem Product.lt {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) {i : ℕ} (hi : i < 8) :
    p i < 2 ^ 32 := by
  rw [hp i hi]
  exact Nat.mod_lt _ (by positivity)

theorem Product.pack {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) :
    pack p 8 = Fixed.slice (piUp * Fixed.add 8 r 1) 7 8 :=
  pack_congr hp

/-- The value of the incremented words together with the carry out of the eighth one. -/
theorem sum_pack {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) :
    pack (sum p) 8 + 2 ^ 256 * carry p 7 = Fixed.slice (piUp * Fixed.add 8 r 1) 7 8 + 1 := by
  rw [← hp.pack]
  exact inc_pack 7 fun i hi ↦ hp.lt (by omega)

private theorem slice_lt (x : ℕ) : Fixed.slice x 7 8 < 2 ^ 256 := by
  rw [Fixed.slice_eq]
  exact Nat.mod_lt _ (by positivity)

/-- Limb 8 is all ones: either the increment carried out of the eighth word, or the negation
borrowed out of it. -/
theorem high_eq {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) : high p = 2 ^ 64 - 1 := by
  have hs := sum_pack hp
  have hl := slice_lt (piUp * Fixed.add 8 r 1)
  have hc := carry_le p 7
  have he := (acc_pack p 7).2
  rw [high, top, he, nz]
  change ((if carry p 7 = 1 then 2^64-1 else 0) +
    (2^64-1) * (if pack (sum p) 8 = 0 then 0 else 1)) % 2^64 = _
  generalize carry p 7 = c at hc hs ⊢
  generalize pack (sum p) 8 = a at hs ⊢
  split <;> split <;> omega

/-- Limbs 9 to 13 are all ones. -/
theorem sign_eq {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) : sign p = 2 ^ 64 - 1 := by
  rw [sign, high_eq hp]
  rfl

/-- The fourteen output words are the little-endian words of `Fixed.initial r`. -/
theorem initial_eq {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) :
    Fixed.initial r = pack (out p) 14 := by
  have hs := sum_pack hp
  have hl := slice_lt (piUp * Fixed.add 8 r 1)
  have hc := carry_le p 7
  have ha := (acc_pack p 7).1
  have hlow : pack (out p) 8 = pack (fun i ↦ acc p i % 2 ^ 32) 8 :=
    pack_congr fun i hi ↦ by rw [out, limb_low p hi]
  have h8 : out p 8 = 2 ^ 32 - 1 := by rw [out, limb_eight, high_eq hp]; decide
  have hh : ∀ i, 8 < i → out p i = 2 ^ 32 - 1 := fun i hi ↦ by
    rw [out, limb_high p hi, sign_eq hp]; decide
  rw [pack_succ, pack_succ, pack_succ, pack_succ, pack_succ, pack_succ, hlow, h8,
    hh 9 (by omega), hh 10 (by omega), hh 11 (by omega), hh 12 (by omega), hh 13 (by omega),
    Fixed.initial, Fixed.sub, Fixed.add]
  generalize Fixed.slice (piUp * Fixed.add 8 r 1) 7 8 = s at hs hl
  generalize pack (fun i ↦ acc p i % 2 ^ 32) 8 = N at ha
  generalize pack (sum p) 8 = A at hs ha
  unfold nz at ha
  norm_num at ha hs hl ⊢
  split at ha <;> omega

/-- The low half of limb `i` is word `i` of `Fixed.initial r`. -/
theorem word_eq {r : ℕ} {p : ℕ → ℕ} (hp : Product r p) {i : ℕ} (hi : i < 14) :
    limb p i % 2 ^ 32 = Fixed.word (Fixed.initial r) i := by
  rw [initial_eq hp, Limbs.word_pack (fun j _ ↦ out_lt p j) hi]
  rfl

/-- The seed fits the fourteen words that the squaring loop keeps. -/
theorem initial_lt (r : ℕ) : Fixed.initial r < 2 ^ 448 :=
  Nat.mod_lt _ (by positivity)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
