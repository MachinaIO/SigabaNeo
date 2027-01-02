import SigabaNeoStd.Lattices.GPU.Trapdoor.Source

/-!
# Fixed-width arithmetic of `cuda/fixed.cuh`

A `Wide<L>` value is modelled by the natural number its `L` little-endian 32-bit words
denote. `add`, `sub` and `shl` are the member functions with their truncation to `32 L` bits,
`word` and `slice` read words, and a product of two `Wide<L>` values is the exact product,
which fits `Wide<2 L>`. Comparison is the order on values.

`quotient` and `cutoff` follow the statements of the C++ functions of the same name.
`quotient_eq` and `cutoff_eq` identify them with `Argument.quotient` and `Trapdoor.cutoff`.
`Wide.lean` refines these packed operations to 32-bit carry chains and word products.
The compiler and the generated PTX remain outside this model.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Fixed

set_option exponentiation.threshold 512

/-- `Wide<L>::add`, truncated to `32 L` bits. -/
def add (L x v : ℕ) : ℕ := (x + v) % 2 ^ (32 * L)

/-- `Wide<L>::sub`, wrapping modulo `2^(32 L)`. -/
def sub (L x y : ℕ) : ℕ := (x + 2 ^ (32 * L) - y) % 2 ^ (32 * L)

/-- `Wide<L>::shl`, dropping the top bit. -/
def shl (L x : ℕ) : ℕ := 2 * x % 2 ^ (32 * L)

/-- The word `x[i]`. -/
def word (x i : ℕ) : ℕ := x / 2 ^ (32 * i) % 2 ^ 32

theorem word_lt (x i : ℕ) : word x i < 2^32 := Nat.mod_lt _ (by decide)

/-- The value of the `n` words `x[lo], …, x[lo+n-1]`. -/
def slice (x lo n : ℕ) : ℕ := ∑ i ∈ Finset.range n, 2 ^ (32 * i) * word x (lo + i)

theorem slice_eq (x lo n : ℕ) : slice x lo n = x / 2 ^ (32 * lo) % 2 ^ (32 * n) := by
  induction n with
  | zero => simp [slice, Nat.mod_one]
  | succ n ih =>
    rw [slice] at ih ⊢
    rw [Finset.sum_range_succ, ih, word, Nat.mul_add 32 lo n, pow_add (2 : ℕ) (32 * lo),
      ← Nat.div_div_eq_div_mul, Nat.mul_add 32 n 1, Nat.mul_one, pow_add (2 : ℕ) (32 * n),
      Nat.mod_mul]

/-! ## `quotient` -/

/-- The last `i` iterations of the division loop. The numerator is shifted, compared with
`b`, reduced, and bit `i - 1` of the accumulator is set. -/
def divide (b : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, a => a
  | i + 1, n, a =>
    if b ≤ shl 12 n then divide b i (sub 12 (shl 12 n) b) (a ||| 2 ^ i) else divide b i (shl 12 n) a

/-- `quotient(n, d)`: six shifts of the denominator, the saturating comparison that sets
`a.x[7] = 64`, then 230 loop iterations. -/
def quotient (n d : ℕ) : ℕ :=
  if (shl 12)^[6] d ≤ n then 64 * 2 ^ 224 else divide ((shl 12)^[6] d) 230 n 0

theorem divide_eq {b : ℕ} (hb : b ≤ 2 ^ 383) (k n q : ℕ) (hn : n < b) :
    divide b k n (2 ^ k * q) = 2 ^ k * q + 2 ^ k * n / b := by
  induction k generalizing n q with
  | zero => simp [divide, Nat.div_eq_of_lt hn]
  | succ k ih =>
    have hm : shl 12 n = 2 * n := Nat.mod_eq_of_lt (by norm_num; omega)
    have e : 2 ^ (k + 1) = 2 ^ k * 2 := pow_succ 2 k
    rw [divide, hm]
    split
    next h =>
      have hs : sub 12 (2 * n) b = 2 * n - b := by
        rw [sub, show 2 * n + 2 ^ (32 * 12) - b = 2 * n - b + 2 ^ (32 * 12) by omega,
          Nat.add_mod_right]
        exact Nat.mod_eq_of_lt (by norm_num; omega)
      rw [hs, ← Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by norm_num) k.lt_succ_self) q,
        show 2 ^ (k + 1) * q + 2 ^ k = 2 ^ k * (2 * q + 1) by ring, ih _ _ (by omega),
        show 2 ^ (k + 1) * n = 2 ^ k * (2 * n - b) + 2 ^ k * b by
          rw [← Nat.mul_add, Nat.sub_add_cancel h, e, Nat.mul_assoc],
        Nat.add_mul_div_right _ _ (by omega)]
      ring
    next h =>
      rw [show 2 ^ (k + 1) * q = 2 ^ k * (2 * q) by rw [e, Nat.mul_assoc], ih _ _ (by omega), e,
        Nat.mul_assoc]

/-- The division loop returns the saturated Q32.224 quotient. The bound on `d` keeps every
shift inside 384 bits. -/
theorem quotient_eq {n d : ℕ} (hd : 0 < d) (hd' : d < 2 ^ 377) :
    quotient n d = min (64 * 2 ^ 224) (2 ^ 224 * n / d) := by
  have hb : (shl 12)^[6] d = 64 * d := by
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, shl, id]
    norm_num
    omega
  rw [quotient, hb]
  split
  next h =>
    refine (min_eq_left ((Nat.le_div_iff_mul_le hd).2 ?_)).symm
    calc 64 * 2 ^ 224 * d = 2 ^ 224 * (64 * d) := by ring
      _ ≤ 2 ^ 224 * n := Nat.mul_le_mul_left _ h
  next h =>
    have hl := divide_eq (b := 64 * d) (by omega) 230 n 0 (by omega)
    rw [Nat.mul_zero, Nat.zero_add, show (2 : ℕ) ^ 230 * n = 64 * (2 ^ 224 * n) by ring,
      Nat.mul_div_mul_left _ _ (by norm_num)] at hl
    rw [hl]
    refine (min_eq_right ((Nat.div_lt_iff_lt_mul hd).2 ?_).le).symm
    calc 2 ^ 224 * n < 2 ^ 224 * (64 * d) := Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
      _ = 64 * 2 ^ 224 * d := by ring

/-- The exact tie-break quotient of a sampler argument. -/
theorem quotient_argument (x : Argument) (hd : 0 < x.denominator)
    (hd' : x.denominator < 2 ^ 377) : quotient x.numerator x.denominator = x.quotient :=
  quotient_eq hd hd'

/-! ## `cutoff` -/

/-- The initial term `b = 0 - a` in `Wide<14>`, where `a` is one more than words `7..14` of
`pi_up * (r + 1)`. -/
def initial (r : ℕ) : ℕ := sub 14 0 (add 14 (slice (piUp * add 8 r 1) 7 8) 1)

/-- One squaring: the upper 14 words of the 28-word product. -/
def square (b : ℕ) : ℕ := slice (b * b) 14 14

/-- The six output words: all ones if `b.x[13] << bucket` leaves 32 bits, otherwise a
64-bit window of two adjacent words shifted right by `32 - bucket`. -/
def pack (b bucket : ℕ) : ℕ :=
  if word b 13 * 2 ^ bucket % 2 ^ 64 / 2 ^ 32 ≠ 0 then
    ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * (2 ^ 32 - 1)
  else
    ∑ i ∈ Finset.range 6,
      2 ^ (32 * i) * ((2 ^ 32 * word b (i + 8) ||| word b (i + 7)) / 2 ^ (32 - bucket) % 2 ^ 32)

/-- `cutoff(r, bucket)`. -/
def cutoff (r bucket : ℕ) : ℕ :=
  if 64 ≤ word r 7 then 0 else pack (square^[224] (initial r)) bucket

theorem initial_eq {r : ℕ} (hr : r < 64 * 2 ^ 224) :
    initial r = 2 ^ 448 - (piUp * (r + 1) / 2 ^ 224 + 1) := by
  have hp : piUp * (r + 1) / 2 ^ 224 < 2 ^ 232 := by
    refine (Nat.div_lt_iff_lt_mul (by positivity)).2 ?_
    calc piUp * (r + 1) ≤ piUp * (64 * 2 ^ 224) := Nat.mul_le_mul_left _ hr
      _ < 2 ^ 232 * 2 ^ 224 := by norm_num [piUp]
  have h1 : add 8 r 1 = r + 1 := Nat.mod_eq_of_lt (by norm_num; omega)
  have h2 : slice (piUp * (r + 1)) 7 8 = piUp * (r + 1) / 2 ^ 224 := by
    rw [slice_eq]
    exact Nat.mod_eq_of_lt (by norm_num; omega)
  rw [initial, h1, h2]
  generalize piUp * (r + 1) / 2 ^ 224 = p at hp
  have h3 : add 14 p 1 = p + 1 := Nat.mod_eq_of_lt (by norm_num; omega)
  rw [h3]
  exact Nat.mod_eq_of_lt (by norm_num; omega)

theorem square_iterate (k : ℕ) {b : ℕ} (hb : b < 2 ^ 448) :
    square^[k] b = (squareFloor (2 ^ 448))^[k] b ∧ square^[k] b < 2 ^ 448 := by
  induction k generalizing b with
  | zero => exact ⟨rfl, hb⟩
  | succ k ih =>
    have hs : square b = squareFloor (2 ^ 448) b ∧ square b < 2 ^ 448 := by
      rw [square, slice_eq, squareFloor]
      have hl : b * b / 2 ^ 448 < 2 ^ 448 :=
        (Nat.div_lt_iff_lt_mul (by positivity)).2 (Nat.mul_lt_mul'' hb hb)
      exact ⟨Nat.mod_eq_of_lt hl, Nat.mod_lt _ (by positivity)⟩
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← hs.1]
    exact ih hs.2

theorem pack_eq {b bucket : ℕ} (hb : b < 2 ^ 448) (hk : bucket < 16) :
    pack b bucket = min (2 ^ 192 - 1) (b * 2 ^ bucket / 2 ^ 256) := by
  have hce : 2 ^ bucket * 2 ^ (32 - bucket) = 2 ^ 32 := by
    rw [← pow_add]
    congr 1
    omega
  have hc : 2 ^ bucket < 2 ^ 16 := Nat.pow_lt_pow_right (by norm_num) hk
  have hc0 : 0 < 2 ^ bucket := by positivity
  have ht : b / 2 ^ 416 < 2 ^ 32 := (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
  have hw : word b 13 = b / 2 ^ 416 := Nat.mod_eq_of_lt ht
  have hl : b / 2 ^ 416 * 2 ^ 416 ≤ b := Nat.div_mul_le_self _ _
  have hu : b < (b / 2 ^ 416 + 1) * 2 ^ 416 := by
    rw [Nat.mul_comm]
    exact Nat.lt_mul_div_succ _ (by positivity)
  rw [pack, hw]
  generalize b / 2 ^ 416 = t at ht hl hu
  generalize 2 ^ (32 - bucket) = e at hce
  generalize 2 ^ bucket = c at hce hc hc0
  have hm : t * c % 2 ^ 64 = t * c := Nat.mod_eq_of_lt (by nlinarith)
  rw [hm]
  by_cases hs : 2 ^ 32 ≤ t * c
  · rw [ite_eq_left (by omega)]
    have hv : ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * (2 ^ 32 - 1) = 2 ^ 192 - 1 := by
      norm_num [Finset.sum_range_succ]
    rw [hv]
    refine (min_eq_left ((Nat.le_div_iff_mul_le (by positivity)).2 ?_)).symm
    calc (2 ^ 192 - 1) * 2 ^ 256 ≤ 2 ^ 192 * 2 ^ 256 := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
      _ = 2 ^ 32 * 2 ^ 416 := by rw [← pow_add, ← pow_add]
      _ ≤ t * c * 2 ^ 416 := Nat.mul_le_mul_right _ hs
      _ = t * 2 ^ 416 * c := by ring
      _ ≤ b * c := Nat.mul_le_mul_right _ hl
  · rw [ite_eq_right (by omega)]
    have hte : t + 1 ≤ e := by
      have : t * c < e * c := by rw [Nat.mul_comm e c, hce]; omega
      exact Nat.lt_of_mul_lt_mul_right this
    have hbc : b * c < 2 ^ 448 :=
      calc b * c < (t + 1) * 2 ^ 416 * c := Nat.mul_lt_mul_of_pos_right hu hc0
        _ = (t + 1) * c * 2 ^ 416 := by ring
        _ ≤ e * c * 2 ^ 416 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hte)
        _ = 2 ^ 448 := by rw [Nat.mul_comm e c, hce, ← pow_add]
    have hq : b * c / 2 ^ 256 < 2 ^ 192 :=
      (Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega)
    have hterm : ∀ i,
        (2 ^ 32 * word b (i + 8) ||| word b (i + 7)) / e % 2 ^ 32 =
          word (b * c / 2 ^ 256) (0 + i) := by
      intro i
      have h8 : word b (i + 8) = b / 2 ^ (32 * (i + 7)) / 2 ^ 32 % 2 ^ 32 := by
        rw [word, show 32 * (i + 8) = 32 * (i + 7) + 32 by ring, pow_add,
          ← Nat.div_div_eq_div_mul]
      have h7 : word b (i + 7) = b / 2 ^ (32 * (i + 7)) % 2 ^ 32 := rfl
      have hd : b * c / 2 ^ 256 / 2 ^ (32 * (0 + i)) = b / 2 ^ (32 * (i + 7)) / e := by
        rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul,
          show 2 ^ 256 * 2 ^ (32 * (0 + i)) = 2 ^ (32 * (i + 7)) * e * c by
            rw [Nat.mul_assoc, Nat.mul_comm e c, hce, ← pow_add, ← pow_add]
            congr 1
            ring,
          Nat.mul_div_mul_right _ _ hc0]
      have hx : ∀ x, x % (2 ^ 32 * 2 ^ 32) / e % 2 ^ 32 = x / e % 2 ^ 32 := fun x ↦ by
        rw [← hce, show c * e * (c * e) = e * (c * (c * e)) by ring, Nat.mod_mul_right_div_self,
          Nat.mod_mod_of_dvd _ (Dvd.intro_left c rfl)]
      rw [h8, h7, ← Nat.two_pow_add_eq_or_of_lt (Nat.mod_lt _ (by positivity)),
        show ∀ x, 2 ^ 32 * (x / 2 ^ 32 % 2 ^ 32) + x % 2 ^ 32 = x % (2 ^ 32 * 2 ^ 32) from
          fun x ↦ by rw [Nat.mod_mul, Nat.add_comm],
        hx, word, hd]
    rw [Finset.sum_congr rfl fun i _ ↦ congrArg _ (hterm i)]
    have hsl := slice_eq (b * c / 2 ^ 256) 0 6
    rw [slice, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by norm_num; omega)] at hsl
    rw [hsl]
    exact (min_eq_right (by omega)).symm

/-- The word-level cutoff is the natural-number cutoff with the CUDA constant `pi_up`. -/
theorem cutoff_eq {r bucket : ℕ} (hr : r < 2 ^ 256) (hk : bucket < 16) :
    cutoff r bucket = Trapdoor.cutoff piUp r bucket := by
  have hw : word r 7 = r / 2 ^ 224 :=
    Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by positivity)).2 (by omega))
  rw [cutoff, Trapdoor.cutoff, hw]
  by_cases h : 64 * 2 ^ 224 ≤ r
  · rw [ite_eq_left h, ite_eq_left ((Nat.le_div_iff_mul_le (by positivity)).2 h)]
  · have hi := initial_eq (Nat.lt_of_not_le h)
    obtain ⟨he, hlt⟩ := square_iterate 224 (b := initial r) (by rw [hi]; omega)
    rw [ite_eq_right h, ite_eq_right (fun hc ↦ h ((Nat.le_div_iff_mul_le (by positivity)).1 hc)),
      pack_eq hlt hk, he, hi]

end SigabaNeo.Lattices.GPU.Trapdoor.Fixed
