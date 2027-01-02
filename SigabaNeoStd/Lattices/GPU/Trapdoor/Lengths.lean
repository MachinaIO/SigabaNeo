import SigabaNeoStd.Lattices.GPU.Trapdoor.Bounds

/-! # Width of the positional weights and squared lengths

The power used by the lift is strictly smaller than the public prime.
The sum of the squares must also fit the two unsigned words in the ABI. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Shape

set_option maxRecDepth 32768
set_option maxHeartbeats 5000000

def squaredLength (b : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => squaredLength b i * b * b + 1

variable {b c i j : ℕ}

theorem squaredLength_step (b i : ℕ) :
    squaredLength b (i+1) = squaredLength b i + b^i*b^i := by
  induction i with
  | zero => simp [squaredLength]
  | succ i ih =>
    conv_lhs => rw [squaredLength,ih]
    rw [squaredLength,pow_succ]
    ring

theorem squaredLength_mono (k : ℕ) (le : b ≤ c) :
    squaredLength b k ≤ squaredLength c k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [squaredLength,squaredLength]
    exact Nat.succ_le_succ (Nat.mul_le_mul (Nat.mul_le_mul ih le) le)

theorem squaredLength_pos (b : ℕ) (hi : 0 < i) : 0 < squaredLength b i := by
  cases i
  · omega
  · rw [squaredLength];omega

/-- Each entry is an upper bound for a radix whose positive power
`i+1` fits a word. Both inequalities are kernel-checked below. -/
private def ceiling (i : ℕ) : ℕ :=
  [18446744073709551615,4294967295,2642245,65535,7131,1625,565,255,138,84,56,40,30,23,19,15,
    13,11,10,9,8,7,6,6,5,5,5,4,4,4,4,3,
    3,3,3,3,3,3,3,3,2,2,2,2,2,2,2,2,
    2,2,2,2,2,2,2,2,2,2,2,2,2,2,2][i]?.getD 0

private theorem table :
    (List.range 63).all (fun i => decide (2^64 ≤ (ceiling i+1)^(i+1) ∧
      squaredLength (ceiling i) (i+2) < 2^128)) = true := by decide +kernel

theorem squaredLength_lt (hi : i < 64) (h : b^i < 2^64) :
    squaredLength b (i+1) < 2^128 := by
  cases i with
  | zero => simp [squaredLength]
  | succ i =>
    obtain ⟨a,c⟩ := of_decide_eq_true ((List.all_eq_true.mp table) i (List.mem_range.mpr (by omega)))
    have le : b ≤ ceiling i := by
      by_contra! greater
      exact (Nat.not_lt.mpr (a.trans (Nat.pow_le_pow_left greater _))) h
    exact (squaredLength_mono _ le).trans_lt c

theorem norm_eq (s : Shape) (t : Modulus) : s.norm t = squaredLength s.base (s.length t) := by
  unfold norm
  induction s.length t with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,ih]
    rfl

variable {s : Shape} {t : Modulus}

theorem Valid.tower_range (h : s.Valid) (ht : t ∈ s.basis) :
    0 < s.length t ∧ s.length t ≤ s.digits := by
  obtain ⟨v,d⟩ := h.valid t ht
  exact ⟨Nat.clog_pos h.base.1 (lt_of_lt_of_le (by decide) v.1),d⟩

theorem Valid.weight_lt (h : s.Valid) (ht : t ∈ s.basis) (hi : i < s.length t) :
    s.base^i < 2^64 := (Nat.pow_lt_of_lt_clog hi).trans (h.valid t ht).1.2.1

theorem Valid.power_lt (h : s.Valid) (ht : t ∈ s.basis) :
    s.power t < t.p := Nat.pow_pred_clog_lt_self h.base.1
      (lt_of_lt_of_le (by decide) (h.valid t ht).1.1)

theorem Valid.length_bounded (h : s.Valid) (ht : t ∈ s.basis) (hi : i ≤ s.length t) :
    squaredLength s.base i < 2^128 := by
  cases i with
  | zero => simp [squaredLength]
  | succ i =>
    exact squaredLength_lt (Nat.lt_of_lt_of_le hi ((h.tower_range ht).2.trans h.digits.2))
      (h.weight_lt ht hi)

theorem Valid.norm_lt (h : s.Valid) (ht : t ∈ s.basis) : s.norm t < 2^128 := by
  rw [norm_eq]
  exact h.length_bounded ht le_rfl

theorem Valid.exponent_bound (h : s.Valid) : s.logG ≤ 35 := by
  have le : min s.base s.largest ≤ 2^32 := (min_le_left _ _).trans h.base.2.le
  exact Nat.add_le_add_right (Nat.clog_le_of_le_pow le) 3

theorem Valid.g_bound (h : s.Valid) : s.g ≤ 2^35 :=
  Nat.pow_le_pow_right (by decide) h.exponent_bound

theorem Valid.half_bound (h : s.Valid) (t : Modulus) : s.liftHalf t ≤ 2^35 := by
  simp only [liftHalf]
  split
  · exact h.g_bound
  · exact (Nat.div_le_self _ _).trans h.g_bound

theorem Valid.gadget_words_lt (h : s.Valid) : s.gadgetWords < 2^36 := by
  have a := h.sampling.vals s.sampling.gadgetTrials (by simp [Sampling.fields])
  have b := h.sampling.vals s.sampling.gadgetTies (by simp [Sampling.fields])
  have := h.digits
  unfold gadgetWords stepWords
  split <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Shape
