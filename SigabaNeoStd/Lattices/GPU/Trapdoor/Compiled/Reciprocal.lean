import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ReciprocalRound

/-!
# The approximate reciprocals of the compiled roots and raw matrix kernels

The compiled kernels apply `rcp.approx.f32` to two fixed words: `1072693248` (1.875) in the main
path and `1071120384` (1.6875) in the auxiliary path. PTX admits any word within one step of the
correct rounding (`Lachesis.Float.Holds`). The correct roundings of `8/15` and `16/27` are
`1057523849` and `1058518054`, so each reciprocal has exactly three admitted words. The proofs cover
every pair of rational endpoints that `Lachesis.Float.Rounds` allows.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Reciprocal
open Lachesis Lachesis.Float

set_option maxRecDepth 8192

/-! ## Rounding a rational -/

theorem round_pos {a : ℚ} (ha : 0 < a) :
    f32.round .rn false false (ofRat a) = some
      (if f32.mag .rn false false a.num.natAbs a.den 0 ≤ 2139095039 then
        f32.mag .rn false false a.num.natAbs a.den 0 else 2139095040) := by
  have hn : a.num.natAbs ≠ 0 := Int.natAbs_ne_zero.2 (Rat.num_pos.2 ha).ne'
  simp only [ofRat, Fmt.round, not_lt.2 ha.le, decide_false, hn, ite_false,
    show f32.maxFin = 2139095039 from by decide, show f32.inf false = some 2139095040 from by decide,
    show f32.sign false = 0 from rfl]
  split_ifs <;> simp_all

theorem round_nonpos {a : ℚ} (ha : a ≤ 0) {c : ℕ}
    (h : f32.round .rn false false (ofRat a) = some c) : c = 0 ∨ 2 ^ 31 ≤ c := by
  rcases ha.lt_or_eq with ha | rfl
  · right
    simp only [ofRat, Fmt.round, ha, decide_true,
      show f32.maxFin = 2139095039 from by decide, show f32.inf true = some 4286578688 from by decide,
      show f32.sign true = 2147483648 from by decide] at h
    split_ifs at h <;> simp only [Option.some.injEq] at h <;> omega
  · left
    simp [ofRat, Fmt.round, show f32.sign false = 0 from rfl] at h
    exact h.symm

theorem pos_frac {a : ℚ} (ha : 0 < a) : a = (a.num.natAbs : ℚ) / (a.den : ℚ) := by
  have h : ((a.num.natAbs : ℤ) : ℚ) = (a.num : ℚ) := by
    rw [Int.natAbs_of_nonneg (Rat.num_pos.2 ha).le]
  rw [← Int.cast_natCast, h]
  exact (Rat.num_div_den a).symm

/-- A rational at most `p / q` rounds to a word at most `125 * 2^23 + X` or to a negative word. -/
theorem round_le {a : ℚ} {p q X c : ℕ} (ha : a ≤ (p : ℚ) / q) (hpq : p < q)
    (hX : p * 2 ^ 24 < X * q) (hX1 : 2 ^ 23 ≤ X) (hX2 : X ≤ 2 ^ 24)
    (h : f32.round .rn false false (ofRat a) = some c) : c ≤ 125 * 2 ^ 23 + X ∨ 2 ^ 31 ≤ c := by
  rcases le_or_gt a 0 with h0 | h0
  · rcases round_nonpos h0 h with rfl | h
    · exact .inl (Nat.zero_le _)
    · exact .inr h
  · left
    have hq0 : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
    have hm : f32.mag .rn false false a.num.natAbs a.den 0 ≤ 125 * 2 ^ 23 + X := by
      refine mag_le (Int.natAbs_pos.2 (Rat.num_pos.2 h0).ne') ?_ hpq hX hX1
      rw [pos_frac h0, div_le_div_iff₀ (by exact_mod_cast a.den_pos) hq0] at ha
      have : a.num.natAbs * q ≤ p * a.den := by exact_mod_cast ha
      rwa [mul_comm]
    rw [round_pos h0] at h
    have hc := Option.some.inj h
    split_ifs at hc with hle
    · exact hc ▸ hm
    · norm_num at hX2 hm
      omega

/-- A rational at least `p / q` rounds to a non-negative word at least `125 * 2^23 + Y + 1`. -/
theorem round_ge {b : ℚ} {p q Y c : ℕ} (hb : (p : ℚ) / q ≤ b) (hq0 : 0 < q) (hpq : q ≤ 2 * p)
    (hY : (2 * Y + 1) * q < p * 2 ^ 25) (hY1 : Y + 1 ≤ 2 ^ 24)
    (h : f32.round .rn false false (ofRat b) = some c) :
    125 * 2 ^ 23 + (Y + 1) ≤ c ∧ c < 2 ^ 31 := by
  have hp : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; simp at hY)
  have hq0' : (0 : ℚ) < q := by exact_mod_cast hq0
  have h0 : 0 < b := lt_of_lt_of_le (div_pos (by exact_mod_cast hp) hq0') hb
  have hm : 125 * 2 ^ 23 + (Y + 1) ≤ f32.mag .rn false false b.num.natAbs b.den 0 := by
    refine mag_ge b.den_pos ?_ hpq hY hY1
    rw [pos_frac h0, div_le_div_iff₀ hq0' (by exact_mod_cast b.den_pos)] at hb
    have : p * b.den ≤ b.num.natAbs * q := by exact_mod_cast hb
    rwa [mul_comm q]
  rw [round_pos h0] at h
  have hc := Option.some.inj h
  split_ifs at hc with hle
  · subst hc
    exact ⟨hm, by omega⟩
  · subst hc
    norm_num at hY1 ⊢
    omega

/-- The hypotheses that make `125 * 2^23 + Y + 1` the correct rounding of `p / q` in `[1/2, 1)`. -/
structure Near (p q Y : ℕ) : Prop where
  lt : p < q
  half : q ≤ 2 * p
  above : p * 2 ^ 24 < (Y + 1) * q
  below : (2 * Y + 1) * q < p * 2 ^ 25
  low : 2 ^ 23 ≤ Y + 1
  high : Y + 1 ≤ 2 ^ 24

theorem rounds_eq {p q Y c : ℕ} (hn : Near p q Y) (h : Rounds f32 (((p : ℚ) / q : ℚ) : ℝ) c) :
    c = 125 * 2 ^ 23 + (Y + 1) := by
  obtain ⟨a, b, ha, hb, hra, hrb⟩ := h
  have ha' : a ≤ (p : ℚ) / q := by exact_mod_cast ha
  have hb' : (p : ℚ) / q ≤ b := by exact_mod_cast hb
  have h1 := round_le ha' hn.lt hn.above hn.low hn.high hra
  have h2 := round_ge hb' (by have := hn.lt; omega) hn.half hn.below hn.high hrb
  omega

theorem rounds_self {p q Y : ℕ} (hn : Near p q Y) :
    Rounds f32 (((p : ℚ) / q : ℚ) : ℝ) (125 * 2 ^ 23 + (Y + 1)) := by
  have hq0 : 0 < q := by have := hn.lt; omega
  have hp : 0 < p := by have := hn.half; omega
  have h0 : (0 : ℚ) < (p : ℚ) / q := div_pos (by exact_mod_cast hp) (by exact_mod_cast hq0)
  obtain ⟨c, hr⟩ : ∃ c, f32.round .rn false false (ofRat ((p : ℚ) / q)) = some c :=
    ⟨_, round_pos h0⟩
  have h1 := round_le le_rfl hn.lt hn.above hn.low hn.high hr
  have h2 := round_ge le_rfl hq0 hn.half hn.below hn.high hr
  obtain rfl : c = 125 * 2 ^ 23 + (Y + 1) := by omega
  exact ⟨_, _, le_rfl, le_rfl, hr, hr⟩

/-! ## The admitted words -/

theorem holds_iff {x N r : ℕ} (hx : f32.ex false x = .num false (N + 1) 1 (-23)) :
    Holds .rcp false [x] r ↔ r < 2 ^ 32 ∧ (f32.model r).isNaN = false ∧
      ∃ c, Rounds f32 ((2 : ℝ) ^ 23 * ((N : ℝ) + 1)⁻¹) c ∧ |f32.ord r - f32.ord c| ≤ 1 := by
  simp [Holds, hx, Fn.special, Ex.finNZ, Fn.bound, Fmt.flush, Fn.real, Ex.toRat, Err.Holds,
    sub_eq_zero]

theorem value {N p q : ℕ} (hq : 0 < q) (h : (N + 1) * p = q * 2 ^ 23) :
    (2 : ℝ) ^ 23 * ((N : ℝ) + 1)⁻¹ = (((p : ℚ) / q : ℚ) : ℝ) := by
  have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
  have hN : (N : ℝ) + 1 ≠ 0 := by positivity
  have h' : ((N : ℝ) + 1) * p = q * 2 ^ 23 := by exact_mod_cast h
  push_cast
  field_simp
  linarith

theorem ord_small {r : ℕ} (h : r < 2 ^ 31) : f32.ord r = r := by
  simp only [Fmt.ord, show f32.signMaskNat = 2147483648 from by decide]
  split_ifs <;> omega

theorem ord_nonpos {r : ℕ} (h1 : 2 ^ 31 ≤ r) (h2 : r < 2 ^ 32) : f32.ord r ≤ 0 := by
  simp only [Fmt.ord, show f32.signMaskNat = 2147483648 from by decide]
  split_ifs <;> omega

/-- Every admitted word is within one step of the correct rounding. -/
theorem only {x N p q Y r : ℕ} (hx : f32.ex false x = .num false (N + 1) 1 (-23))
    (hv : (N + 1) * p = q * 2 ^ 23) (hn : Near p q Y) (h : Holds .rcp false [x] r) :
    r = 125 * 2 ^ 23 + Y ∨ r = 125 * 2 ^ 23 + (Y + 1) ∨ r = 125 * 2 ^ 23 + (Y + 2) := by
  obtain ⟨hr, -, c, hc, ho⟩ := (holds_iff hx).1 h
  rw [value (by have := hn.lt; omega) hv] at hc
  have hY := hn.high
  obtain rfl := rounds_eq hn hc
  rw [ord_small (r := 125 * 2 ^ 23 + (Y + 1)) (by norm_num at hY ⊢; omega)] at ho
  rcases lt_or_ge r (2 ^ 31) with hs | hs
  · rw [ord_small hs] at ho
    have := abs_le.1 ho
    omega
  · have := ord_nonpos hs hr
    have := abs_le.1 ho
    omega

/-- The correct rounding is admitted. -/
theorem holds_self {x N p q Y : ℕ} (hx : f32.ex false x = .num false (N + 1) 1 (-23))
    (hv : (N + 1) * p = q * 2 ^ 23) (hn : Near p q Y)
    (hnan : (f32.model (125 * 2 ^ 23 + (Y + 1))).isNaN = false) :
    Holds .rcp false [x] (125 * 2 ^ 23 + (Y + 1)) := by
  have hY := hn.high
  refine (holds_iff hx).2 ⟨by norm_num at hY ⊢; omega, hnan, 125 * 2 ^ 23 + (Y + 1), ?_, ?_⟩
  · rw [value (by have := hn.lt; omega) hv]
    exact rounds_self hn
  · simp

/-! ## The two compiled arguments -/

theorem main_near : Near 8 15 8947848 := by constructor <;> norm_num

theorem aux_near : Near 16 27 9942053 := by constructor <;> norm_num

theorem main_ex : f32.ex false 1072693248 = .num false (15728639 + 1) 1 (-23) := by decide

theorem aux_ex : f32.ex false 1071120384 = .num false (14155775 + 1) 1 (-23) := by decide

/-- The correct rounding of `1 / 1.875` is an admitted reciprocal of the main argument. -/
theorem main_exists : Lachesis.Float.Holds .rcp false [1072693248] 1057523849 :=
  holds_self main_ex (by norm_num) main_near (show (f32.model 1057523849).isNaN = false by decide)

/-- The correct rounding of `1 / 1.6875` is an admitted reciprocal of the auxiliary argument. -/
theorem aux_exists : Lachesis.Float.Holds .rcp false [1071120384] 1058518054 :=
  holds_self aux_ex (by norm_num) aux_near (show (f32.model 1058518054).isNaN = false by decide)

/-- The main reciprocal has exactly three admitted words. -/
theorem main_only {r : ℕ} (h : Lachesis.Float.Holds .rcp false [1072693248] r) :
    r = 1057523848 ∨ r = 1057523849 ∨ r = 1057523850 :=
  by have := only main_ex (by norm_num) main_near h; omega

/-- The auxiliary reciprocal has exactly three admitted words. -/
theorem aux_only {r : ℕ} (h : Lachesis.Float.Holds .rcp false [1071120384] r) :
    r = 1058518053 ∨ r = 1058518054 ∨ r = 1058518055 :=
  by have := only aux_ex (by norm_num) aux_near h; omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Reciprocal
