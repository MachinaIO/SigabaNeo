import Model.Syntax
import SigabaNeoStd.Lattices.GPU.Trapdoor.Normal

/-!
# Binary64 rounding in the PTX semantics

For nonnegative exact operands in the range proved in `Normal`, recover
the value of the actual binary64 word returned by Lachesis. This includes
rounding up across a power of two. The kernel uses round-to-nearest for
its separate floor hint and directed rounding for the comparison.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Double
open Lachesis.Float

private def realOf (n d : ℕ) (q : ℤ) : ℝ := (n:ℝ) / d * 2^q

private theorem log_of_range {x : ℝ} {e : ℤ} (h : (2:ℝ)^e ≤ x)
    (h' : x < (2:ℝ)^(e+1)) : Int.log 2 x = e := by
  have hx := (show 0 < (2:ℝ)^e by positivity).trans_le h
  have a : (2:ℝ)^(Int.log 2 x) ≤ x := by
    exact_mod_cast Int.zpow_log_le_self (by decide : 1 < 2) hx
  have b : x < (2:ℝ)^(Int.log 2 x + 1) := by
    exact_mod_cast Int.lt_zpow_succ_log_self (by decide : 1 < 2) x
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (a.trans_lt h')
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (h.trans_lt b)
  omega

private theorem leading {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (q : ℤ) :
    (n.log2:ℤ) - d.log2 - (if n * 2^d.log2 < d * 2^n.log2 then 1 else 0) + q =
      Int.log 2 (realOf n d q) := by
  let y := (n:ℝ) * 2^d.log2 / (d * (2:ℝ)^n.log2)
  let z : ℤ := n.log2 - (d.log2:ℤ) + q
  have he : realOf n d q = y * 2^z := by
    unfold realOf y z
    rw [zpow_add₀ (by norm_num), zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
    field_simp
  have power {x : ℕ} (hx : 0 < x) :
      (2:ℝ)^x.log2 ≤ x ∧ (x:ℝ) < 2^x.log2 * 2 := by
    constructor
    · exact_mod_cast Nat.log2_self_le hx.ne'
    · rw [← pow_succ]; exact_mod_cast Nat.lt_log2_self
  have lo : 1/2 < y := by
    unfold y
    rw [lt_div_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_right (power hd).2 (show (0:ℝ) < 2^n.log2 by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right (power hn).1
      (show (0:ℝ) ≤ 2^d.log2 by positivity)]
  have hi : y < 2 := by
    unfold y
    rw [div_lt_iff₀ (by positivity)]
    have h := mul_lt_mul_of_pos_right (power hn).2 (show (0:ℝ) < 2^d.log2 by positivity)
    linarith only [h, mul_le_mul_of_nonneg_right (power hd).1
      (show (0:ℝ) ≤ 2^n.log2 by positivity)]
  have hl : y < 1 ↔ n * 2^d.log2 < d * 2^n.log2 := by
    unfold y
    rw [div_lt_iff₀ (by positivity), one_mul]
    norm_cast
  rw [he]
  symm
  split_ifs with h
  · rw [show (n.log2:ℤ) - d.log2 - 1 + q = z - 1 by unfold z; omega]
    apply log_of_range
    · rw [zpow_sub₀ (by norm_num), zpow_one]
      linarith only [mul_lt_mul_of_pos_right lo (show (0:ℝ) < 2^z by positivity)]
    · rw [sub_add_cancel]
      simpa only [one_mul] using mul_lt_mul_of_pos_right (hl.mpr h)
        (show (0:ℝ) < 2^z by positivity)
  · rw [sub_zero]
    change Int.log 2 (y * 2^z) = z
    apply log_of_range
    · simpa only [one_mul] using mul_le_mul_of_nonneg_right (le_of_not_gt (mt hl.mp h))
        (show (0:ℝ) ≤ 2^z by positivity)
    · rw [zpow_add₀ (by norm_num) z 1, zpow_one, mul_comm ((2:ℝ)^z)]
      exact mul_lt_mul_of_pos_right hi (by positivity)

private theorem shifted (n d : ℕ) (k : ℤ) :
    realOf n d k = ((n * 2^k.toNat : ℕ) : ℝ) / (d * 2^(-k).toNat : ℕ) := by
  unfold realOf
  have h : (2:ℝ)^k = 2^k.toNat / 2^(-k).toNat := by
    conv => lhs; rw [← Int.toNat_sub_toNat_neg k]
    rw [zpow_sub₀ (by norm_num), zpow_natCast, zpow_natCast]
  rw [h, div_mul_div_comm]
  push_cast
  rfl

private theorem rint_lower (n d : ℕ) (k : ℤ) :
    (Mode.rm.rint false n d k : ℤ) = ⌊realOf n d k⌋ := by
  rw [shifted, ← Int.natCast_floor_eq_floor (by positivity), Nat.floor_div_eq_div]
  simp [Mode.rint]

private theorem ceil_nat (a b : ℕ) (hb : 0 < b) :
    (↑(a/b + (a%b != 0).toNat) : ℤ) = ⌈(a:ℝ)/b⌉ := by
  have b' : (0:ℝ) < b := by exact_mod_cast hb
  have e : (((a/b:ℕ):ℝ) * b + (a%b:ℕ)) = a := by exact_mod_cast Nat.div_add_mod' a b
  have l : ((a%b:ℕ):ℝ) < b := by exact_mod_cast Nat.mod_lt a hb
  symm
  rw [Int.ceil_eq_iff, lt_div_iff₀ b', div_le_iff₀ b', Int.cast_natCast, Nat.cast_add]
  by_cases hz : a%b = 0
  · rw [hz] at e ⊢
    simp at e ⊢
    constructor <;> linarith
  · have t : (0:ℝ) < (a%b:ℕ) := by exact_mod_cast Nat.pos_of_ne_zero hz
    rw [show (a%b != 0) = true from bne_iff_ne.mpr hz]
    simp only [Bool.toNat_true, Nat.cast_one]
    constructor <;> linarith

private theorem rint_upper (n d : ℕ) (hd : 0 < d) (k : ℤ) :
    (Mode.rp.rint false n d k : ℤ) = ⌈realOf n d k⌉ := by
  rw [shifted]
  simpa [Mode.rint] using ceil_nat (n * 2^k.toNat) (d * 2^(-k).toNat) (by positivity)

open FloatLib.Floats.Formats.BinaryInterchange

/-- Exact sign and magnitude after decoding a binary64 register. -/
def Represents (neg : Bool) (w : ℕ) (x : ℝ) : Prop :=
  ∃ (s : ℕ) (e : ℤ), f64.ex false w = .num neg s 1 e ∧ x = (s:ℝ) * 2^e

/-- The clamping in `cvt.rmi.s64.f64` is inactive on a representable
integer result, including when a negative input is not integral. -/
theorem Represents.signed_floor {neg : Bool} {w : ℕ} {x : ℝ}
    (h : Represents neg w x)
    (hr : let z := ⌊if neg then -x else x⌋; -(2:ℤ)^63 ≤ z ∧ z < 2^63) :
    (f64.ex false w).signed64 .rm =
      Lachesis.ofInt 64 ⌊if neg then -x else x⌋ := by
  obtain ⟨n,q,e,rfl⟩ := h
  rw [e]
  dsimp only at hr
  cases neg
  · have t : (Mode.rm.rint false n 1 q : ℤ) = ⌊(n:ℝ) * 2^q⌋ := by
      simpa [realOf] using rint_lower n 1 q
    simp only [Bool.false_eq_true,ite_false] at hr ⊢
    rw [← t] at hr ⊢
    simp only [Ex.signed64,Bool.false_eq_true,ite_false,Lachesis.ofInt]
    omega
  · have t : (Mode.rm.rint true n 1 q : ℤ) = ⌈(n:ℝ) * 2^q⌉ := by
      simpa [realOf,Mode.rint] using rint_upper n 1 (by decide) q
    simp only [ite_true,Int.floor_neg] at hr ⊢
    rw [← t] at hr ⊢
    simp only [Ex.signed64,ite_true]
    rw [min_eq_left (by omega)]

/-- Exact word of the compiled gadget sampler's signed integer hint.
The correction in `Center` can therefore use this integer directly. -/
theorem Represents.hint_word {neg : Bool} {w D : ℕ} {x : ℝ} {c : ℤ}
    (h : Represents neg w x) (hd : 0 < D) (hq : Geometric.Hint c D (if neg then -x else x))
    (hr : |(c:ℝ) / D| ≤ 2^39) :
    (f64.ex false w).signed64 .rm = Lachesis.ofInt 64 ⌊if neg then -x else x⌋ := by
  have hx := abs_le.mp (Geometric.sample_floor hd hq hr).2.1
  exact h.signed_floor (by dsimp only;omega)

private theorem fields (neg : Bool) {w : ℕ} (h : w < 2^63) :
    let v := f64.model (f64.sign neg + w)
    v.signBit = neg ∧ v.expField = w / 2^52 ∧ v.fracField = w % 2^52 := by
  have w64 : (f64.model (f64.sign neg + w)).bits.toNat = f64.sign neg + w := by
    change (BitVec.ofNat 64 ((f64.sign neg + w) / 2^0)).toNat = f64.sign neg + w
    have h' : f64.sign neg ≤ 2^63 := by cases neg <;> decide
    rw [BitVec.toNat_ofNat, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega)]
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · rw [Model.signBit_eq_msb, BitVec.msb_eq_decide, w64]
    cases neg
    · exact decide_eq_false (by change ¬2^63 ≤ 0 + w; omega)
    · exact decide_eq_true (by change 2^63 ≤ 2^63 + w; omega)
  · rw [Model.expField, BitVec.toNat_and, BitVec.toNat_ushiftRight, w64,
      Nat.shiftRight_eq_div_pow]
    change (f64.sign neg + w) / 2^52 &&& (2^11-1) = w / 2^52
    rw [Nat.and_two_pow_sub_one_eq_mod]
    cases neg <;> simp only [show f64.sign true = 2^63 by decide,
      show f64.sign false = 0 by rfl] <;> omega
  · rw [Model.fracField, BitVec.toNat_and, w64]
    change (f64.sign neg + w) &&& (2^52-1) = w % 2^52
    rw [Nat.and_two_pow_sub_one_eq_mod]
    cases neg <;> simp only [show f64.sign true = 2^63 by decide,
      show f64.sign false = 0 by rfl] <;> omega

private theorem signed_word (neg : Bool) {w : ℕ} (h : 2^52 ≤ w) (u : w < 2047 * 2^52) :
    f64.ex false (f64.sign neg + w) = .num neg (2^52 + w%2^52) 1
      ((↑(w / 2^52 : ℕ) : ℤ) - 1023 - 52) := by
  obtain ⟨sign, expo, frac⟩ := fields neg (w := w) (by omega)
  have ht : (f64.model (f64.sign neg + w)).expField ≠ 2047 := by omega
  have nan : (f64.model (f64.sign neg + w)).isNaN = false := by
    change ((f64.model (f64.sign neg + w)).expField == 2047 && (f64.model (f64.sign neg + w)).fracField != 0) = false
    simp [ht]
  have inf : (f64.model (f64.sign neg + w)).isInf = false := by
    change ((f64.model (f64.sign neg + w)).expField == 2047 && (f64.model (f64.sign neg + w)).fracField == 0) = false
    simp [ht]
  have mp : 1 ≤ w/2^52 := by omega
  have ne : w/2^52 ≠ 0 := by omega
  simp only [Fmt.ex, Fmt.decode, nan, inf, sign, expo, frac, max_eq_left mp,
    beq_eq_false_iff_ne.mpr ne, Bool.false_or, Bool.false_and, Bool.false_eq_true,
    ↓reduceIte]
  have mag (x : ℤ) : (if neg then -x else x).natAbs = x.natAbs := by cases neg <;> simp
  rw [mag]
  change Ex.num neg (Int.natAbs ((2:ℤ)^52 + (w%2^52:ℕ))) 1 _ = _
  rw [show (2:ℤ)^52 + (w%2^52:ℕ) = ↑(2^52 + w%2^52 : ℕ) by push_cast; rfl,
    Int.natAbs_natCast]
  rfl

private def packed (e : ℤ) (s : ℕ) := ((e + 1023 - 1) * (2:ℤ)^52 + s).toNat

private theorem unpack (neg : Bool) {e : ℤ} {s : ℕ} (hl : -1022 < e) (hu : e < 1023)
    (hs : 2^52 ≤ s) (ht : s ≤ 2^53) :
    packed e s ≤ f64.maxFin ∧
    Represents neg (f64.sign neg + packed e s) (s * (2:ℝ)^(e - 52)) := by
  have hm : f64.maxFin = 2047 * 2^52 - 1 := by decide +kernel
  have a : 2^52 ≤ packed e s := by unfold packed; omega
  have b : packed e s < 2047 * 2^52 := by unfold packed; omega
  refine ⟨by omega, _, _, signed_word neg a b, ?_⟩
  by_cases h : s = 2^53
  · have u : 2^52 + packed e s % 2^52 = 2^52 := by unfold packed; omega
    have v : (↑(packed e s / 2^52 : ℕ) : ℤ) - 1023 - 52 = e - 52 + 1 := by unfold packed; omega
    rw [u, v, h, zpow_add₀ (by norm_num) (e-52) 1, zpow_one]
    push_cast
    ring
  · have u : 2^52 + packed e s % 2^52 = s := by unfold packed; omega
    have v : (↑(packed e s / 2^52 : ℕ) : ℤ) - 1023 - 52 = e - 52 := by unfold packed; omega
    rw [u, v]

private theorem significands {x : ℝ} (hx : 0 < x) :
    (2:ℤ)^52 ≤ ⌊x / ulp x⌋ ∧ ⌈x / ulp x⌉ ≤ (2:ℤ)^53 := by
  constructor
  · rw [Int.le_floor, le_div_iff₀ (ulp_pos _), mul_comm]
    simpa only [Int.cast_pow, Int.cast_ofNat] using ulp_le hx
  · rw [Int.ceil_le, div_le_iff₀ (ulp_pos _), mul_comm]
    simpa only [Int.cast_pow, Int.cast_ofNat] using (lt_ulp x).le

private theorem word {n d : ℕ} (hn : 0 < n) (hd : 0 < d) (q : ℤ) (m : Mode) (neg : Bool)
    (h : InRange (realOf n d q)) (s : ℕ) (h1 : 2^52 ≤ s) (h2 : s ≤ 2^53)
    (hs : m.rint neg n d (q - Int.log 2 (realOf n d q) + 52) = s) :
    ∃ w, f64.round m false false (.num neg n d q) = some w ∧
      Represents neg w (s * ulp (realOf n d q)) := by
  have hx : 0 < realOf n d q := by unfold realOf; positivity
  have l := h.exponent hx.ne'
  obtain ⟨bound, r⟩ := unpack neg l.1 l.2 h1 h2
  have mag : f64.mag m neg false n d q = packed (Int.log 2 (realOf n d q)) s := by
    simp only [Fmt.mag, Bool.false_eq_true, ↓reduceIte, leading hn hd,
      show f64.exponentBias = 1023 by decide, show f64.fracWidth = 52 by decide,
      Bool.false_and, Nat.cast_ofNat]
    rw [max_eq_left (by omega), hs]
    rfl
  refine ⟨_, ?_, r⟩
  rw [Fmt.round, ite_eq_right hn.ne', mag, ite_eq_left bound]

private theorem normalized (n d : ℕ) (q : ℤ) :
    realOf n d (q - Int.log 2 (realOf n d q) + 52) =
      realOf n d q / ulp (realOf n d q) := by
  let e := Int.log 2 (realOf n d q)
  rw [show q - Int.log 2 (realOf n d q) + 52 = q - (e - 52) by unfold e; omega]
  change (n:ℝ) / d * 2^(q - (e - 52)) = ((n:ℝ) / d * 2^q) / 2^(e-52)
  rw [zpow_sub₀ (by norm_num) q (e-52), mul_div_assoc]

private theorem round_zero (m : Mode) (d : ℕ) (q : ℤ) :
    f64.round m false false (.num false 0 d q) = some 0 ∧ Represents false 0 0 := by
  constructor
  · rw [Fmt.round, ite_eq_left rfl, ite_eq_left (Nat.zero_le _)]
    rfl
  · exact ⟨0, -1074, by decide +kernel, by simp⟩

/-- Directed rounding of a nonnegative exact intermediate, followed by
a binary64 register read. The result includes the zero case. -/
theorem directed_round (n d : ℕ) (q : ℤ) (hd : 0 < d)
    (h : InRange ((n:ℝ) / d * 2^q)) :
    (∃ w, f64.round .rm false false (.num false n d q) = some w ∧
      Represents false w (down ((n:ℝ) / d * 2^q))) ∧
    (∃ w, f64.round .rp false false (.num false n d q) = some w ∧
      Represents false w (up ((n:ℝ) / d * 2^q))) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_div, zero_mul, down_zero, up_zero]
    exact ⟨⟨0, round_zero _ _ _⟩, ⟨0, round_zero _ _ _⟩⟩
  let x := realOf n d q
  let k := q - Int.log 2 x + 52
  have t := significands (x := x) (by unfold x realOf; positivity)
  have b := Int.floor_le_ceil (x / ulp x)
  have l : (Mode.rm.rint false n d k : ℤ) = ⌊x / ulp x⌋ := by
    rw [rint_lower, normalized]
  have u : (Mode.rp.rint false n d k : ℤ) = ⌈x / ulp x⌉ := by
    rw [rint_upper _ _ hd, normalized]
  change (∃ w, _ ∧ Represents false w (down x)) ∧ (∃ w, _ ∧ Represents false w (up x))
  constructor
  · rw [down, ← l, Int.cast_natCast]
    exact word hn hd q .rm false h _ (by omega) (by omega) rfl
  · rw [up, ← u, Int.cast_natCast]
    exact word hn hd q .rp false h _ (by omega) (by omega) rfl

private theorem rint_error {n d : ℕ} (hd : 0 < d) (neg : Bool) (k : ℤ) :
    |(Mode.rn.rint neg n d k:ℝ) - realOf n d k| ≤ 1/2 := by
  rw [shifted]
  unfold Mode.rint
  generalize n * 2 ^ k.toNat = a
  have b0 : 0 < d * 2^(-k).toNat := by positivity
  generalize d * 2 ^ (-k).toNat = b at *
  have hb : (0:ℝ) < b := by exact_mod_cast b0
  have e : ((a/b:ℕ):ℝ) * b + (a%b:ℕ) = a := by exact_mod_cast Nat.div_add_mod' a b
  have r : ((a%b:ℕ):ℝ) < b := by exact_mod_cast Nat.mod_lt a b0
  have p : (0:ℝ) ≤ (a%b:ℕ) := Nat.cast_nonneg _
  rw [abs_le, Nat.cast_add]
  dsimp only
  by_cases h : (a%b != 0 && (decide (b < 2 * (a%b)) ||
      (2 * (a%b) == b && a/b%2 == 1))) = true
  · have t : (b:ℝ) ≤ 2 * (a%b:ℕ) := by
      simp at h
      exact_mod_cast (show b ≤ 2*(a%b) by omega)
    rw [h, Bool.toNat_true, Nat.cast_one]
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', sub_le_iff_le_add, ← sub_le_iff_le_add']
    rw [div_le_iff₀ hb, le_div_iff₀ hb]
    constructor <;> linarith
  · have t : 2 * ((a%b:ℕ):ℝ) ≤ b := by
      simp at h
      exact_mod_cast (show 2*(a%b) ≤ b by omega)
    rw [Bool.eq_false_iff.mpr h, Bool.toNat_false, Nat.cast_zero]
    rw [le_sub_iff_add_le, ← le_sub_iff_add_le', sub_le_iff_le_add, ← sub_le_iff_le_add']
    rw [div_le_iff₀ hb, le_div_iff₀ hb]
    constructor <;> linarith

/-- Nearest integer quotient with ties to the even significand. -/
def evenQuotient (a b : ℕ) :=
  a/b + if b < 2*(a%b) ∨ (2*(a%b) = b ∧ a/b%2 = 1) then 1 else 0

private theorem even_mul (a b z : ℕ) (hz : 0 < z) :
    evenQuotient (a*z) (b*z) = evenQuotient a b := by
  rw [evenQuotient,evenQuotient,Nat.mul_div_mul_right _ _ hz,Nat.mul_mod_mul_right,
    ← Nat.mul_assoc]
  simp only [mul_lt_mul_iff_left₀ hz,mul_left_inj' hz.ne']

private theorem even_ratio {a b m n : ℕ} (hb : 0 < b) (hn : 0 < n)
    (e : (a:ℝ)/b = (m:ℝ)/n) :
    evenQuotient a b = evenQuotient m n := by
  have h : a*n = m*b := by
    have r := (div_eq_div_iff (by positivity) (by positivity)).mp e
    exact_mod_cast r
  rw [← even_mul a b n hn,← even_mul m n b hb,h,mul_comm b n]

private theorem rint_even (n d : ℕ) (hd : 0 < d) (neg : Bool) (k : ℤ) :
    Mode.rn.rint neg n d k = evenQuotient (n * 2^k.toNat) (d * 2^(-k).toNat) := by
  unfold Mode.rint evenQuotient
  generalize n * 2^k.toNat = a
  have hp : 0 < d * 2^(-k).toNat := by positivity
  generalize d * 2^(-k).toNat = b at *
  have bit (v : Bool) : v.toNat = if v then 1 else 0 := by cases v <;> rfl
  simp only [bit, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne,
    decide_eq_true_eq, beq_iff_eq]
  split_ifs <;> first | rfl | omega

/-- A normal binary64 result is specified by its exact mantissa for any
integer ratio representing the argument in units of its last place. -/
def Nearest (x y : ℝ) :=
  ∀ a b : ℕ, 0 < b → (a:ℝ)/b = x/ulp x → y = (evenQuotient a b:ℝ)*ulp x

/-- Integer conversion and division for the floor hint use nearest with
ties to even. Either sign satisfies the error bound of `Geometric.Hint`. -/
theorem nearest_exact (neg : Bool) (n d : ℕ) (q : ℤ) (hd : 0 < d)
    (h : InRange ((n:ℝ) / d * 2^q)) :
    let x := (n:ℝ) / d * 2^q
    ∃ w y, f64.round .rn false false (.num neg n d q) = some w ∧
      Represents neg w y ∧ Nearest x y ∧ Geometric.Near (if neg then -x else x) (if neg then -y else y) := by
  dsimp only
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨f64.sign neg, 0, ?_, ⟨0, -1074, ?_, by simp⟩, ?_, ?_⟩
    · rw [Fmt.round, ite_eq_left rfl, ite_eq_left (Nat.zero_le _), Nat.add_zero]
    · cases neg <;> decide +kernel
    · intro a b hb eq
      have ha : a = 0 := by simpa [hb.ne'] using eq
      simp [ha,evenQuotient]
    · simp [Geometric.Near]
  let x := realOf n d q
  let k := q - Int.log 2 x + 52
  let s := Mode.rn.rint neg n d k
  have hx : 0 < x := by unfold x realOf; positivity
  have r : |(s:ℝ) - x / ulp x| ≤ 1/2 := by
    have e := rint_error (n := n) hd neg (q - Int.log 2 (realOf n d q) + 52)
    rwa [normalized] at e
  have a : (2:ℝ)^52 ≤ x / ulp x := by
    rw [le_div_iff₀ (ulp_pos _), mul_comm]
    exact ulp_le hx
  have b : x / ulp x < (2:ℝ)^53 := by
    rw [div_lt_iff₀ (ulp_pos _), mul_comm]
    exact lt_ulp x
  have h1 : 2^52 ≤ s := by
    by_contra! e
    have t : (s:ℝ) + 1 ≤ 2^52 := by exact_mod_cast Nat.succ_le_iff.mpr e
    linarith only [t, a, (abs_le.mp r).1]
  have h2 : s ≤ 2^53 := by
    by_contra! e
    have t : (2:ℝ)^53 + 1 ≤ s := by exact_mod_cast Nat.succ_le_iff.mpr e
    linarith only [t, b, (abs_le.mp r).2]
  obtain ⟨w, hw, f⟩ := word hn hd q .rn neg h s h1 h2 rfl
  refine ⟨w, s * ulp x, hw, f, ?_, ?_⟩
  · intro a b hb ratio
    change (a:ℝ)/b = realOf n d q / ulp (realOf n d q) at ratio
    rw [← normalized,shifted] at ratio
    have eq : evenQuotient a b = s :=
      (even_ratio hb (by positivity) ratio).trans (rint_even n d hd neg k).symm
    rw [eq]; rfl
  have ne : Geometric.Near x (s * ulp x) := by
    have m := mul_le_mul_of_nonneg_right r (ulp_pos x).le
    rw [← abs_of_pos (ulp_pos x), ← abs_mul, abs_of_pos (ulp_pos x), sub_mul,
      div_mul_cancel₀ _ (ulp_pos x).ne'] at m
    rw [Geometric.Near, abs_of_pos hx]
    linarith only [m, ulp_le hx]
  cases neg
  · exact ne
  · change Geometric.Near (-x) (-(s * ulp x))
    rw [Geometric.Near, neg_sub_neg, abs_neg, abs_sub_comm]
    exact ne

theorem nearest_round (neg : Bool) (n d : ℕ) (q : ℤ) (hd : 0 < d)
    (h : InRange ((n:ℝ) / d * 2^q)) :
    let x := (n:ℝ) / d * 2^q
    ∃ w y, f64.round .rn false false (.num neg n d q) = some w ∧
      Represents neg w y ∧ Geometric.Near (if neg then -x else x) (if neg then -y else y) := by
  obtain ⟨w,y,e,r,_,bound⟩ := nearest_exact neg n d q hd h
  exact ⟨w,y,e,r,bound⟩

theorem coefficient {w : ℕ} (hl : 2^52 ≤ w) (hu : w / 2^52 ≤ 1075) :
    Represents false w (bits w) := by
  have k := signed_word false hl (show w < 2047 * 2^52 by omega)
  rw [show f64.sign false = 0 by rfl, Nat.zero_add] at k
  refine ⟨_, _, k, ?_⟩
  have e : (↑(w/2^52:ℕ) : ℤ) - 1023 - 52 = -((1075 - w/2^52 : ℕ) : ℤ) := by omega
  rw [bits, e, zpow_neg, zpow_natCast, div_eq_mul_inv]

theorem significand_lt {w n : ℕ} {q : ℤ} (e : f64.ex false w = .num false n 1 q) :
    n < 2^53 := by
  have u : (f64.model w).fracField < 2^52 := by
    rw [Model.fracField, BitVec.toNat_and]
    change (f64.model w).bits.toNat &&& (2^52-1) < 2^52
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by positivity)
  by_cases h : ((f64.model w).isNaN || (f64.model w).isInf) = true
  · simp only [Fmt.ex, Fmt.decode, h, ↓reduceIte] at e
    split at e <;> contradiction
  · simp only [Fmt.ex, Fmt.decode, h, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
      Ex.num.injEq] at e
    have he := e.2.1
    rw [e.1] at he
    simp only [Bool.false_eq_true, ↓reduceIte, show f64.fracWidth = 52 by decide] at he
    split at he <;> omega

/-- Exact rounding of a quotient whose value fits a binary64 significand. -/
theorem round_ratio (neg : Bool) (n d : ℕ) (q : ℤ) (hd : 0 < d) {a : ℕ} {b : ℤ} (hs : a < 2^53)
    (small : (n:ℝ)/d*2^q = a*(2:ℝ)^b)
    (h : InRange ((n:ℝ) / d * (2:ℝ)^q)) :
    ∃ v, f64.round .rn false false (.num neg n d q) = some v ∧
      Represents neg v ((n:ℝ) / d * (2:ℝ)^q) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · refine ⟨f64.sign neg, ?_, ⟨0, -1074, ?_, by simp⟩⟩
    · rw [Fmt.round, ite_eq_left rfl, ite_eq_left (Nat.zero_le _), Nat.add_zero]
    · cases neg <;> decide +kernel
  let x := (n:ℝ) / d * 2^q
  have he : realOf n d q = x := rfl
  have lt : x < (2:ℝ)^(b + 53) := by
    unfold x
    rw [small, zpow_add₀ (by norm_num) b 53, mul_comm]
    apply mul_lt_mul_of_pos_left _ (by positivity)
    rw [show (53:ℤ) = (53:ℕ) by rfl, zpow_natCast]
    exact_mod_cast hs
  have pos : 0 < x := by unfold x; positivity
  have he' : (2:ℝ)^(Int.log 2 x) ≤ x := by exact_mod_cast Int.zpow_log_le_self (by decide) pos
  have lt' := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (he'.trans_lt lt)
  let m : ℕ := a * 2^(b - (Int.log 2 x - 52)).toNat
  have grid : x / ulp x = m := by
    have u : ((b - (Int.log 2 x - 52)).toNat:ℤ) = b - (Int.log 2 x - 52) := by omega
    unfold m
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast, u, zpow_sub₀ (by norm_num) b]
    conv => lhs; arg 1; rw [show x = _ from small]
    exact mul_div_assoc _ _ _
  have s := significands pos
  rw [grid, Int.floor_natCast, Int.ceil_natCast] at s
  let k := q - Int.log 2 (realOf n d q) + 52
  have err := rint_error (n := n) (d := d) hd neg k
  unfold k at err
  rw [normalized, he, grid, abs_le] at err
  have err' : (Mode.rn.rint neg n d k : ℝ) = m := by
    by_contra! neq
    rcases lt_or_gt_of_ne neq with a | a
    · have t : Mode.rn.rint neg n d k < m := by exact_mod_cast a
      have u : (Mode.rn.rint neg n d k : ℝ) + 1 ≤ m := by exact_mod_cast t
      unfold k at u
      rw [he] at u
      linarith only [err.1, u]
    · have t : m < Mode.rn.rint neg n d k := by exact_mod_cast a
      have u : (m:ℝ) + 1 ≤ Mode.rn.rint neg n d k := by exact_mod_cast t
      unfold k at u
      rw [he] at u
      linarith only [err.2, u]
  have t := word hn hd q .rn neg (by rwa [he]) m
    (by omega) (by omega) (by exact_mod_cast err')
  rw [he, ← grid, div_mul_cancel₀ _ (ulp_pos x).ne'] at t
  exact t

/-- Shifting an integer significand by a power of two within the normal
range involves no rounding. This also covers the integer prefixes. -/
theorem round_shift (neg : Bool) (n : ℕ) (q : ℤ) {a : ℕ} {b : ℤ} (hs : a < 2^53)
    (small : (n:ℝ)*2^q = a*(2:ℝ)^b)
    (h : InRange (n * (2:ℝ)^q)) :
    ∃ v, f64.round .rn false false (.num neg n 1 q) = some v ∧
      Represents neg v (n * (2:ℝ)^q) := by
  simpa only [Nat.cast_one, div_one] using
    round_ratio neg n 1 q (by decide) hs (b := b) (by simpa using small) (by simpa using h)

theorem round_exact (neg : Bool) (n : ℕ) (q : ℤ) (hs : n < 2^53)
    (h : InRange (n * (2:ℝ)^q)) :
    ∃ v, f64.round .rn false false (.num neg n 1 q) = some v ∧
      Represents neg v (n * (2:ℝ)^q) :=
  round_shift neg n q hs (b := q) rfl h

end Double

end
end SigabaNeo.Lattices.GPU.Trapdoor
