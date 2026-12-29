import SigabaNeoStd.Machines.ComponentMachine.Basic

/-!
# The dimensions of the `ParseInst` machine as formulas

The dimensions of the ExpLUT instance for `S` states at the index `k`, written as plain formulas
over `ℕ` (they agree definitionally with `AdvancedCryptography.ExpLUT.Dim.dims`):

* `addrF S = ⌈log₂ (256 S)⌉`, `eF S k = addrF S + 1 + 2 ⌈log₂ (k + 1)⌉ + ⌈log₂ (⌈log₂ (k + 1)⌉ + 1)⌉`, `NF S k = 2^(eF S k)`;
* `unitF S k = (addrF S + 16) (k + 1)`, `KF S k = 8 unitF logUnitF`;
* `mbF S k = 3 N K + 408 unit`, and the rows of an instance word
  `RF S k = mb + K + 1 + K (2 addr) + K (2 addr)`.

Facts for the machine computing them in unary (`ExpLUTParse.DimsProg`):

* `clog_succ_eq_size`: `⌈log₂ (k + 1)⌉` is the bit length of `k`;
* `addrF_cons`: on a word `true :: t` of value `S`,
  `addrF S = 8 + |t| + (if bitsVal t = 0 then 0 else 1)`; `addrF_zero`;
* `bitsBE_size_shape`: the word `Component.bitsBE (Nat.size S) S` is `[]` or starts with `true`;
* `DimBounds`: every quantity the machine builds is at most `RF S k`.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTParse

open SigabaNeo.Tape SigabaNeo.Circuit

/-- `⌈log₂ (256 S)⌉`: the address bits. -/
def addrF (S : ℕ) : ℕ := Nat.clog 2 (S * 256)

/-- `log₂ N`. -/
def eF (S k : ℕ) : ℕ := addrF S + 1 + 2 * Nat.clog 2 (k + 1) + Nat.clog 2 (Nat.clog 2 (k + 1) + 1)

/-- The ring degree `N`. -/
def NF (S k : ℕ) : ℕ := 2 ^ eF S k

/-- The unit of the bit lengths. -/
def unitF (S k : ℕ) : ℕ := (addrF S + 16) * (k + 1)

/-- Logarithmic bound for one layer. -/
def logUnitF (S k : ℕ) : ℕ := addrF S + 16 + 4 * Nat.clog 2 (k + 1)

/-- The modulus bits `K`. -/
def KF (S k : ℕ) : ℕ := 8 * (unitF S k * logUnitF S k)

/-- The columns `m̄`. -/
def mbF (S k : ℕ) : ℕ := 3 * (NF S k * KF S k) + 408 * unitF S k

/-- The rows of an instance word. -/
def RF (S k : ℕ) : ℕ :=
  mbF S k + KF S k + 1 + KF S k * (addrF S * 2) + KF S k * (addrF S * 2)

/-! ### Logarithms from bit lengths -/

theorem clog_succ_eq_size (k : ℕ) : Nat.clog 2 (k + 1) = Nat.size k := by
  refine le_antisymm ?_ ?_
  · exact Nat.clog_le_of_le_pow (Nat.lt_size_self k)
  · rw [Nat.size_le]
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (k + 1)
    omega

theorem addrF_zero : addrF 0 = 0 := by simp [addrF]

theorem bitsVal_true_cons (t : List Bool) : bitsVal (true :: t) = 2 ^ t.length + bitsVal t := by
  simp [bitsVal]

theorem addrF_cons (t : List Bool) :
    addrF (bitsVal (true :: t)) = 8 + t.length + (if bitsVal t = 0 then 0 else 1) := by
  rw [addrF, bitsVal_true_cons]
  have hv := bitsVal_lt t
  set n := t.length
  set v := bitsVal t
  split_ifs with h0
  · rw [h0, Nat.add_zero, show 2 ^ n * 256 = 2 ^ (8 + n) by rw [pow_add]; norm_num; ring]
    exact Nat.clog_pow 2 _ (by norm_num)
  · refine le_antisymm (Nat.clog_le_of_le_pow ?_) ?_
    · rw [show 8 + n + 1 = n + 9 by omega, pow_add]; norm_num
      omega
    · rw [show 8 + n + 1 = (8 + n) + 1 by omega, Nat.succ_le_iff,
        Nat.lt_clog_iff_pow_lt (by norm_num), pow_add]
      norm_num
      omega

/-- The binary word of `S` (no leading zeros) is empty or starts with `true`. -/
theorem bitsBE_size_shape (S : ℕ) :
    (S = 0 ∧ Component.bitsBE (Nat.size S) S = []) ∨
      (0 < S ∧ ∃ t, Component.bitsBE (Nat.size S) S = true :: t) := by
  rcases Nat.eq_zero_or_pos S with rfl | hS
  · left; simp [Component.bitsBE]
  · right
    refine ⟨hS, ?_⟩
    have hv := bitsVal_bitsBE_size S
    have hl : (Component.bitsBE (Nat.size S) S).length = Nat.size S := Component.length_bitsBE _ _
    have hpos : 0 < Nat.size S := Nat.size_pos.mpr hS
    have hlow : 2 ^ (Nat.size S - 1) ≤ S := Nat.lt_size.mp (by omega)
    generalize Component.bitsBE (Nat.size S) S = w at hv hl
    match w, hl with
    | [], hl => simp at hl; omega
    | true :: t, _ => exact ⟨t, rfl⟩
    | false :: t, hl =>
      exfalso
      simp only [bitsVal_cons_false] at hv
      have := bitsVal_lt t
      simp only [List.length_cons] at hl
      rw [show t.length = Nat.size S - 1 by omega, hv] at this
      omega

/-! ### Bounds -/

theorem addrF_le_bits (S : ℕ) : S * 256 ≤ 2 ^ addrF S := Nat.le_pow_clog (by norm_num) _

theorem le_NF (S k : ℕ) : S ≤ NF S k ∧ k + 1 ≤ NF S k ∧ eF S k < NF S k := by
  have h1 := addrF_le_bits S
  have h2 : k < 2 ^ Nat.clog 2 (k + 1) := by
    have := Nat.le_pow_clog (by norm_num : 1 < 2) (k + 1); omega
  have hmono : ∀ a b, a ≤ b → 2 ^ a ≤ 2 ^ b := fun a b h => Nat.pow_le_pow_right (by norm_num) h
  refine ⟨?_, ?_, ?_⟩
  · exact (show S ≤ 2 ^ addrF S by omega).trans (hmono _ _ (by unfold eF; omega))
  · exact (show k + 1 ≤ 2 ^ Nat.clog 2 (k + 1) by omega).trans (hmono _ _ (by unfold eF; omega))
  · exact Nat.lt_two_pow_self

theorem unitF_ge (S k : ℕ) : addrF S + 16 ≤ unitF S k ∧ k + 1 ≤ unitF S k := by
  unfold unitF
  constructor
  · exact Nat.le_mul_of_pos_right _ (by omega)
  · exact Nat.le_mul_of_pos_left _ (by omega)

theorem logUnitF_le_KF (S k : ℕ) : logUnitF S k ≤ KF S k := by
  have hu := (unitF_ge S k).2
  have := Nat.le_mul_of_pos_left (logUnitF S k) (show 0 < unitF S k by omega)
  unfold KF; omega

/-- The quantities the prephase builds, bounded by the rows `R`. -/
theorem dim_bounds (S k : ℕ) :
    1 ≤ NF S k ∧ S ≤ NF S k ∧ k + 1 ≤ NF S k ∧ eF S k ≤ NF S k ∧
    addrF S + 16 ≤ unitF S k ∧ k + 1 ≤ unitF S k ∧ 2 * unitF S k ≤ KF S k ∧
    KF S k = 4 * (2 * unitF S k * logUnitF S k) ∧ 1 ≤ KF S k ∧
    NF S k * KF S k ≤ mbF S k ∧ 408 * unitF S k ≤ mbF S k ∧
    mbF S k + KF S k + 1 + KF S k * (addrF S * 2) + KF S k * (addrF S * 2) = RF S k ∧
    addrF S * 2 ≤ KF S k * (addrF S * 2) := by
  obtain ⟨h1, h2, h3⟩ := le_NF S k
  obtain ⟨h4, h5⟩ := unitF_ge S k
  have hK : KF S k = 4 * (2 * unitF S k * logUnitF S k) := by unfold KF; ring
  have hKu : 2 * unitF S k ≤ KF S k := by
    have := Nat.le_mul_of_pos_right (unitF S k) (show 0 < logUnitF S k by unfold logUnitF; omega)
    unfold KF; omega
  have hK1 : 1 ≤ KF S k := by omega
  refine ⟨by omega, h1, h2, h3.le, h4, h5, hKu, hK, hK1, ?_, ?_, rfl, ?_⟩
  · unfold mbF; omega
  · unfold mbF; omega
  · exact Nat.le_mul_of_pos_left _ hK1

end SigabaNeo.ComponentMachines.ExpLUTParse
