import SigabaNeoStd.GPU.PTX.Block.Fields
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Limbs

/-!
# The packing stage of the compiled `cutoff`

The last stage of `sigaba::mp12::cutoff` tests whether `b.x[13] << bucket` leaves 32 bits and
otherwise reads six 32-bit windows of adjacent words of `b`. The compiled code masks word 13
with `0xFFFFFFFF00000000 >> bucket`, joins two adjacent words with `bfi.b64`, shifts the pair
right by `32 - bucket` with `shr.u64` and truncates it with `cvt.u32.u64`.

This file evaluates those operations with `Lachesis.AluOp.apply` on the numerical words
`Fixed.word b i` and identifies the results with the condition and the six words of
`Fixed.pack b bucket` for `bucket ≤ 31`. It does not depend on a listing or on instruction
positions.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym.Block Lachesis

set_option exponentiation.threshold 512

/-! ## The words of `Fixed.pack` -/

/-- The condition of `Fixed.pack`: `b.x[13] << bucket` leaves 32 bits. -/
abbrev overflow (b bucket : ℕ) : Prop := Fixed.word b 13 * 2 ^ bucket % 2 ^ 64 / 2 ^ 32 ≠ 0

/-- Output word `i` of `Fixed.pack` when the mask test fails: the pair of words `i + 8` and
`i + 7` of `b` shifted right by `32 - bucket`. -/
def window (b bucket i : ℕ) : ℕ :=
  (2 ^ 32 * Fixed.word b (i + 8) ||| Fixed.word b (i + 7)) / 2 ^ (32 - bucket) % 2 ^ 32

/-- Output word `i` of `Fixed.pack`. -/
def packWord (b bucket i : ℕ) : ℕ := if overflow b bucket then 2 ^ 32 - 1 else window b bucket i

theorem window_lt (b bucket i : ℕ) : window b bucket i < 2 ^ 32 := Nat.mod_lt _ (by decide)

theorem packWord_lt (b bucket i : ℕ) : packWord b bucket i < 2 ^ 32 := by
  unfold packWord
  split
  · decide
  · exact window_lt b bucket i

theorem packWord_of_overflow {b bucket : ℕ} (h : overflow b bucket) (i : ℕ) :
    packWord b bucket i = 2 ^ 32 - 1 := ite_eq_left h

theorem packWord_of_not_overflow {b bucket : ℕ} (h : ¬overflow b bucket) (i : ℕ) :
    packWord b bucket i = window b bucket i := ite_eq_right h

/-- `Fixed.pack` is the value of its six words. -/
theorem pack_eq_sum (b bucket : ℕ) :
    Fixed.pack b bucket = ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * packWord b bucket i := by
  unfold Fixed.pack
  split
  next h => exact Finset.sum_congr rfl fun i _ ↦ by rw [packWord_of_overflow h]
  next h => exact Finset.sum_congr rfl fun i _ ↦ by rw [packWord_of_not_overflow h, window]

/-- Word `i` of the packed value. -/
theorem word_pack (b bucket : ℕ) {i : ℕ} (hi : i < 6) :
    Fixed.word (Fixed.pack b bucket) i = packWord b bucket i := by
  rw [pack_eq_sum]
  exact Limbs.word_pack (fun i _ => packWord_lt b bucket i) hi

theorem pack_lt (b bucket : ℕ) : Fixed.pack b bucket < 2 ^ 192 := by
  rw [pack_eq_sum]
  exact Limbs.pack_lt (n := 6) (fun i _ => packWord_lt b bucket i)

/-- Both the saturated and the packed result fit the six return words. -/
theorem cutoff_lt (r bucket : ℕ) : Fixed.cutoff r bucket < 2 ^ 192 := by
  unfold Fixed.cutoff
  split
  · decide
  · exact pack_lt _ _

/-- A 192-bit value is determined by its six words. -/
theorem eq_sum_word {p : ℕ} (hp : p < 2 ^ 192) :
    p = ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * Fixed.word p i := by
  have h := Fixed.slice_eq p 0 6
  rw [Fixed.slice, Nat.mul_zero, pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by norm_num; omega)]
    at h
  exact h.symm.trans (Finset.sum_congr rfl fun i _ ↦ by rw [Nat.zero_add])

/-- The six words characterize the packed value. -/
theorem eq_pack_of_words {p b bucket : ℕ} (hp : p < 2 ^ 192)
    (h : ∀ i < 6, Fixed.word p i = packWord b bucket i) : p = Fixed.pack b bucket := by
  rw [pack_eq_sum, eq_sum_word hp]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-- Six returned words that agree with `packWord` denote the packed value. -/
theorem sum_eq_pack {r : ℕ → ℕ} {b bucket : ℕ} (h : ∀ i < 6, r i = packWord b bucket i) :
    ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * r i = Fixed.pack b bucket := by
  rw [pack_eq_sum]
  exact Finset.sum_congr rfl fun i hi ↦ by rw [h i (Finset.mem_range.mp hi)]

/-! ## Single operations -/

/-- `and.b64 d, x, 4294967295` keeps the low word. -/
theorem low_apply (x : ℕ) : (AluOp.and 64).apply [x, 4294967295] = x % 2 ^ 32 := by
  change (x &&& 2 ^ 32 - 1) % 2 ^ 64 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

/-- `sub.s32 d, 32, bucket` is the shift count `32 - bucket`. -/
theorem count_apply {bucket : ℕ} (hk : bucket ≤ 32) :
    (AluOp.sub 32).apply [32, bucket] = 32 - bucket := by
  change ((((32 : ℕ) : ℤ) - (bucket : ℤ)) % 2 ^ 32).toNat = _
  omega

/-- `shr.u64` by a count of at most 64 divides. -/
theorem shr_apply {x s : ℕ} (hx : x < 2 ^ 64) (hs : s ≤ 64) :
    (AluOp.shr 64 false).apply [x, s] = x / 2 ^ s := by
  change (x % 2 ^ 64) >>> Nat.min (s % 2 ^ 32) 64 = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (by omega), show Nat.min s 64 = s from
    Nat.min_eq_left hs, Nat.shiftRight_eq_div_pow]

/-- `cvt.u32.u64` keeps the low word. -/
theorem cvt_apply (x : ℕ) : (AluOp.cvt 32 64 false).apply [x] = x % 2 ^ 32 := by
  change x % 2 ^ 64 % 2 ^ 32 = _
  omega

/-- `bfi.b64 d, a, b, 32, 32` puts the low word of `a` above the low word of `b`. -/
theorem bfi_apply (a b : ℕ) :
    (AluOp.bfi 64).apply [a, b, 32, 32] = 2 ^ 32 * (a % 2 ^ 32) + b % 2 ^ 32 := by
  change ofBits 64 (fun i ↦ if 32 ≤ i ∧ i < 32 + 32 then a.testBit (i - 32) else b.testBit i) = _
  rw [restoreBits _ (joinBits 32 a b) 64 fun i hi ↦ by
    rw [joinBits_test]
    by_cases h : i < 32
    · rw [ite_eq_left h, ite_eq_right (by omega)]
    · rw [ite_eq_right h, ite_eq_left (by omega)]]
  unfold joinBits
  omega

/-- `setp.ne` against zero, signed or unsigned, tests a 64-bit value for zero. -/
theorem ne_apply {x : ℕ} (hx : x < 2 ^ 64) (sg : Bool) :
    (AluOp.setp .ne 64 sg).apply [x, 0] = if x ≠ 0 then 1 else 0 := by
  change (if Cmp.ne.on 64 sg x 0 then 1 else 0) = _
  have e : Cmp.ne.on 64 sg x 0 = decide (x ≠ 0) := by
    cases sg
    · by_cases h : x = 0
      · subst h
        decide
      · have t : ((x : ℤ) % 18446744073709551616) ≠ 0 := by omega
        simp [Cmp.on, Cmp.test, h, t]
    · have t : Lachesis.toInt 64 x ≠ 0 ↔ x ≠ 0 := by
        unfold Lachesis.toInt
        rw [Nat.mod_eq_of_lt hx]
        split <;> omega
      have z : Lachesis.toInt 64 0 = 0 := by decide
      by_cases h : x = 0
      · subst h
        decide
      · have n := t.mpr h
        simp [Cmp.on, Cmp.test, z, h, n]
  rw [e]
  by_cases h : x = 0 <;> simp [h]

/-! ## The mask test -/

/-- `mov.u64 d, -4294967296` followed by `shr.u64 d, d, bucket`. -/
theorem mask_apply {bucket : ℕ} (hk : bucket ≤ 32) :
    (AluOp.shr 64 false).apply [18446744069414584320, bucket] =
      2 ^ (32 - bucket) * (2 ^ 32 - 1) := by
  rw [shr_apply (by decide) (by omega)]
  have e : 18446744069414584320 = 2 ^ bucket * (2 ^ (32 - bucket) * (2 ^ 32 - 1)) := by
    rw [← Nat.mul_assoc, ← pow_add, show bucket + (32 - bucket) = 32 by omega]
    norm_num
  rw [e, Nat.mul_div_cancel_left _ (by positivity)]

/-- Masking a 32-bit word with the shifted mask clears its low `s` bits. -/
theorem mask_and {s w : ℕ} (hs : s ≤ 32) (hw : w < 2 ^ 32) :
    2 ^ s * (2 ^ 32 - 1) &&& w = 2 ^ s * (w / 2 ^ s) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_mul,
    Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
  by_cases h : s ≤ i
  · rw [show i - s + s = i by omega]
    by_cases h2 : i < 32
    · simp [h, show i - s < 32 by omega]
    · have hf : w.testBit i = false :=
        Nat.testBit_lt_two_pow (lt_of_lt_of_le hw (Nat.pow_le_pow_right (by decide) (by omega)))
      simp [hf]
  · simp [h]

/-- The masked word of the compiled test. -/
theorem test_apply {w bucket : ℕ} (hw : w < 2 ^ 32) (hk : bucket ≤ 32) :
    (AluOp.and 64).apply [(AluOp.shr 64 false).apply [18446744069414584320, bucket], w] =
      2 ^ (32 - bucket) * (w / 2 ^ (32 - bucket)) := by
  rw [mask_apply hk]
  change (2 ^ (32 - bucket) * (2 ^ 32 - 1) &&& w) % 2 ^ 64 = _
  rw [mask_and (by omega) hw]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega))

/-- The masked word is nonzero exactly when the shifted word leaves 32 bits. -/
theorem test_ne {w bucket : ℕ} (hw : w < 2 ^ 32) (hk : bucket ≤ 31) :
    2 ^ (32 - bucket) * (w / 2 ^ (32 - bucket)) ≠ 0 ↔ w * 2 ^ bucket % 2 ^ 64 / 2 ^ 32 ≠ 0 := by
  have hce : 2 ^ bucket * 2 ^ (32 - bucket) = 2 ^ 32 := by
    rw [← pow_add, show bucket + (32 - bucket) = 32 by omega]
  have hc : 2 ^ bucket ≤ 2 ^ 31 := Nat.pow_le_pow_right (by decide) hk
  have he : 0 < 2 ^ (32 - bucket) := by positivity
  have hm : w * 2 ^ bucket % 2 ^ 64 = w * 2 ^ bucket :=
    Nat.mod_eq_of_lt (by nlinarith)
  rw [hm, Nat.mul_ne_zero_iff, Nat.div_ne_zero_iff, Nat.div_ne_zero_iff]
  generalize 2 ^ (32 - bucket) = e at hce he
  generalize 2 ^ bucket = c at hce hc
  constructor
  · rintro ⟨-, -, h⟩
    refine ⟨by decide, ?_⟩
    calc 2 ^ 32 = e * c := by rw [Nat.mul_comm, hce]
      _ ≤ w * c := Nat.mul_le_mul_right _ h
  · rintro ⟨-, h⟩
    refine ⟨by omega, by omega, ?_⟩
    rw [← hce, Nat.mul_comm c e] at h
    exact Nat.le_of_mul_le_mul_right h (by nlinarith)

/-- The predicate of the compiled branch on the real word 13: the mask
`0xFFFFFFFF00000000 >> bucket` meets `b.x[13]` exactly under the condition of `Fixed.pack`. -/
theorem overflow_apply (b : ℕ) {bucket : ℕ} (hk : bucket ≤ 31) (sg : Bool) :
    (AluOp.setp .ne 64 sg).apply
        [(AluOp.and 64).apply
          [(AluOp.shr 64 false).apply [18446744069414584320, bucket], Fixed.word b 13], 0] =
      if overflow b bucket then 1 else 0 := by
  have hw := Fixed.word_lt b 13
  rw [test_apply hw (by omega), ne_apply
    (lt_of_le_of_lt (Nat.mul_div_le _ _) (by omega))]
  exact if_congr (test_ne hw hk) rfl rfl

/-! ## The windows -/

/-- Shifting a joined pair of words and truncating gives a window of `Fixed.pack`. -/
theorem window_eq {b bucket i hi lo : ℕ} (hh : hi = Fixed.word b (i + 8))
    (hl : lo = Fixed.word b (i + 7)) :
    (2 ^ 32 * hi + lo) / 2 ^ (32 - bucket) % 2 ^ 32 = window b bucket i := by
  subst hh hl
  rw [window, Nat.two_pow_add_eq_or_of_lt (Fixed.word_lt b (i + 7))]

/-- Output words 0 to 4: `bfi.b64`, `shr.u64` by `32 - bucket` and `cvt.u32.u64` on two
registers whose low words are words `i + 8` and `i + 7` of `b`. -/
theorem pair_apply {b bucket i hi lo : ℕ} (hh : hi % 2 ^ 32 = Fixed.word b (i + 8))
    (hl : lo % 2 ^ 32 = Fixed.word b (i + 7)) :
    (AluOp.cvt 32 64 false).apply
        [(AluOp.shr 64 false).apply [(AluOp.bfi 64).apply [hi, lo, 32, 32], 32 - bucket]] =
      window b bucket i := by
  rw [bfi_apply, cvt_apply, shr_apply (by omega) (by omega)]
  exact window_eq hh hl

/-- Output word 5: `shr.u64` by `32 - bucket` and `cvt.u32.u64` on the 64-bit register that
holds words 13 and 12 of `b`. -/
theorem top_apply {b bucket top : ℕ} (ht : top < 2 ^ 64) (hh : top / 2 ^ 32 = Fixed.word b 13)
    (hl : top % 2 ^ 32 = Fixed.word b 12) :
    (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [top, 32 - bucket]] =
      window b bucket 5 := by
  rw [cvt_apply, shr_apply ht (by omega)]
  rw [← window_eq (i := 5) hh hl]
  congr 2
  omega

/-- The same windows with the shift count computed by `sub.s32`. -/
theorem pair_count_apply {b bucket i hi lo : ℕ} (hk : bucket ≤ 32)
    (hh : hi % 2 ^ 32 = Fixed.word b (i + 8)) (hl : lo % 2 ^ 32 = Fixed.word b (i + 7)) :
    (AluOp.cvt 32 64 false).apply
        [(AluOp.shr 64 false).apply
          [(AluOp.bfi 64).apply [hi, lo, 32, 32], (AluOp.sub 32).apply [32, bucket]]] =
      window b bucket i := by
  rw [count_apply hk, pair_apply hh hl]

theorem top_count_apply {b bucket top : ℕ} (hk : bucket ≤ 32) (ht : top < 2 ^ 64)
    (hh : top / 2 ^ 32 = Fixed.word b 13) (hl : top % 2 ^ 32 = Fixed.word b 12) :
    (AluOp.cvt 32 64 false).apply
        [(AluOp.shr 64 false).apply [top, (AluOp.sub 32).apply [32, bucket]]] =
      window b bucket 5 := by
  rw [count_apply hk, top_apply ht hh hl]

/-! ## The returned words -/

/-- The six returned words of the fall-through path are the words of `Fixed.pack`. -/
theorem packWord_window {b bucket : ℕ} (h : ¬overflow b bucket) {r : ℕ → ℕ}
    (hr : ∀ i < 6, r i = window b bucket i) :
    ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * r i = Fixed.pack b bucket :=
  sum_eq_pack fun i hi ↦ by rw [hr i hi, packWord_of_not_overflow h]

/-- The six all-ones words of the taken branch are the words of `Fixed.pack`. -/
theorem packWord_ones {b bucket : ℕ} (h : overflow b bucket) {r : ℕ → ℕ}
    (hr : ∀ i < 6, r i = 4294967295) :
    ∑ i ∈ Finset.range 6, 2 ^ (32 * i) * r i = Fixed.pack b bucket :=
  sum_eq_pack fun i hi ↦ by rw [hr i hi, packWord_of_overflow h]; norm_num

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
