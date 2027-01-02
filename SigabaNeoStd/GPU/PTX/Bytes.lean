import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
import SigabaNeoStd.GPU.ABI

/-! Little-endian word arrays shared by the hardware ABIs. -/

namespace PtxSym

open SigabaNeo.Hardware

/-! ## 1. Little-endian `u64[N]` byte-array encoding and decoding -/

/-- Encode `v : Fin N → ZMod q` as `8 * N` little-endian bytes (`u64[N]`). -/
def encodeU64Vec {N q : ℕ} (v : Fin N → ZMod q) : ByteArray :=
  ByteArray.mk (Array.ofFn fun idx : Fin (8 * N) =>
    let i : Fin N := ⟨idx.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩
    let b := idx.val % 8
    (((UInt64.ofNat (v i).val) >>> UInt64.ofNat (8 * b)) &&& 0xFF).toUInt8)

@[simp] theorem encodeU64Vec_size {N q : ℕ} (v : Fin N → ZMod q) :
    (encodeU64Vec v).size = 8 * N := by
  simp [encodeU64Vec, ByteArray.size]

theorem nat_or_mul_two_pow_eq_add {a b k : ℕ} (ha : a < 2 ^ k) : a ||| (b * 2 ^ k) = a + b * 2 ^ k := by
  apply Nat.eq_of_testBit_eq; intro i
  conv_lhs => rw [← Nat.shiftLeft_eq]
  rw [Nat.testBit_or, Nat.testBit_shiftLeft]
  by_cases hi : k ≤ i
  · have ha0 : a.testBit i = false :=
      Nat.testBit_lt_two_pow (lt_of_lt_of_le ha (Nat.pow_le_pow_right (by decide) hi))
    have hpow : 2 ^ i = 2 ^ k * 2 ^ (i - k) := by rw [← pow_add, Nat.add_sub_cancel' hi]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = b / 2 ^ (i - k) := by
      rw [hpow, ← Nat.div_div_eq_div_mul, Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt ha, Nat.zero_add]
    rw [ha0, Bool.false_or, decide_eq_true hi, Bool.true_and]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv]
  · have hlt : i < k := Nat.lt_of_not_ge hi
    have hpow : 2 ^ k = 2 ^ i * 2 ^ (k - i) := by rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hlt)]
    have hdiv : (a + b * 2 ^ k) / 2 ^ i = a / 2 ^ i + b * 2 ^ (k - i) := by
      rw [hpow, show b * (2 ^ i * 2 ^ (k - i)) = (b * 2 ^ (k - i)) * 2 ^ i by ring,
        Nat.add_mul_div_right _ _ (by positivity)]
    have heven : 2 ∣ 2 ^ (k - i) := dvd_pow_self 2 (by omega)
    rcases heven with ⟨m, hm⟩
    have hmod : (a / 2 ^ i + b * 2 ^ (k - i)) % 2 = (a / 2 ^ i) % 2 := by
      rw [hm, show b * (2 * m) = 2 * (b * m) by ring, Nat.add_mul_mod_self_left]
    rw [decide_eq_false hi, Bool.false_and, Bool.or_false]
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow, hdiv, Nat.one_and_eq_mod_two, hmod]

theorem u64_byte_extract_toNat (x : UInt64) (k : ℕ) (hk : k < 8) :
    (((x >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ (8 * k)) % 256 := by
  have hk64 : 8 * k < 64 := by omega
  have h1 : (UInt64.ofNat (8 * k)).toNat = 8 * k := by
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt8.toNat_toUInt64, UInt64.toNat_toUInt8, UInt64.toNat_and, UInt64.toNat_shiftRight, h1,
    Nat.mod_eq_of_lt hk64, Nat.shiftRight_eq_div_pow]
  have h255 : (0xFF : UInt64).toNat = 2 ^ 8 - 1 := rfl
  rw [h255, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_mod]

private theorem u64_byte_reconstruct (x : UInt64) :
    (((x >>> 0) &&& 0xFF).toUInt8.toUInt64 |||
     (((x >>> 8) &&& 0xFF).toUInt8.toUInt64 <<< 8) |||
     (((x >>> 16) &&& 0xFF).toUInt8.toUInt64 <<< 16) |||
     (((x >>> 24) &&& 0xFF).toUInt8.toUInt64 <<< 24) |||
     (((x >>> 32) &&& 0xFF).toUInt8.toUInt64 <<< 32) |||
     (((x >>> 40) &&& 0xFF).toUInt8.toUInt64 <<< 40) |||
     (((x >>> 48) &&& 0xFF).toUInt8.toUInt64 <<< 48) |||
     (((x >>> 56) &&& 0xFF).toUInt8.toUInt64 <<< 56)) = x := by
  apply UInt64.toNat_inj.mp
  have hb : ∀ k (hk : k < 8),
      (((x >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ (8 * k)) % 256 :=
    u64_byte_extract_toNat x
  have hlt : x.toNat < 2 ^ 64 := x.toNat_lt
  have hstep : ∀ (a : ℕ) (b s : UInt64) (k : ℕ), s.toNat = k → k ≤ 56 → a < 2 ^ k → b.toNat < 256 →
      a ||| (b <<< s).toNat = a + b.toNat * 2 ^ k := fun a b s k hsk hs ha hb8 => by
    subst hsk
    have hmul : b.toNat * 2 ^ s.toNat < 2 ^ 64 :=
      lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hb8 (by positivity)) (by
        have : 256 * 2 ^ s.toNat = 2 ^ (8 + s.toNat) := by rw [show (256 : ℕ) = 2 ^ 8 by decide, ← pow_add]
        rw [this]; exact Nat.pow_le_pow_right (by decide) (by omega))
    rw [UInt64.toNat_shiftLeft, Nat.mod_eq_of_lt (by omega : s.toNat < 64), Nat.shiftLeft_eq,
      Nat.mod_eq_of_lt hmul]
    exact nat_or_mul_two_pow_eq_add ha
  simp only [UInt64.toNat_or]
  have h0 : (((x >>> 0) &&& 0xFF).toUInt8.toUInt64).toNat = x.toNat % 256 := by simpa using hb 0 (by decide)
  have h1 : (((x >>> 8) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 8) % 256 := hb 1 (by decide)
  have h2 : (((x >>> 16) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 16) % 256 := hb 2 (by decide)
  have h3 : (((x >>> 24) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 24) % 256 := hb 3 (by decide)
  have h4 : (((x >>> 32) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 32) % 256 := hb 4 (by decide)
  have h5 : (((x >>> 40) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 40) % 256 := hb 5 (by decide)
  have h6 : (((x >>> 48) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 48) % 256 := hb 6 (by decide)
  have h7 : (((x >>> 56) &&& 0xFF).toUInt8.toUInt64).toNat = (x.toNat / 2 ^ 56) % 256 := hb 7 (by decide)
  rw [hstep _ _ 8 8 rfl (by decide) (by rw [h0]; omega) (by rw [h1]; omega)]
  rw [hstep _ _ 16 16 rfl (by decide) (by rw [h0, h1]; omega) (by rw [h2]; omega)]
  rw [hstep _ _ 24 24 rfl (by decide) (by rw [h0, h1, h2]; omega) (by rw [h3]; omega)]
  rw [hstep _ _ 32 32 rfl (by decide) (by rw [h0, h1, h2, h3]; omega) (by rw [h4]; omega)]
  rw [hstep _ _ 40 40 rfl (by decide) (by rw [h0, h1, h2, h3, h4]; omega) (by rw [h5]; omega)]
  rw [hstep _ _ 48 48 rfl (by decide) (by rw [h0, h1, h2, h3, h4, h5]; omega) (by rw [h6]; omega)]
  rw [hstep _ _ 56 56 rfl (by decide) (by rw [h0, h1, h2, h3, h4, h5, h6]; omega) (by rw [h7]; omega)]
  rw [h0, h1, h2, h3, h4, h5, h6, h7]
  omega

theorem readU64LE_encodeU64Vec {N q : ℕ} (v : Fin N → ZMod q) (i : Fin N) :
    readU64LE (encodeU64Vec v) (8 * i.val) = some (UInt64.ofNat (v i).val) := by
  have hbound : 8 * i.val + 8 ≤ (encodeU64Vec v).data.size := by
    change 8 * i.val + 8 ≤ (encodeU64Vec v).size
    rw [encodeU64Vec_size]; omega
  unfold readU64LE
  rw [dite_eq_left hbound]
  dsimp only
  congr 1
  have hbyte : ∀ k (hk : k < 8),
      (encodeU64Vec v).data[8 * i.val + k]'(by omega) =
      (((UInt64.ofNat (v i).val) >>> UInt64.ofNat (8 * k)) &&& 0xFF).toUInt8 := fun k hk => by
    simp only [encodeU64Vec, Array.getElem_ofFn]
    have hdiv : (8 * i.val + k) / 8 = i.val := by omega
    have hmod : (8 * i.val + k) % 8 = k := by omega
    have hfin : (⟨(8 * i.val + k) / 8, Nat.div_lt_of_lt_mul (by omega)⟩ : Fin N) = i :=
      Fin.ext hdiv
    rw [hfin, hmod]
  have h0 : (encodeU64Vec v).data[8 * i.val]'(by omega) =
      (((UInt64.ofNat (v i).val) >>> UInt64.ofNat (8 * 0)) &&& 0xFF).toUInt8 := by
    simpa only [Nat.add_zero] using hbyte 0 (by decide)
  rw [h0, hbyte 1 (by decide), hbyte 2 (by decide), hbyte 3 (by decide),
    hbyte 4 (by decide), hbyte 5 (by decide), hbyte 6 (by decide), hbyte 7 (by decide)]
  exact u64_byte_reconstruct (UInt64.ofNat (v i).val)

theorem encodeU64Vec_injective {N q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 64) :
    Function.Injective (encodeU64Vec (N := N) (q := q)) := by
  intro a b h
  funext i
  have h1 := readU64LE_encodeU64Vec a i
  have h2 := readU64LE_encodeU64Vec b i
  rw [h] at h1
  have hu : UInt64.ofNat (a i).val = UInt64.ofNat (b i).val := Option.some.inj (h1.symm.trans h2)
  have hnat := congrArg UInt64.toNat hu
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt (a i)) hq),
    Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt (b i)) hq)] at hnat
  exact ZMod.val_injective q hnat

/-- Decode `8 * N` little-endian bytes into `Option (Fin N → ZMod q)` (checking `< q`). -/
def decodeU64Vec (N q : ℕ) (ba : ByteArray) : Option (Fin N → ZMod q) :=
  if ba.size = 8 * N then
    if (List.finRange N).all fun i =>
        match readU64LE ba (8 * i.val) with
        | some u => decide (u.toNat < q)
        | none => false then
      some fun i => ((readU64LE ba (8 * i.val)).getD 0).toNat
    else none
  else none

theorem decodeU64Vec_encodeU64Vec {N q : ℕ} [NeZero q] (hq : q ≤ 2 ^ 64) (v : Fin N → ZMod q) :
    decodeU64Vec N q (encodeU64Vec v) = some v := by
  unfold decodeU64Vec
  rw [ite_eq_left (encodeU64Vec_size v)]
  have hall : ((List.finRange N).all fun i =>
      match readU64LE (encodeU64Vec v) (8 * i.val) with
      | some u => decide (u.toNat < q)
      | none => false) = true := by
    rw [List.all_eq_true]
    intro i _
    rw [readU64LE_encodeU64Vec]
    simp only [decide_eq_true_eq, UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt (v i)) hq)]
    exact ZMod.val_lt (v i)
  rw [ite_eq_left hall]
  congr 1; funext i
  rw [readU64LE_encodeU64Vec]
  simp only [Option.getD_some, UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt (v i)) hq), ZMod.natCast_zmod_val]

/-! ## 2. Reusable ABI layout constructors -/

end PtxSym
