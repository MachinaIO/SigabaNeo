import SigabaNeoStd.GPU.PTX.Launch

/-! Word lemmas shared by the word-array kernels: output buffers, parity selection and the
three-instruction remainder for small moduli. -/
namespace SigabaNeo.Lattices.GPU
open PtxSym

/-- `N` little-endian words. -/
def ofWords (N : ℕ) (f : ℕ → UInt64) : ByteArray :=
  ⟨Array.ofFn fun o : Fin (8 * N) =>
    ((f (o.val / 8) >>> UInt64.ofNat (8 * (o.val % 8))) &&& 0xFF).toUInt8⟩

theorem ofWords_size (N : ℕ) (f : ℕ → UInt64) : (ofWords N f).size = 8 * N := by
  simp [ofWords, ByteArray.size]

theorem ofWords_get (N : ℕ) (f : ℕ → UInt64) (o : ℕ) (ho : o < (ofWords N f).data.size) :
    (ofWords N f).data[o] = ((f (o / 8) >>> UInt64.ofNat (8 * (o % 8))) &&& 0xFF).toUInt8 := by
  simp only [ofWords, Array.getElem_ofFn]

theorem ofWords_eq {N q : ℕ} {f : ℕ → UInt64} (y : Fin N → ZMod q)
    (h : ∀ i : Fin N, f i.val = UInt64.ofNat (y i).val) : ofWords N f = encodeU64Vec y := by
  refine congrArg ByteArray.mk (congrArg Array.ofFn (funext fun o => ?_))
  rw [h ⟨o.val / 8, Nat.div_lt_of_lt_mul (by omega)⟩]

theorem wordAt_encode {N q : ℕ} (v : Fin N → ZMod q) (i : Fin N) :
    wordAt (encodeU64Vec v) i.val = UInt64.ofNat (v i).val := by
  unfold wordAt
  rw [readU64LE_encodeU64Vec]
  rfl

/-- The even or the odd entry. -/
def pick (k : ℕ) (x y : UInt64) : UInt64 := if k % 2 = 1 then y else x

/-- Any run of `e` bits from bit `s`. -/
theorem and_field (z : ℕ) {s e : ℕ} (h : s + e < 64) :
    UInt64.ofNat z &&& UInt64.ofNat (2 ^ s * (2 ^ e - 1)) = UInt64.ofNat (2 ^ s * (z / 2 ^ s % 2 ^ e)) := by
  have h1 : 2 ^ s * (2 ^ e - 1) < 2 ^ 64 := by
    have h2 : 2 ^ s * (2 ^ e - 1) ≤ 2 ^ s * 2 ^ e := Nat.mul_le_mul_left _ (Nat.sub_le _ _)
    have h3 : 2 ^ (s + e) < 2 ^ 64 := Nat.pow_lt_pow_right (by decide) h
    rw [Nat.pow_add] at h3
    omega
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_and, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt h1]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_mod_two_pow, Nat.testBit_two_pow_mul, Nat.testBit_two_pow_sub_one,
    Nat.testBit_div_two_pow]
  by_cases h2 : s ≤ i <;> by_cases h3 : i - s < e <;> simp [h2, h3]

theorem and_low (z : ℕ) {e : ℕ} (h : e < 64) : UInt64.ofNat z &&& UInt64.ofNat (2 ^ e - 1) = UInt64.ofNat (z % 2 ^ e) := by
  simpa using and_field z (s := 0) (by omega : 0 + e < 64)

theorem odd_ofNat (k : ℕ) :
    UInt64.ofNat k &&& UInt64.ofNat 1 = UInt64.ofNat (k % 2) :=
  and_low k (e := 1) (by decide)

theorem pick_flag (k : ℕ) (x y : UInt64) :
    (if (if UInt64.ofNat k &&& UInt64.ofNat 1 = UInt64.ofNat 1 then (1 : UInt64) else 0) = 0 then x else y) =
      pick k x y := by
  rw [odd_ofNat]
  unfold pick
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl

/-- A quotient by `m` from the reciprocal `r = ⌈K / m⌉`. -/
theorem recip_div {m r x K : ℕ} (hm : 0 < m) (hK : 0 < K) (hl : K ≤ r * m) (he : x * (r * m - K) < K) :
    x * r / K = x / m := by
  obtain ⟨e, hrm⟩ := Nat.exists_eq_add_of_le hl
  rw [hrm, Nat.add_sub_cancel_left] at he
  have key : x * r * m = x * K + x * e := by rw [Nat.mul_assoc, hrm, Nat.mul_add]
  apply le_antisymm
  · rw [Nat.le_div_iff_mul_le hm]
    refine Nat.le_of_lt_succ (Nat.lt_of_mul_lt_mul_right (a := K) ?_)
    have h1 : x * r / K * K * m ≤ x * r * m := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    rw [key] at h1
    calc x * r / K * m * K = x * r / K * K * m := by ring
      _ ≤ x * K + x * e := h1
      _ < (x + 1) * K := by rw [Nat.add_mul]; omega
  · rw [Nat.le_div_iff_mul_le hK]
    refine Nat.le_of_mul_le_mul_right ?_ hm
    calc x / m * K * m = x / m * m * K := by ring
      _ ≤ x * K := Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
      _ ≤ x * r * m := by rw [key]; omega

/-- `x % m`, computed from `r = ⌈2 ^ 64 / m⌉`. -/
def remSmall (m r x : UInt64) : UInt64 := x - hi64 x r * m

theorem remSmall_eq {m r x : ℕ} (hm : 0 < m) (hx : x < 2 ^ 64) (hr : r < 2 ^ 64)
    (hl : 2 ^ 64 ≤ r * m) (he : x * (r * m - 2 ^ 64) < 2 ^ 64) :
    remSmall (UInt64.ofNat m) (UInt64.ofNat r) (UInt64.ofNat x) = UInt64.ofNat (x % m) := by
  have hq : x * r / 2 ^ 64 = x / m := recip_div hm (by decide) hl he
  apply UInt64.toNat_inj.mp
  have hmul : hi64 (UInt64.ofNat x) (UInt64.ofNat r) * UInt64.ofNat m = UInt64.ofNat (x / m * m) := by
    unfold hi64
    rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hr, hq, ← UInt64.ofNat_mul]
  have hle := Nat.div_mul_le_self x m
  rw [remSmall, hmul, ← UInt64.ofNat_sub hle]
  congr 2
  have := Nat.div_add_mod x m
  rw [Nat.mul_comm] at this
  omega

theorem shr_ofNat {k s : ℕ} (hk : k < 2 ^ 64) (hs : s < 64) :
    shrw 64 (UInt64.ofNat k) (UInt64.ofNat s) = UInt64.ofNat (k / 2 ^ s) := by
  unfold shrw
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod, Nat.mod_eq_of_lt hk,
    Nat.mod_eq_of_lt (show s < 2 ^ 64 by omega), Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega),
    show Nat.min s 64 = s from Nat.min_eq_left (by omega), Nat.shiftRight_eq_div_pow]

theorem shl_ofNat {k s : ℕ} (hs : s < 64) (hk : k * 2 ^ s < 2 ^ 64) :
    shl64 (UInt64.ofNat k) (UInt64.ofNat s) = UInt64.ofNat (k * 2 ^ s) := by
  have h : k ≤ k * 2 ^ s := Nat.le_mul_of_pos_right k (by positivity)
  unfold shl64
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_mod_of_dvd _ (by decide), Nat.mod_eq_of_lt (show k < 2 ^ 64 by omega),
    Nat.mod_eq_of_lt (show s < 2 ^ 32 by omega),
    show Nat.min s 64 = s from Nat.min_eq_left (by omega), Nat.shiftLeft_eq, Nat.mod_eq_of_lt hk]

theorem low_word (x : ℕ) : UInt64.ofNat x &&& UInt64.ofNat 4294967295 =
    UInt64.ofNat (x % 2 ^ 32) :=
  and_low x (e := 32) (by decide)

/-- The guarded difference `max a b - b`. -/
theorem max_sub {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    (if (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat then UInt64.ofNat b else UInt64.ofNat a) - UInt64.ofNat b =
      UInt64.ofNat (a - b) := by
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
  split_ifs with h
  · rw [show a - b = 0 by omega, UInt64.sub_self]; rfl
  · rw [← UInt64.ofNat_sub (by omega)]

theorem even_flag (k : ℕ) (x y : UInt64) :
    (if (if UInt64.ofNat k &&& UInt64.ofNat 1 = UInt64.ofNat 0 then (1 : UInt64) else 0) = 0 then y else x) =
      pick k x y := by
  rw [odd_ofNat]
  unfold pick
  rcases Nat.mod_two_eq_zero_or_one k with h | h <;> rw [h] <;> rfl

/-- Disjoint bits add. -/
theorem or_low {a b e : ℕ} (hb : b < 2 ^ e) : UInt64.ofNat (2 ^ e * a) ||| UInt64.ofNat b = UInt64.ofNat (2 ^ e * a + b) := by
  rw [← UInt64.ofNat_or, Nat.two_pow_add_eq_or_of_lt hb]

/-- Adding `2 ^ 64 - b` subtracts `b`. -/
theorem add_neg {a b : ℕ} (hb : b ≤ a) (h : b ≤ 2 ^ 64) :
    UInt64.ofNat a + UInt64.ofNat (2 ^ 64 - b) = UInt64.ofNat (a - b) := by
  apply UInt64.toNat_inj.mp
  rw [← UInt64.ofNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat', show a + (2 ^ 64 - b) = a - b + 2 ^ 64 by omega, Nat.add_mod_right]

theorem sub_wrap {a b : ℕ} (hb : b ≤ 2 ^ 64) : UInt64.ofNat a - UInt64.ofNat b = UInt64.ofNat (a + 2 ^ 64 - b) := by
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_sub, UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat']
  omega

theorem lt_word {a b : ℕ} (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) (x y : UInt64) :
    (if (if (UInt64.ofNat a).toNat < (UInt64.ofNat b).toNat then (1 : UInt64) else 0) = 0 then x else y) = if a < b then y else x := by
  simp only [ofNat_lt_iff ha hb]
  split_ifs <;> first | rfl | contradiction

end SigabaNeo.Lattices.GPU
