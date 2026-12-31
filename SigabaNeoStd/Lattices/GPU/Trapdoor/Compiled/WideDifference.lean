import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideWords

/-!
# Products, difference and add-back of a quotient digit

The carry chains of `WideWords` are evaluated on zero-extended 32-bit words. The partial
products of a digit are the two words of `q * d`, the subtraction leaves the difference
words of `WideRemainder`, and one add-back moves them from the digit `q` to `q - 1`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

variable {a b c d q x y k : ℕ}

private theorem zero_word : (0 : UInt64) = u 0 := rfl

private theorem bit_word (P : Prop) [Decidable P] :
    (if P then (1 : UInt64) else 0) = u (if P then 1 else 0) := by
  split <;> rfl

private theorem sub_low {r : UInt64} (hx : x < 2 ^ 32) (hr : r.toNat = y) (hy : y ≤ 2 ^ 32) :
    low32 (u x - r) = u ((x + 2 ^ 32 - y) % 2 ^ 32) := by
  rw [low32, UInt64.toNat_sub, word_val hx, hr]
  congr 1
  omega

private theorem sub_word (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    subtractWord (u x) (u y) =
      (u ((x + 2 ^ 32 - y) % 2 ^ 32), u (if y ≤ x then 1 else 0)) := by
  rw [subtractWord, drop_word hx, drop_word hy, word_val hx, word_val hy, bit_word,
    sub_low hx (word_val hy) hy.le]

private theorem sub_next (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hk : k ≤ 1) :
    subtractNext (u x) (u y) (u k) =
      (u ((x + 2 ^ 32 - (y + (1 - k))) % 2 ^ 32), u (if y + (1 - k) ≤ x then 1 else 0)) := by
  have hr : (u y + (1 - u k)).toNat = y + (1 - k) := by
    have h1 : (1 - u k : UInt64).toNat = 1 - k := by
      obtain rfl | rfl : k = 0 ∨ k = 1 := by omega
      · rfl
      · rfl
    rw [UInt64.toNat_add, h1, word_val hy]
    omega
  simp only [subtractNext, drop_word hx, drop_word hy, word_val hx, hr, bit_word]
  rw [sub_low hx hr (by omega)]

private theorem add_word (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    addWord (u x) (u y) = (u ((x + y) % 2 ^ 32), u (if 2 ^ 32 ≤ x + y then 1 else 0)) := by
  have hr : (u x + u y).toNat = x + y := by
    rw [UInt64.toNat_add, word_val hx, word_val hy]
    omega
  simp only [addWord, drop_word hx, drop_word hy, hr, bit_word]
  rw [low32, hr]

private theorem add_next (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) (hk : k ≤ 1) :
    addNext (u x) (u y) (u k) =
      (u ((x + y + k) % 2 ^ 32), u (if 2 ^ 32 ≤ x + y + k then 1 else 0)) := by
  have hk' : (u k).toNat = k := word_val (by omega)
  have hr : (u x + (u y + u k)).toNat = x + y + k := by
    rw [UInt64.toNat_add, UInt64.toNat_add, word_val hx, word_val hy, hk']
    omega
  simp only [addNext, drop_word hx, drop_word hy, hr, bit_word]
  rw [low32, hr]

private theorem carry_out (P : Prop) [Decidable P] :
    (addNext 0 0 (u (if P then 1 else 0))).1 = u (if P then 1 else 0) := by
  rw [zero_word, add_next (by decide) (by decide) (by split <;> omega)]
  split <;> rfl

/-- The partial products of a digit are the two words of `q * d` above a zero word. -/
theorem products_eq (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) :
    products (u q) (u d) = (0, u (q * d % 2 ^ 32), u (q * d / 2 ^ 32)) := by
  have hp := mul_lt hq hd
  have hL : q * d % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hH : q * d / 2 ^ 32 < 2 ^ 32 := by omega
  have z : (0 : ℕ) < 2 ^ 32 := by decide
  have e0 : low32 (u q * 0) = u 0 := by rw [UInt64.mul_zero]; rfl
  have e1 : high32 (u q) 0 = u 0 := by
    rw [zero_word, high_word hq z, Nat.mul_zero, Nat.zero_div]
  have e2 : addWord (u 0) 0 = (u 0, u 0) := by rw [zero_word, add_word z z]; rfl
  have e3 : addNext (u 0) 0 (u 0) = (u 0, u 0) := by
    rw [zero_word, add_next z z (by omega)]; rfl
  have e4 : addWord (u (q * d % 2 ^ 32)) (u 0) = (u (q * d % 2 ^ 32), u 0) := by
    have h : ¬ 2 ^ 32 ≤ q * d % 2 ^ 32 := by omega
    simp only [add_word hL z, Nat.add_zero, Nat.mod_eq_of_lt hL, h, ↓reduceIte]
  have e5 : addNext (u (q * d / 2 ^ 32)) 0 (u 0) = (u (q * d / 2 ^ 32), u 0) := by
    have h : ¬ 2 ^ 32 ≤ q * d / 2 ^ 32 := by omega
    simp only [zero_word, add_next hH z (Nat.zero_le 1), Nat.add_zero, Nat.mod_eq_of_lt hH, h,
      ↓reduceIte]
  simp only [products, e0, e1, e2, e3, mul_word hq hd, high_word hq hd, e4, e5]
  rfl

/-- Subtracting the partial products leaves the difference words of the digit. -/
theorem difference_eq (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hc : c < 2 ^ 32)
    (hq : q < 2 ^ 32) (hd : d < 2 ^ 32) :
    difference (u a) (u b) (u c) 0 (u (q * d % 2 ^ 32)) (u (q * d / 2 ^ 32)) =
      words (a * 2 ^ 32 + b) d q c := by
  obtain ⟨h1, h2, h3⟩ := sub_words ha hb hq hd
  have hp := mul_lt hq hd
  have hL : q * d % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hH : q * d / 2 ^ 32 < 2 ^ 32 := by omega
  rw [words, h1, h2, h3]
  generalize q * d % 2 ^ 32 = L at hL ⊢
  generalize q * d / 2 ^ 32 = H at hH ⊢
  have e1 : subtractWord (u c) 0 = (u c, u 1) := by
    simp only [zero_word, sub_word hc (show 0 < 2 ^ 32 by decide), Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_eq_of_lt hc, Nat.zero_le, ↓reduceIte]
  have e2 : subtractNext (u b) (u L) (u 1) =
      (u ((b + 2 ^ 32 - L) % 2 ^ 32), u (if b < L then 0 else 1)) := by
    rw [sub_next hb hL (le_refl 1)]
    rcases Nat.lt_or_ge b L with h | h
    · have h' : ¬ L ≤ b := by omega
      simp only [h, h', ↓reduceIte, Nat.sub_self, Nat.add_zero]
    · have h' : L ≤ b := h
      have h'' : ¬ b < L := by omega
      simp only [h', h'', ↓reduceIte, Nat.sub_self, Nat.add_zero]
  have e3 : subtractNext (u a) (u H) (u (if b < L then 0 else 1)) =
      (u ((a + 2 ^ 32 - (H + (if b < L then 1 else 0))) % 2 ^ 32),
        u (if H + (if b < L then 1 else 0) ≤ a then 1 else 0)) := by
    rw [sub_next ha hH (by split <;> omega)]
    rcases Nat.lt_or_ge b L with h | h
    · simp only [h, ↓reduceIte, Nat.sub_zero]
    · simp only [Nat.not_lt.2 h, ↓reduceIte, Nat.sub_self]
  simp only [difference, e1, e2, e3, carry_out]

/-- One add-back moves the difference words from the digit `q` to `q - 1`. -/
theorem restore_eq (hx : x < 2 ^ 64) (hd : d < 2 ^ 32) (hq : q < 2 ^ 32) (hc : c < 2 ^ 32)
    (h : x < q * d) :
    restore (u d) (u c) (u (lo x d q)) (u (hi x d q)) = words x d (q - 1) c := by
  obtain ⟨h1, h2, h3⟩ := add_back hx hd hq h
  have hl : lo x d q < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hh : hi x d q < 2 ^ 32 := Nat.mod_lt _ (by decide)
  rw [words, ← h1, ← h2, ← h3]
  generalize lo x d q = l at hl ⊢
  generalize hi x d q = t at hh ⊢
  have e1 : addWord (u c) 0 = (u c, u 0) := by
    have h : ¬ 2 ^ 32 ≤ c := by omega
    simp only [zero_word, add_word hc (show 0 < 2 ^ 32 by decide), Nat.add_zero,
      Nat.mod_eq_of_lt hc, h, ↓reduceIte]
  have e2 : addNext (u l) (u d) (u 0) =
      (u ((l + d) % 2 ^ 32), u (if 2 ^ 32 ≤ l + d then 1 else 0)) := by
    rw [add_next hl hd (by omega), Nat.add_zero]
  have e3 : addNext (u t) 0 (u (if 2 ^ 32 ≤ l + d then 1 else 0)) =
      (u ((t + (if 2 ^ 32 ≤ l + d then 1 else 0)) % 2 ^ 32),
        u (if 2 ^ 32 ≤ t + (if 2 ^ 32 ≤ l + d then 1 else 0) then 1 else 0)) := by
    rw [zero_word, add_next hh (by decide) (by split <;> omega), Nat.add_zero]
  simp only [restore, e1, e2, e3, carry_out]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
