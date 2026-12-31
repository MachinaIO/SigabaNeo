import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WideWords

/-!
# The quotient estimate, the final shift and the decrement over 32-bit words

The register-level operations of `WideWords` agree with the arithmetic of `WideDivision`
on zero-extended 32-bit words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {d k a b c e f r q x y : ℕ}

private theorem low_zero : low32 0 = 0 := by decide +kernel

private theorem sub_low (hx : x < 2^32) (hy : y < 2^32) :
    low32 (u x - u y) = u ((x + 2^32 - y) % 2^32) := by
  rw [low32, UInt64.toNat_sub, word_val hx, word_val hy]
  congr 1
  omega

private theorem add_low (hx : x < 2^32) (hy : y < 2^32) :
    low32 (u x + u y) = u ((x + y) % 2^32) := by
  rw [low32, UInt64.toNat_add, word_val hx, word_val hy]
  congr 1
  omega

private theorem subtractWord_zero (hx : x < 2^32) : subtractWord (u x) 0 = (u x, 1) := by
  simp [subtractWord, low_zero, drop_word hx]

private theorem subtractNext_zero (hx : x < 2^32) : subtractNext (u x) 0 1 = (u x, 1) := by
  simp [subtractNext, low_zero, drop_word hx]

private theorem subtractNext_carry (hx : x < 2^32) (hy : y < 2^32) :
    (subtractNext (u x) (u y) 1).2 = if y ≤ x then 1 else 0 := by
  simp [subtractNext, drop_word hx, drop_word hy, word_val hx, word_val hy]

/-- The third subtraction adds two, or one after a borrow of the second. -/
private theorem subtractNext_seed (ha : a < 2^32) (p : Prop) [Decidable p] :
    (subtractNext (u a) 4294967294 (if p then 1 else 0)).1 =
      u ((a + 2 - (if p then 0 else 1)) % 2^32) := by
  by_cases hp : p
  · have e : (a + 2^32 - 4294967294) % 2^32 = (a + 2 - 0) % 2^32 := by omega
    simp only [subtractNext, hp, ↓reduceIte, drop_word ha]
    rewrite [show low32 4294967294 + (1 - 1) = u 4294967294 by decide +kernel]
    exact (sub_low ha (by norm_num)).trans (congrArg u e)
  · have e : (a + 2^32 - 4294967295) % 2^32 = (a + 2 - 1) % 2^32 := by omega
    simp only [subtractNext, hp, ↓reduceIte, drop_word ha]
    rewrite [show low32 4294967294 + (1 - 0) = u 4294967295 by decide +kernel]
    exact (sub_low ha (by norm_num)).trans (congrArg u e)

/-- The compiled estimate is the saturated estimate of `WideDivision`. -/
theorem estimate_eq (h : valid d k) (ha : a < d) (hb : b < 2^32) (hc : c < 2^32) :
    estimate (u d) (u k) (u a) (u b) (u c) = u (guess d k a b) := by
  have hd : d < 2^32 := valid_lt h
  have hk : k < 2^32 := by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  have ha' : a < 2^32 := ha.trans hd
  have hp := mul_lt ha' hk
  have ht : a * k / 2^32 < 2^32 := by omega
  have hs : (a + 2 - (if d ≤ b then 0 else 1)) = (a + 2 - (if b < d then 1 else 0)) := by
    by_cases hbd : b < d
    · simp [hbd, Nat.not_le.mpr hbd]
    · simp [hbd, Nat.le_of_not_lt hbd]
  have hg := capped h ha hb
  simp only at hg
  rw [← hg]
  simp only [estimate, subtractWord_zero hc, subtractNext_carry hb hd,
    subtractNext_seed ha' (d ≤ b), hs, high_word ha' hk]
  rw [add_low ht (Nat.mod_lt _ (by decide)),
    word_val (Nat.mod_lt _ (by decide)), word_val ha', Nat.mod_mod, Nat.mod_eq_of_lt ha']
  split <;> rename_i hlt <;> split <;> rename_i h0 <;> rfl

/-- With both low divisor words zero the shift keeps its words and takes no correction. -/
theorem shift_eq (hf : f < 2^32) (he : e < 2^32) (hc : c < 2^32) (hr : r < 2^32) :
    shiftWords (u f) (u e) (u c) (u r) = (u f, u e, u c, u r, 1) := by
  have hz : subtractNext 0 0 1 = (0, 1) := subtractNext_zero (x := 0) (by decide)
  simp only [shiftWords, subtractWord_zero hf, subtractNext_zero he, subtractNext_zero hc,
    subtractNext_zero hr, hz]
  rfl

/-- Adding the all-ones word decrements a positive word. -/
theorem decrement_eq (hq : q < 2^32) (hp : 0 < q) : decrement (u q) = u (q - 1) := by
  have e : (q + 4294967295) % 2^32 = q - 1 := by omega
  exact (add_low (y := 4294967295) hq (by norm_num)).trans (congrArg u e)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.WideDivision
