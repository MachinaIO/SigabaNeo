import SigabaNeoStd.GPU.PTX.Block.Prefix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-!
# Words of a quotient after setting one bit, and the index arithmetic of the compiled site
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

variable {q i j : ℕ}

theorem word_or (x y : ℕ) : Fixed.word (x ||| y) j = Fixed.word x j ||| Fixed.word y j := by
  unfold Fixed.word
  rw [← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,← Nat.shiftRight_eq_div_pow,
    Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem word_pow (i j : ℕ) : Fixed.word (2^i) j = if j = i/32 then 2^(i%32) else 0 := by
  unfold Fixed.word
  split
  next e =>
    subst e
    rw [Nat.pow_div (by omega) (by decide),show i-32*(i/32) = i%32 by omega]
    exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  next ne =>
    by_cases h : 32*j ≤ i
    · rw [Nat.pow_div h (by decide),show i-32*j = 32+(i-32*j-32) by omega,pow_add]
      exact Nat.mul_mod_right _ _
    · rw [Nat.div_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)),Nat.zero_mod]

/-- No lower bit is present, so adding the bit cannot carry. -/
theorem add_eq_or (hq : q % 2^(i+1) = 0) : q+2^i = q ||| 2^i := by
  obtain ⟨m,rfl⟩ := Nat.dvd_of_mod_eq_zero hq
  exact Nat.two_pow_add_eq_or_of_lt (Nat.pow_lt_pow_right (by decide) (by omega)) m

theorem word_add (hq : q % 2^(i+1) = 0) (j : ℕ) :
    Fixed.word (q+2^i) j = Fixed.word q j ||| if j = i/32 then 2^(i%32) else 0 := by
  rw [add_eq_or hq,word_or,word_pow]

/-- The updated word. -/
theorem word_set (hq : q % 2^(i+1) = 0) :
    Fixed.word (q+2^i) (i/32) = Fixed.word q (i/32) ||| 2^(i%32) := by
  rw [word_add hq,ite_eq_left rfl]

/-- Every other word keeps its value. -/
theorem word_keep (hq : q % 2^(i+1) = 0) (ne : j ≠ i/32) :
    Fixed.word (q+2^i) j = Fixed.word q j := by
  rw [word_add hq,ite_eq_right ne,Nat.or_zero]

theorem low (i : ℕ) : (AluOp.and 32).apply [i,31] = i%32 := by
  change (i &&& 31) % 2^32 = _
  rw [show 31 = 2^5-1 from rfl,Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem mask (i : ℕ) : (AluOp.shl 32).apply [1,i%32] = 2^(i%32) := by
  change (1 <<< Nat.min (i%32%2^32) 32) % 2^32 = _
  have lt : i%32 < 32 := Nat.mod_lt _ (by decide)
  rw [Nat.mod_eq_of_lt (show i%32 < 2^32 by omega),show Nat.min (i%32) 32 = i%32 from
    Nat.min_eq_left lt.le,Nat.one_shiftLeft]
  exact Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) lt)

private theorem signed (hi : i < 256) : Lachesis.toInt 32 i = i := by
  unfold Lachesis.toInt
  rw [Nat.mod_eq_of_lt (show i < 2^32 by omega),ite_eq_left (by omega)]

theorem sign (hi : i < 256) : (AluOp.shr 32 true).apply [i,31] = 0 := by
  change Lachesis.ofInt 32 (Lachesis.toInt 32 i / 2^Nat.min (31%2^32) 32) = 0
  rw [signed hi,show Nat.min (31%2^32) 32 = 31 from rfl]
  unfold Lachesis.ofInt
  omega

theorem slot (hi : i < 256) : (AluOp.shr 32 true).apply [i,5] = i/32 := by
  change Lachesis.ofInt 32 (Lachesis.toInt 32 i / 2^Nat.min (5%2^32) 32) = i/32
  rw [signed hi,show Nat.min (5%2^32) 32 = 5 from rfl]
  unfold Lachesis.ofInt
  omega

theorem merge (hq : q % 2^(i+1) = 0) :
    (AluOp.or 32).apply [Fixed.word q (i/32),2^(i%32)] = Fixed.word (q+2^i) (i/32) := by
  change (Fixed.word q (i/32) ||| 2^(i%32)) % 2^32 = _
  rw [← word_set hq]
  exact Nat.mod_eq_of_lt (Fixed.word_lt _ _)

/-- The scaled word index, a sign-extended 64-bit product. -/
theorem scale (hi : i < 256) : (AluOp.mulWide 32 true).apply [i/32,4] = 4*(i/32) := by
  have h : i/32 < 8 := by omega
  generalize i/32 = k at h
  interval_cases k <;> rfl

theorem positive (hi : i < 256) :
    (AluOp.setp .gt 32 true).apply [i,0] = if 0 < i then 1 else 0 := by
  change (if Cmp.gt.on 32 true i 0 then 1 else 0) = _
  have h : Lachesis.toInt 32 0 < Lachesis.toInt 32 i ↔ 0 < i := by
    rw [signed hi,signed (by decide)]
    omega
  simp only [Cmp.on,Cmp.test,ite_true,decide_eq_true_eq,h]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
