import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionMagnitude
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSlice

/-!
# Value of the 352-bit register file after adding one signed term
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp

namespace Term

set_option exponentiation.threshold 400

variable {x s n i : ℕ} {y : ℤ}

open Accumulator (part addTerm)

theorem fold_eq (hy : Signed y) (s i : ℕ) :
    (fold y s i : ℤ) = if y < 0 then 2^32-1-part y s i else part y s i := by
  have h := slice_eq hy.small s i
  have h₀ : slice (lo |y|) (hi |y|) s (32*i) < 2^32 := by
    rw [Accumulator.part_eq hy.small] at h
    omega
  unfold fold
  rw [magnitude_lo hy,magnitude_hi hy,narrow,Cutoff.cvt_apply,mask_eq hy]
  generalize he : slice (lo |y|) (hi |y|) s (32*i) = a at h₀ h ⊢
  split
  · change (((a ^^^ (2^32-1)) % 2^32 : ℕ) : ℤ) = _
    rw [complement h₀]
    omega
  · change (((a ^^^ 0) % 2^32 : ℕ) : ℤ) = _
    rw [Nat.xor_zero,Nat.mod_eq_of_lt h₀]
    exact h

theorem fold_lt (hy : Signed y) (s i : ℕ) : fold y s i < 2^32 := by
  have h := fold_eq hy s i
  rw [Accumulator.part_eq hy.small] at h
  split at h <;> omega

theorem word_int (x i : ℕ) : (Fixed.word x i : ℤ) = x / (2:ℤ)^(32*i) % 2^32 := by
  unfold Fixed.word
  push_cast
  rfl

theorem step_eq (hy : Signed y) (x s i c : ℕ) (hc : (c:ℤ) = Accumulator.carry x y s i) :
    (step x y s i c : ℤ) = Accumulator.pair x y s i + Accumulator.carry x y s i := by
  have a := Accumulator.range x hy.small s i
  have b := fold_lt hy s i
  have d := Fixed.word_lt x i
  have e : step x y s i c = c + Fixed.word x i + fold y s i := by
    change ((c + Fixed.word x i % 2^32 % 2^64) % 2^64 +
      fold y s i % 2^32 % 2^64) % 2^64 = _
    omega
  rw [e,Int.natCast_add,Int.natCast_add,hc,word_int,fold_eq hy,Accumulator.pair]
  omega

theorem subtotal_eq (hy : Signed y) (x s i : ℕ) :
    (subtotal x y s i : ℤ) = Accumulator.pair x y s i + Accumulator.carry x y s i := by
  induction i with
  | zero =>
    rw [subtotal]
    apply step_eq hy
    rw [sign_eq hy,Accumulator.carry]
    split <;> rfl
  | succ i ih =>
    rw [subtotal]
    apply step_eq hy
    have a := Accumulator.range x hy.small s i
    rw [right,Cutoff.shr_apply (by omega) (by decide),Accumulator.carry]
    omega

theorem result_eq (hy : Signed y) (x s i : ℕ) :
    (result x y s i : ℤ) = (Accumulator.pair x y s i + Accumulator.carry x y s i) % 2^32 := by
  rw [result]
  split
  · subst i
    have h := subtotal_eq hy x s 9
    have a := Accumulator.range x hy.small s 9
    have b := fold_eq hy s 10
    have c := word_int x 10
    rw [narrow,Cutoff.cvt_apply,right,Cutoff.shr_apply (by omega) (by decide)]
    change (((fold y s 10 + (Fixed.word x 10 + subtotal x y s 9 / 2^32 % 2^32) %
      2^32) % 2^32 : ℕ) : ℤ) = (Accumulator.pair x y s 10 + Accumulator.carry x y s (9+1)) % 2^32
    rw [Accumulator.carry, Accumulator.pair]
    omega
  · rw [narrow,Cutoff.cvt_apply]
    have h := subtotal_eq hy x s i
    omega

theorem word_eq (hy : Signed y) (x s : ℕ) (hi : i < 11) :
    result x y s i = Fixed.word (addTerm x y s).toNat i := by
  apply Int.ofNat_inj.mp
  have e : 0 ≤ addTerm x y s := by rw [Accumulator.addTerm_eq _ hy.small];omega
  rw [result_eq hy,word_int,Int.toNat_of_nonneg e]
  exact (Accumulator.written_word _ _ _ hi).symm

end Term


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide
