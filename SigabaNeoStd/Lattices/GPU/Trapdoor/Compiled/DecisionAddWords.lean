import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPackRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWord

/-!
# The carry chain that adds two eight-word values and the rounding constant 256

Instructions 458 to 492 of decision_first_kernel add the words of two values from the least
significant word up, with a 64-bit accumulator per word. `addAcc x y k` is accumulator `k`,
`addNat x y k` is the natural number it holds, and the low half of each accumulator is the
matching word of `x + y + 256`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-- The accumulator of word `k`. Words 0 to 3 of the first addend are zero-extended by the
kernel, words 4 to 6 are read from registers that already hold 64-bit values. -/
def addAcc (x y : ℕ) : ℕ → UInt64
  | 0 => low32 (u (Fixed.word x 0)) + low32 (u (Fixed.word y 0)) + 256
  | k+1 => shrw 64 (addAcc x y k) 32 +
      (if k < 3 then low32 (u (Fixed.word x (k+1))) else u (Fixed.word x (k+1))) +
      low32 (u (Fixed.word y (k+1)))

/-- The top word: both top words plus the carry out of accumulator 6, in 32-bit arithmetic. -/
def addTop (x y : ℕ) : UInt64 :=
  low32 (u (Fixed.word y 7) + low32 (u (Fixed.word x 7) + low32 (shrw 64 (addAcc x y 6) 32)))

/-- The value of accumulator `k`: the sum of the low `k+1` words, shifted down by `k` words. -/
def addNat (x y k : ℕ) : ℕ := (x % 2^(32*(k+1)) + y % 2^(32*(k+1)) + 256) / 2^(32*k)

theorem add_split (P B x y c : ℕ) (hP : 0 < P) :
    (x+y+c)/P = (x%(P*B) + y%(P*B) + c)/P + B*(x/(P*B) + y/(P*B)) := by
  have e : x+y+c = (x%(P*B) + y%(P*B) + c) + P*(B*(x/(P*B) + y/(P*B))) := by
    have hx := Nat.mod_add_div x (P*B)
    have hy := Nat.mod_add_div y (P*B)
    generalize x%(P*B) = a at hx ⊢
    generalize x/(P*B) = q at hx ⊢
    generalize y%(P*B) = b at hy ⊢
    generalize y/(P*B) = r at hy ⊢
    subst hx hy
    ring
  rw [e,Nat.add_mul_div_left _ _ hP]

/-- Each accumulator is the carry of the previous one plus the next two words. -/
theorem addNat_succ (x y k : ℕ) :
    addNat x y (k+1) = addNat x y k / 2^32 + Fixed.word x (k+1) + Fixed.word y (k+1) := by
  have e₁ : 2^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  have e₂ : 2^(32*(k+1+1)) = 2^(32*k) * 2^32 * 2^32 := by rw [← pow_add,← pow_add]; rfl
  have hP : 0 < 2^(32*k) := by positivity
  unfold addNat Fixed.word
  rw [e₂,e₁]
  generalize 2^(32*k) = P at hP
  rw [← Nat.div_div_eq_div_mul,add_split P (2^32) _ _ 256 hP,
    Nat.add_mul_div_left _ _ (by decide),Nat.mod_mod_of_dvd x (Dvd.intro _ rfl),
    Nat.mod_mod_of_dvd y (Dvd.intro _ rfl),Nat.mod_mul_right_div_self,
    Nat.mod_mul_right_div_self]
  exact (Nat.add_assoc _ _ _).symm

theorem addAcc_nat (x y : ℕ) : ∀ k, (addAcc x y k).toNat = addNat x y k
  | 0 => by
    have hx := Fixed.word_lt x 0
    have hy := Fixed.word_lt y 0
    have e : addNat x y 0 = Fixed.word x 0 + Fixed.word y 0 + 256 := by
      simp [addNat,Fixed.word]
    rw [addAcc,UInt64.toNat_add,UInt64.toNat_add,word_low,word_low,e]
    change (_ % 2^64 + 256) % 2^64 = _
    omega
  | k+1 => by
    have hx := Fixed.word_lt x (k+1)
    have hy := Fixed.word_lt y (k+1)
    have hk := (addAcc x y k).toNat_lt
    have e : (if k < 3 then low32 (u (Fixed.word x (k+1))) else u (Fixed.word x (k+1))).toNat =
        Fixed.word x (k+1) := by
      split
      · exact word_low x (k+1)
      · exact word_nat x (k+1)
    rw [addAcc,UInt64.toNat_add,UInt64.toNat_add,e,word_low,shr_nat _ _ 32 rfl (by decide),
      addNat_succ,← addAcc_nat x y k]
    omega

/-- The low half of accumulator `k` is word `k` of the rounded sum. -/
theorem addNat_word (x y k : ℕ) : Fixed.word (x+y+256) k = addNat x y k % 2^32 := by
  have e : 2^(32*(k+1)) = 2^(32*k) * 2^32 := by rw [← pow_add]; rfl
  unfold addNat Fixed.word
  rw [e,add_split (2^(32*k)) (2^32) x y 256 (by positivity),Nat.add_mul_mod_self_left]

/-- Register 440 holds accumulator 6, whose low half is word 6 of the rounded sum. -/
theorem addAcc_low (x y : ℕ) :
    addAcc x y 6 &&& 4294967295 = u (Fixed.word (x+y+256) 6) := by
  apply UInt64.toNat_inj.mp
  rw [and_nat,addAcc_nat,word_nat,addNat_word]

/-- Register 444 holds word 7 of the rounded sum. -/
theorem addTop_eq (x y : ℕ) : addTop x y = u (Fixed.word (x+y+256) 7) := by
  have hx := Fixed.word_lt x 7
  have hy := Fixed.word_lt y 7
  have hk := (addAcc x y 6).toNat_lt
  have e : addNat x y 7 = addNat x y 6 / 2^32 + Fixed.word x 7 + Fixed.word y 7 :=
    addNat_succ x y 6
  apply UInt64.toNat_inj.mp
  rw [addTop,low32_toNat,UInt64.toNat_add,low32_toNat,UInt64.toNat_add,low32_toNat,
    shr_nat _ _ 32 rfl (by decide),word_nat,word_nat,word_nat,addNat_word,e,
    ← addAcc_nat]
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
