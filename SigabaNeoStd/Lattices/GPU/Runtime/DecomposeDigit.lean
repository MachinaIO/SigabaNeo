import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeValue

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

open IntOp

theorem radix_lt (v : Input) : v.radixWord < B := Nat.mod_lt _ (by decide)

theorem radix_eq (_h : Valid v) (nz : v.radixWord ≠ 0) :
    v.radixWord = v.radix ∧ v.radix < B := by
  unfold Input.radixWord at *
  omega

theorem quotientZero (h : Valid v) (i d : ℕ) (z : v.radixWord = 0) :
    0 = v.remaining i d / v.radix := by
  have := (h.bounds i d).1
  have := h.radix
  unfold Input.radixWord at z
  exact (Nat.div_eq_of_lt (by omega)).symm

theorem quotient (h : Valid v) (i d : ℕ) (z : v.radixWord ≠ 0) :
    divWord (v.remaining i d) v.radixWord (inverse v.radixWord) =
      v.remaining i d / v.radix := by
  obtain ⟨e,b⟩ := radix_eq h z
  rw [e,div_eq (h.bounds i d).1 (by have := h.radix;omega) b]

theorem residue (h : Valid v) (i d : ℕ) :
    minus (v.remaining i d) (low (v.remaining i d / v.radix) v.radixWord) = v.rem i d := by
  have := (h.bounds i d).1
  by_cases e : v.radixWord = 0
  · rw [← quotientZero h i d e,low_eq,Nat.zero_mul,Nat.zero_mod,
      minus_eq _ _ (by omega),Input.rem,show v.remaining i d%v.radix = v.remaining i d - v.remaining i d/v.radix*v.radix from Nat.mod_eq_sub_div_mul,
      ← quotientZero h i d e,Nat.zero_mul]
    unfold base;omega
  have b := Nat.div_mul_le_self (v.remaining i d) v.radix
  rw [(radix_eq h e).1,low_eq,Nat.mod_eq_of_lt (b.trans_lt this),
    minus_eq _ _ (by omega),Input.rem,show v.remaining i d%v.radix = v.remaining i d - v.remaining i d/v.radix*v.radix from Nat.mod_eq_sub_div_mul]
  unfold base;omega

def tail (v : Input) (i d : ℕ) := minus v.radixWord (v.rem i d)
def inactive (v : Input) (i d : ℕ) :=
  either (AluOp.apply (.setp .eq 64 true) [v.balanced.toNat,0])
    (AluOp.apply (.setp .eq 64 true) [v.rem i d,0])
def testRound (q r c : ℕ) :=
  either (AluOp.apply (.setp .gt 64 false) [r,c])
    (both (AluOp.apply (.setp .eq 64 false) [mask q 1,1])
      (AluOp.apply (.setp .eq 64 true) [r,c]))

theorem inactive_eq (h : Valid v) (i d : ℕ) :
    taken (inactive v i d) = !(v.balanced && decide (v.rem i d ≠ 0)) := by
  rw [inactive,eq64 (bool_lt _) (by decide),eq64 (h.rem i d) (by decide),either_eq,taken_bit]
  cases v.balanced <;> by_cases u : v.rem i d = 0 <;> simp [u]

theorem testRound_eq (q : ℕ) (hr : x < B) (hc : k < B) :
    testRound q x k = bit (decide (k < x) || (decide (q%2 = 1) && decide (x = k))) := by
  have odd : AluOp.apply (.setp .eq 64 false) [mask q 1,1] = bit (decide (q%2 = 1)) := by
    rw [show mask q 1 = q%2 from mask_eq _ (by decide : 1 ≤ 64)]
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
      Nat.mod_eq_of_lt (show q%2 < B by omega),Nat.mod_eq_of_lt (by decide : 1 < B),
      beq_iff_eq,Int.ofNat_inj,decide_eq_true_eq,bit]
  rw [testRound,odd,gtU_eq hr hc,eq64 hr hc,both_eq,either_eq]

theorem tail_eq (h : Valid v) (i d : ℕ) (nz : v.radix < B) :
    tail v i d = v.radix-v.rem i d := by
  have := h.rem i d
  have b : v.rem i d < v.radix := Nat.mod_lt _ (by have := h.radix;omega)
  rw [tail,Input.radixWord,Nat.min_eq_left nz.le,Nat.mod_eq_of_lt nz,
    minus_eq _ _ (by omega)]
  unfold base;omega

theorem test_eq (h : Valid v) (i d : ℕ)
    (a : (v.balanced && decide (v.rem i d ≠ 0)) = true) :
    testRound (v.remaining i d/v.radix) (v.rem i d) (tail v i d) = bit (v.flip i d) := by
  rw [testRound_eq _ (h.rem i d) (show tail v i d < B from Mod64.minus_lt ..)]
  by_cases e : v.radix < B
  · rw [tail_eq h _ _ e,Input.flip,Input.up]
    simp only [← Input.rem.eq_def,a,Bool.true_and]
  have z : v.radixWord = 0 := by unfold Input.radixWord;omega
  have skip : v.flip i d = false := Bool.eq_false_iff.mpr fun b => e (h.flip b).1
  simp only [Bool.and_eq_true,decide_eq_true_eq] at a
  have lim := (h.bounds i d).2 a.1
  have le : v.rem i d ≤ v.remaining i d := Nat.mod_le ..
  have r := h.rem i d
  have big : ¬tail v i d < v.rem i d := by
    rw [tail,z,minus_eq _ _ (by unfold base;omega)]
    unfold base;omega
  rw [skip,← quotientZero h i d z,decide_eq_false big]
  rfl

theorem skip_eq (v : Input) (i d : ℕ)
    (a : (v.balanced && decide (v.rem i d ≠ 0)) = false) :
    0 = bit (v.flip i d) := by
  simp only [Input.flip,Input.up,← Input.rem.eq_def,a,Bool.false_and];rfl

theorem digitMagnitude (h : Valid v) (i d : ℕ) :
    IntOp.choose (tail v i d) (v.rem i d) (bit (v.flip i d)) = v.mag i d := by
  rw [choose_eq,Input.mag];split
  · exact tail_eq h _ _ (h.flip ‹_›).1
  · rfl

theorem digitSign (v : Input) (i d : ℕ) :
    AluOp.apply (.xor 1) [bit (v.negative i),bit (v.flip i d)] = bit (v.minus i d) := by
  rw [Input.minus];cases v.negative i <;> cases v.flip i d <;> rfl

theorem advance (h : Valid v) (i d : ℕ) :
    plus (v.remaining i d/v.radix) (IntOp.choose 1 0 (bit (v.flip i d))) =
      v.remaining i (d+1) := by
  have c : IntOp.choose 1 0 (bit (v.flip i d)) = (v.flip i d).toNat := by
    cases v.flip i d <;> rfl
  rw [c,plus_eq]
  exact Nat.mod_eq_of_lt (h.bounds i (d+1)).1

end SigabaNeo.Lattices.GPU.Runtime.Decompose
