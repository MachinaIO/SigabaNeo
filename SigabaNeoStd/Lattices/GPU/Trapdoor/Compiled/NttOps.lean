import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttArithmetic

/-! # Selecting the word size, handling overflow and comparing unsigned residues -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000


local notation "B" => (2^64 : ℕ)
local notation "L" => (2^32 : ℕ)

def top (p : ℕ) := AluOp.apply (.setp .lt 64 true) [p,0]
def use32 (p a : ℕ) := both (ltU 64 p (2^31)) (ltU 64 a L)
def sum64 (a b p : ℕ) :=
  let r := DoubleWord.plus a b
  let e := either (ltU 64 r a) (geU 64 r p)
  DoubleWord.minus r (choose p 0 e)

def sub64 (a b p : ℕ) :=
  DoubleWord.plus (choose p 0 (ltU 64 a b)) (DoubleWord.minus a b)

variable {a b p x sh : ℕ}

theorem top_eq (hp : p < B) : taken (top p) = decide (2^63 ≤ p) := by
  change taken (bit (Cmp.lt.on 64 true p 0)) = _
  rw [taken_bit,Bool.eq_iff_iff]
  simp only [Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,show toInt 64 0 = 0 by decide]
  rw [toInt,Nat.mod_eq_of_lt hp,show (64:ℕ)-1 = 63 by decide]
  split_ifs <;> omega

theorem use32_eq (hp : p < B) (ha : a < B) :
    taken (use32 p a) = decide (p < 2^31 ∧ a < L) := by
  rw [use32,ltU_eq hp (by decide),ltU_eq ha (by decide),both_eq,taken_bit,Bool.eq_iff_iff]
  simp

theorem sum64_eq (ha : a < B) (b : ℕ) (hp : p < B) :
    sum64 a b p = Dot.addMod64 a b p := by
  have r : (a+b)%B < B := Nat.mod_lt _ (by decide)
  dsimp only [sum64]
  rw [DoubleWord.plus_eq,ltU_eq r ha,geU_eq r hp,either_eq,choose_eq]
  simp only [Bool.or_eq_true,decide_eq_true_eq,Dot.addMod64,DoubleWord.base]
  split_ifs <;> rw [DoubleWord.minus_eq _ _ (by unfold DoubleWord.base; omega)]
  unfold DoubleWord.base
  omega

theorem sub64_eq (ha : a < B) (hb : b < B) (p : ℕ) :
    sub64 a b p = subMod64 a b p := by
  rw [sub64,DoubleWord.plus_eq,ltU_eq ha hb,choose_eq,DoubleWord.minus_eq _ _
    (by unfold DoubleWord.base; omega)]
  simp only [decide_eq_true_eq,subMod64,DoubleWord.base]

theorem sum64_lt (a b p : ℕ) : Dot.addMod64 a b p < B := by
  dsimp only [Dot.addMod64]
  split <;> exact Nat.mod_lt _ (by decide)

theorem sub64_lt (a b p : ℕ) : subMod64 a b p < B := Nat.mod_lt _ (by decide)

theorem full_times (hp : p < B) (ha : a < B) (hx : x < B) (hs : sh < B)
    (big : 2^63 ≤ p) : full a x sh p = times p a x sh := by
  rw [full_eq ha hx hs hp,times,ite_eq_left big]

theorem fast_times (hp : p < B) (hx : x < B) (hs : sh < B)
    (small : p < 2^31 ∧ a < L) : fast a x sh p = times p a x sh := by
  rw [fast_eq small.2 hx hs (by omega),times,ite_eq_right (by omega),ite_eq_left small]

theorem single_times (hp : p < B) (ha : a < B) (hs : sh < B) (x : ℕ)
    (big : ¬2^63 ≤ p) (small : ¬(p < 2^31 ∧ a < L)) :
    single 64 a x sh p = times p a x sh := by
  rw [single_eq ha hs hp,times,ite_eq_right big,ite_eq_right small]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
