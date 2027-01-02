import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttOps
import SigabaNeoStd.GPU.PTX.Block.Leading
import SigabaNeoStd.GPU.PTX.Block.DoubleWordSum

/-! # The reduction interval selected from the runtime prime -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform

set_option maxRecDepth 16384
set_option maxHeartbeats 3600000


def lengthCode (p : ℕ) := AluOp.apply (.sub 32) [64,AluOp.apply (.clz 64) [p]]
def spaceCode (v : ℕ) :=
  choose (AluOp.apply (.sub 32) [128,AluOp.apply (.shl 32) [v,1]]) 0 (ltU 32 v 64)
def batchCode (k : ℕ) :=
  let x := AluOp.apply (.shl 64) [2^64-1,k]
  let y := AluOp.apply (.not 64) [x]
  let z := AluOp.apply (.setp .eq 32 true) [k,0]
  choose 63 (choose 0 y z) (AluOp.apply (.setp .gt 32 false) [k,5])

variable {p a b v k : ℕ}

theorem length_eq (hp : 0 < p) (lp : p < 2^64) : lengthCode p = p.size := by
  have lt := (Nat.log2_lt hp.ne').mpr lp
  have hi : p.size ≤ p.log2+1 := Nat.size_le.mpr Nat.lt_log2_self
  have lo : p.log2 < p.size := Nat.lt_size.mpr (Nat.log2_self_le hp.ne')
  rw [lengthCode,leading hp lp,wrap_sub _ _ (by omega)]
  omega

theorem space_eq (h : v ≤ 64) : spaceCode v = if v ≤ 63 then 128-2*v else 0 := by
  have e : AluOp.apply (.shl 32) [v,1] = 2*v := by
    change (v <<< 1)%2^32 = _
    rw [Nat.shiftLeft_eq]
    omega
  rw [spaceCode,e,wrap_sub _ _ (by omega),ltU_eq (by omega) (by decide),choose_eq]
  simp only [decide_eq_true_eq]
  split_ifs <;> omega

theorem batch_eq (h : k ≤ 128) :
    batchCode k = if 6 ≤ k then 63 else if k ≠ 0 then 2^k-1 else 0 := by
  have e : AluOp.apply (.setp .eq 32 true) [k,0] = bit (decide (k=0)) := by
    change bit (Cmp.eq.on 32 true k 0) = _
    congr 1
    rw [Bool.eq_iff_iff,signed32 (by omega) (by decide),decide_eq_true_eq]
  unfold batchCode
  dsimp only
  rw [gtU_eq (by omega) (by decide),choose_eq,e,choose_eq]
  simp only [decide_eq_true_eq]
  by_cases big : 6 ≤ k
  · rw [ite_eq_left big,ite_eq_left (show 5 < k from big)]
  interval_cases k <;> decide

theorem batch_select (hp : 0 < p) (lp : p < 2^64) :
    batchCode (spaceCode (lengthCode p)) = Dot.batch p := by
  rw [length_eq hp lp,space_eq (Nat.size_le.mpr lp),batch_eq (by split <;> omega)]
  rfl

theorem batch_le (p : ℕ) : Dot.batch p ≤ 63 := by
  unfold Dot.batch
  dsimp only
  generalize (if p.size ≤ 63 then 128-2*p.size else 0) = r
  by_cases h : 6 ≤ r
  · rw [ite_eq_left h]
  interval_cases r <;> decide

theorem add_swap (ha : a < 2^64) (hb : b < 2^64) (p : ℕ) :
    Dot.addMod64 a b p = Dot.addMod64 b a p := by
  simp only [Dot.addMod64,Nat.add_comm b a]
  split_ifs <;> omega

theorem sumSwap (ha : a < 2^64) (hb : b < 2^64) (hp : p < 2^64) :
    Ntt.sum64 b a p = Dot.addMod64 a b p := (Ntt.sum64_eq hb _ hp).trans (add_swap hb ha p)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
