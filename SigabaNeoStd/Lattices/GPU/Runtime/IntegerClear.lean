import SigabaNeoStd.Lattices.GPU.Runtime.IntegerState

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

def zeros (v : Input) (i n : ℕ) (M : Mem) :=
  ∀ j < n, Word.At M 6 (8*(v.out i+j)) 8 0

theorem clearStart (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (v.zeroHead L i 0) := by
  have u := Regs.source (d.io t) r
  have ix := congrArg some (out_eq h hi)
  rw [Input.zeroHead,ite_eq_left (Nat.zero_le _)]
  refine through (path:=.block 6 [.load (L.outAddrs 0)] .stop) (d.code t) ?_
  exact path%[1,u.output,4,rfl,rfl,rfl,rfl,rfl,rfl,ix,kept% 20]

theorem clearStep (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j ≤ v.words) (old : zeros v i j M) :
    ∃ N, Through P t R (v.own i) M (v.zeroHead L i j) N (v.zeroHead L i (j+1)) ∧
      zeros v i (j+1) N := by
  let after := Word.put M 6 (8*(v.out i+j)) 8 0
  refine ⟨after,?_,?_⟩
  · have eq := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) (slot_eq h hi hj)
    have put := Storage.writeWord (d.io t) rfl (h.idx hi hj) (ownOut h hi hj) M eq (rfl : 0 = 0)
    have w := h.small.1
    have e := inc (show j+1 < B by omega)
    have test : IntOp.taken (AluOp.apply (.setp .le 64 false) [plus j 1,v.words]) =
        decide (j+1 ≤ v.words) := by
      rw [e,leWord (by omega) (by omega),taken_bit]
    rw [Input.zeroHead,ite_eq_left hj,Input.zeroHead]
    split
    · rename_i yes
      have take := congrArg some (test.trans (decide_eq_true yes))
      refine through (path:=.block 6 [.store after] (.branch true .stop)) (d.code t) ?_
      exact path%[3,put,2,take,rfl,rfl,congrArg some e,kept% 24]
    · rename_i no
      have take := congrArg some (test.trans (decide_eq_false no))
      refine through (path:=.block 6 [.store after] (.branch false .stop)) (d.code t) ?_
      exact path%[3,put,2,take,rfl,rfl,kept% 23]
  · intro k hk
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hk) with rfl|lt
    · exact Word.stored ..
    · exact Storage.preserve (old k lt) _ (by omega) _

theorem clear (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M R) :
    ∃ N, Through P t R (v.own i) M ((v.cycle L).body i) N (v.cleared L i) ∧ words v N i 0 := by
  obtain ⟨N,path,zero⟩ := loopMemory (P:=P) (t:=t) (R:=R) (W:=v.own i)
    (v.zeroHead L i) (zeros v i) (Nat.zero_le (v.words+1))
    (M:=M) (fun _ l => (Nat.not_lt_zero _ l).elim)
    (fun _ _ hj _ => clearStep h d hi (Nat.le_of_lt_succ hj))
  have done : v.zeroHead L i (v.words+1) = v.cleared L i := by simp [Input.zeroHead]
  rw [done] at path
  refine ⟨N,(clearStart h d hi r).chain path,zero 0 (Nat.succ_pos _),?_⟩
  intro j hj
  rw [Digits.digit,Nat.zero_div,Nat.zero_mod]
  exact zero (j+1) (Nat.succ_lt_succ hj)


end SigabaNeo.Lattices.GPU.Runtime.Integers
