import SigabaNeoStd.Lattices.GPU.Runtime.IntegerExpand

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

theorem reconstruct (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k ≤ v.s.limbs) (r : Ready v P i M) (o : words v M i x) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.down L i k) N (v.exitRow L i) ∧
      words v N i ((v.stream i).fold k x) := by
  induction k generalizing x M with
  | zero =>
    rw [Mixed.Series.fold_zero,Input.down,ite_eq_left rfl]
    exact ⟨M,fun s l => ⟨s,Segment.refl,l⟩,o⟩
  | succ k ih =>
    let y := v.q k*x+v.digit i k
    obtain ⟨A,path,w⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
      (v.growing L i k x) (Window v P i y x) (Nat.zero_le v.words)
      (lowEnd r o y) (fun _ _ hj _ hw => expandStep h d hi hk hj hw)
    have last : v.growing L i k x v.words = v.grown L i k := by simp [Input.growing]
    rw [last] at path
    obtain ⟨N,tail,result⟩ := ih (Nat.le_of_succ_le hk) w.1 w.atHigh
    rw [Mixed.Series.fold_step]
    exact ⟨N,(expandDigit h d hi hk r x).chain (path.chain ((expandNext h d hk).chain tail)),
      result⟩

theorem expand (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (no : v.decode = false) (r : Ready v P i M) (o : words v M i 0) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.converted L i) N (v.exitRow L i) ∧
      words v N i ((v.stream i).value v.s.limbs) := by
  obtain ⟨N,path,out⟩ := reconstruct (t:=t) h d hi le_rfl r o
  rw [Mixed.Series.fold_top] at out
  exact ⟨N,(expandStart h d hi no r.source).chain path,out⟩


end SigabaNeo.Lattices.GPU.Runtime.Integers
