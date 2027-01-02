import SigabaNeoStd.Lattices.GPU.Runtime.IntegerMultiply
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerDivide
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerHalf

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

theorem divideAll (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) (hj : j ≤ v.words)
    (w : Window v P i (v.numerator i k) (v.quot i (k+1)) j M) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.dividing i k L j) N (v.divided i k L) ∧
      Ready v P i N ∧ words v N i (v.quot i (k+1)) := by
  induction j generalizing M with
  | zero =>
    rw [Input.dividing,ite_eq_left rfl]
    exact ⟨M,fun s l => ⟨s,Segment.refl,l⟩,w.1,w.atLow⟩
  | succ j ih =>
    obtain ⟨N,tail,out⟩ := ih (Nat.le_of_succ_le hj) w.down
    exact ⟨N,(atQuotient h d hi hk hj w).chain ((divideWord h d hk w.1.source).chain
      ((storeQuotient h d hi hj).chain tail)),out⟩

theorem decodeLimbs (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (yes : v.decode = true) (u : Ready v P i M) (o : words v M i 0) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.converted L i) N (v.rounding i L) ∧
      Ready v P i N ∧ words v N i (v.quot i v.s.limbs) := by
  let ok := fun k M => Ready v P i M ∧ words v M i (v.quot i k)
  have init : ok 0 M := by
    refine ⟨u,?_⟩
    rw [Input.quot,((v.stream i).initial v.plaintext).1];exact o
  have step : ∀ k < v.s.limbs, ∀ A, ok k A →
      ∃ N, Through P t (v.access i) (v.own i) A (v.decoding i k L) N
        (v.decoding i (k+1) L) ∧ ok (k+1) N := by
    rintro k hk A ⟨ready,old⟩
    obtain ⟨B',mul,w⟩ := multiplyAll (t:=t) h d hi yes hk ready old
    obtain ⟨N,div,r,out⟩ := divideAll (t:=t) h d hi hk le_rfl w
    exact ⟨N,mul.chain (div.chain (nextLimb h d hk r.source)),r,out⟩
  obtain ⟨N,path,w⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
    (fun k => v.decoding i k L) ok (Nat.zero_le v.s.limbs) init (fun _ _ hk => step _ hk)
  have done : v.decoding i v.s.limbs L = v.rounding i L := by simp [Input.decoding]
  rw [done] at path
  exact ⟨N,(decodeStart h d hi yes u.source).chain path,w⟩


end SigabaNeo.Lattices.GPU.Runtime.Integers
