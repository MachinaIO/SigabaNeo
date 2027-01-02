import SigabaNeoStd.Lattices.GPU.Runtime.IntegerSave
import SigabaNeoStd.Lattices.GPU.Runtime.IntegerEval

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

def collecting (v : Input) (P : Machine v.call.Id) (i k : ℕ) (M : Mem) :=
  v.saved i k M ∧ Accesses P.init M (v.access i) ∧ words v M i 0

theorem convert (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (ok : v.pos i < v.s.degree) (r : Accesses P.init M (v.access i)) (out : words v M i 0) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.converting L i) N (v.converted L i) ∧
      collecting v P i v.s.limbs N := by
  have run : ∀ k < v.s.limbs, ∀ A, collecting v P i k A →
      ∃ N, Through P t (v.access i) (v.own i) A (v.current L i k) N (v.current L i (k+1)) ∧
        collecting v P i (k+1) N := by
    rintro k hk A ⟨old,src,zero⟩
    have path := (loadColumn (t:=t) (W:=v.own i) h d hi ok hk src).chain
      ((evalColumn h d hi hk src old).chain ((subtractColumn h d hk).chain
        ((recoverColumn h d hk src).chain (saveDigit h d hi hk))))
    have live : (v.current L i k).fault = false := by
      rw [Input.current,ite_eq_left hk];split <;> rfl
    exact ⟨_,path,Storage.save old (by decide) (digit64 h i hk),Storage.fresh path live src,
      keepWords v A i k zero⟩
  obtain ⟨N,path,done⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
    (v.current L i) (collecting v P i) (Nat.zero_le v.s.limbs) (M:=M)
    ⟨Storage.saved_zero _ _ _ _,r,out⟩ (fun _ _ hk => run _ hk)
  have last : v.current L i v.s.limbs = v.converted L i := by simp [Input.current]
  rw [last] at path
  exact ⟨N,(beginConvert h d).chain path,done⟩


end SigabaNeo.Lattices.GPU.Runtime.Integers
