import SigabaNeoStd.Lattices.GPU.Runtime.BasisSave
import SigabaNeoStd.Lattices.GPU.Runtime.BasisEval

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

structure Ready (v : Input) (P : Machine v.call.Id) (i : ℕ) (M : Mem) : Prop where
  source : Accesses P.init M (v.access i)
  saved : v.weighted = false → v.saved i (v.size i) M

def collecting (v : Input) (P : Machine v.call.Id) (i k : ℕ) (M : Mem) :=
  v.saved i k M ∧ Accesses P.init M (v.access i)

theorem convert (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (r : Accesses P.init M (v.access i)) :
    ∃ N, Through P t (v.access i) (v.own i) M (v.positioned L i) N (v.converted L i) ∧
      Ready v P i N := by
  by_cases no : v.weighted = false
  · have run : ∀ k < v.size i, ∀ A, collecting v P i k A →
        ∃ N, Through P t (v.access i) (v.own i) A (v.current L i k) N (v.current L i (k+1)) ∧
          collecting v P i (k+1) N := by
      rintro k hk A ⟨old,src⟩
      have path := (loadColumn (t:=t) (W:=v.own i) h d hi hk src).chain
        ((evalColumn h d hi no hk src old).chain ((subtractColumn h d hi hk).chain
          ((recoverColumn h d hi hk src).chain (saveDigit h d hi no hk))))
      have live : (v.current L i k).fault = false := by
        rw [Input.current,ite_eq_left hk];rfl
      exact ⟨_,path,Storage.save old h.length (h.digit64 hi hk),Storage.fresh path live src⟩
    obtain ⟨N,path,saved,access⟩ := loopMemory (P:=P) (t:=t) (R:=v.access i) (W:=v.own i)
      (v.current L i) (collecting v P i) (Nat.zero_le (v.size i)) (M:=M)
      ⟨Storage.saved_zero _ _ _ _,r⟩ (fun _ _ hk => run _ hk)
    have last : v.current L i (v.size i) = v.signedAt L i := by simp [Input.current]
    rw [last] at path
    exact ⟨N,(startExact h d hi no r).chain (path.chain (finishSign d no)),access,fun _ => saved⟩
  · exact ⟨M,startWeighted d (by simpa using no),r,fun e => (no e).elim⟩


end SigabaNeo.Lattices.GPU.Runtime.Basis
