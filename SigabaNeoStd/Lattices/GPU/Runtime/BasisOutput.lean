import SigabaNeoStd.Lattices.GPU.Runtime.BasisTarget

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6300000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

/-! Advancing a target preserves all scratch digits. Earlier output
limbs stay valid and each target has a unique originating job. -/
def WrittenBelow (v : Input) (P : Machine v.call.Id) (i k : ℕ) (M : Mem) :=
  Ready v P i M ∧ ∀ j < k,
    Word.At M 6 (v.width*v.dst i j) v.width ((v.call.output v.value).get (v.dst i j))

theorem Ready.update (r : Ready v P i M) (k : ℕ) : Ready v P i (v.update i k M) := by
  refine ⟨r.source.put (k:=6) rfl _ _ _,fun no j hj => (r.saved no j hj).agree ?_⟩
  rintro l ⟨_,_,rfl⟩
  refine Word.frame _ ?_
  rintro ⟨_,_,e⟩
  cases e

theorem writtenNext (h : Valid v) (hk : k < v.limbs) (r : WrittenBelow v P i k M) :
    WrittenBelow v P i (k+1) (v.update i k M) := by
  refine ⟨r.1.update k,?_⟩
  intro j hj
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|less
  · have e : v.value (v.dst i j) = v.result i j := by
      rw [Input.value,(h.owner_at i hk).1,(h.owner_at i hk).2]
    change Word.At _ 6 _ _ (v.value (v.dst i j)%2^(8*v.width))
    rw [e];exact Word.stored ..
  · refine (r.2 j less).agree (fun l hit => Word.frame l ?_)
    intro hit'
    have eq : v.dst i j = v.dst i k := bytes.unique hit hit'
    have ne := (h.owner_at i (less.trans hk)).2
    rw [eq,(h.owner_at i hk).2] at ne
    omega

theorem outputs (h : Valid v) (r : WrittenBelow v P i v.limbs M) :
    Storage.Outputs v.call v.owner v.value i M := by
  intro u _ eq
  have b : v.col u < v.limbs := Nat.mod_lt _ h.limbs
  have out := r.2 _ b
  rw [← eq,h.dst_at] at out
  exact out

theorem saveTarget (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (r : WrittenBelow v P i k M) :
    Through P t (v.access i) (v.own i) M (v.resultAt L i k) (v.update i k M)
      (v.turn L i (k+1)) :=
  (addressOut h d hi hk).chain ((store h d hi hk r.1.source).chain (nextTarget h d hk))


end SigabaNeo.Lattices.GPU.Runtime.Basis
