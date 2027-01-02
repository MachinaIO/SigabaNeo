import SigabaNeoStd.Lattices.GPU.Runtime.NttPrefix
import SigabaNeoStd.Lattices.GPU.Runtime.NttSync
import SigabaNeoStd.Lattices.GPU.Runtime.NttBoot
import SigabaNeoStd.Lattices.GPU.Runtime.NttStage
import SigabaNeoStd.Lattices.GPU.Runtime.NttScale

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! At a barrier the current row is known exactly. Its earlier rows
retain their final values, and the input parameters are intact. -/
def Station (P : Machine v.call.Id) (L : PtxHeapLayout 1 1) (c : v.BlockId) (p j : ℕ) :=
  v.Active c p ∧ ∃ M, Accesses P.init M (ro 1) ∧ Before v c p M ∧
    v.holdsRow M p (v.levels p j) ∧
    Reached P c (initial P) M (fun t => v.gate L t p j)

theorem levelFits (h : Valid v) (p j i : ℕ) : v.levels p j i < 2^(8*v.s.width) :=
  (levels_lt h p j i).trans_le (h.q p).2

theorem beginRows (h : Valid v) (d : Device v.call P L code true) (c : v.BlockId) :
    Station P L c c.val 0 := by
  have a := v.firstRow c
  have r : Accesses P.init P.init (ro 1) := ⟨fun _ => id,fun _ _ => rfl⟩
  have target := painted P.init c.val (levelFits h c.val 0)
  refine ⟨a,_,purePaint h _ _ r,?_,target,?_⟩
  · intro k b lt
    have := Nat.mod_le k v.call.blocks
    rw [b.2] at this;omega
  refine finishBlock (X:=initial P) (W:=v.row c.val) d (disjointCells v c.val) (fun _ => Iff.rfl)
    (fun _ hl => ⟨_,a,hl⟩) (fun _ free => outside h free)
    (fun t => v.call.start t true) (fun _ => d.regs _) ?_ (fun _ _ => gateWait d)
  intro i
  exact beforePass (boot h d r) (copyPass h d a.1 r target)

theorem advanceLevel (h : Valid v) (d : Device v.call P L code true)
    (hj : j < v.n.log2) (st : Station P L c p j) : Station P L c p (j+1) := by
  obtain ⟨a,M,r,past,row,f,go,live⟩ := st
  obtain ⟨first,here⟩ := gateSync d go live
  have target := painted M p (levelFits h p (j+1))
  refine ⟨a,_,purePaint h _ _ r,past.keep h,target,Reached.prepend ?_ first r⟩
  refine finishBlock d (disjointPairs h p hj) (coversPairs h p hj)
    (fun _ hl => ⟨_,a,hl⟩) (fun _ free => outside h free)
    (fun t => v.resumeAt L t p j) here ?_ (fun _ _ => gateWait d)
  exact fun _ => pairPass h d a.1 hj r row target

theorem allLevels (h : Valid v) (d : Device v.call P L code true)
    (st : Station P L c p 0) (hj : j ≤ v.n.log2) : Station P L c p j := by
  induction j with
  | zero => exact st
  | succ j ih => exact advanceLevel h d hj (ih (Nat.le_of_succ_le hj))

theorem finalLane (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (r : Accesses P.init M (ro 1)) (row : v.holdsRow M p (v.last p))
    (target : v.holdsRow N p (v.result p)) :
    Pass P t (Stride.stripe (v.cell p) v.n 256 t.2.val) M
      (v.resumeAt L t p v.n.log2) N (v.nextRow L t (p+v.call.blocks)) := by
  have start := resumeGate (t:=t) (M:=M) (p:=p) (R:=ro 1) (W:=blank) h d
    (Nat.le_refl v.n.log2)
  rw [Input.inPhase,ite_eq_right (Nat.lt_irrefl _)] at start
  exact beforePass start (scalePass h d hp r row target)


end SigabaNeo.Lattices.GPU.Runtime.Ntt
