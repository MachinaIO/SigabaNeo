import SigabaNeoStd.Lattices.GPU.Runtime.NttStation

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

/-! There is no barrier between inverse scaling and the copy of the next
row. Join the two passes within each lane, using the separation of rows. -/
theorem nextLane (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hk : p+v.call.blocks < v.rows) (r : Accesses P.init M (ro 1))
    (row : v.holdsRow M p (v.last p)) (target : v.holdsRow N p (v.result p))
    (next : v.holdsRow N (p+v.call.blocks) (v.levels (p+v.call.blocks) 0)) :
    Pass P t (Stride.stripe (fun i => union (v.cell p i) (v.cell (p+v.call.blocks) i))
      v.n 256 t.2.val) M (v.resumeAt L t p v.n.log2) N (v.gate L t (p+v.call.blocks) 0) := by
  rw [← unionStripe]
  exact (finalLane h d hp r row target).pair (copyPass h d hk r next)
    (stripeFree v _ _ _ (Nat.ne_of_lt (Nat.lt_add_of_pos_right h.blocks)))

theorem nextStation (h : Valid v) (d : Device v.call P L code true)
    (st : Station P L c p v.n.log2) (lt : p+v.call.blocks < v.rows) :
    Station P L c (p+v.call.blocks) 0 := by
  obtain ⟨a,M,r,past,row,f,go,live⟩ := st
  obtain ⟨first,here⟩ := gateSync d go live
  have b := nextActive a lt
  let k := p+v.call.blocks
  let middle := v.paint M p (v.result p)
  have target := painted middle k (levelFits h k 0)
  have out : v.holdsRow (v.paint middle k (v.levels k 0)) p (v.result p) :=
    survive h (Nat.ne_of_lt (Nat.lt_add_of_pos_right h.blocks)) (painted M p (result_lt h p))
  refine ⟨b,_,purePaint h _ _ (purePaint h _ _ r),(past.step h a).keep h,target,
    Reached.prepend ?_ first r⟩
  refine finishBlock d (disjointRows v p k) (twoRows v p k) ?_ ?_
    (fun t => v.resumeAt L t p v.n.log2) here
    (fun _ => nextLane h d a.1 lt r row out target) (fun _ _ => gateWait d)
  · rintro l (hl|hl)
    · exact ⟨_,a,hl⟩
    · exact ⟨_,b,hl⟩
  · intro l free
    exact (outside h (fun hl => free (.inr hl))).trans (outside h (fun hl => free (.inl hl)))

def Finished (P : Machine v.call.Id) (c : v.BlockId) :=
  ∃ M, Before v c v.rows M ∧ Reached P c (initial P) M (fun _ => point 711 [])

theorem stop (h : Valid v) (d : Device v.call P L code true)
    (st : Station P L c p v.n.log2) (no : ¬p+v.call.blocks < v.rows) : Finished P c := by
  obtain ⟨a,M,r,past,row,f,go,live⟩ := st
  obtain ⟨first,here⟩ := gateSync d go live
  have target := painted M p (result_lt h p)
  refine ⟨v.paint M p (v.result p),fun k b _ => past.step h a k b (b.1.trans_le (Nat.le_of_not_lt no)),
    Reached.prepend ?_ first r⟩
  refine finishBlock d (disjointCells v p) (W:=v.row p) (fun _ => Iff.rfl)
    (fun _ hl => ⟨_,a,hl⟩) (fun _ free => outside h free)
    (fun t => v.resumeAt L t p v.n.log2) here ?_ ?_
  · intro i
    have pass := finalLane (t:=(c,i)) h d a.1 r row target
    rw [Input.nextRow,ite_eq_right no] at pass
    exact pass
  · intro t s live
    exact .inl (by rw [d.code];exact live.pc)

theorem rowsFrom {p : ℕ} (h : Valid v) (d : Device v.call P L code true)
    (st : Station P L c p 0) : Finished P c := by
  have last := allLevels h d st (Nat.le_refl _)
  by_cases lt : p+v.call.blocks < v.rows
  · exact rowsFrom h d (nextStation h d last lt)
  · exact stop h d last lt
termination_by v.rows-p
decreasing_by have := h.blocks;omega

theorem block (h : Valid v) (d : Device v.call P L code true) (c : v.BlockId) :
    Finished P c := rowsFrom h d (beginRows h d c)


end SigabaNeo.Lattices.GPU.Runtime.Ntt
