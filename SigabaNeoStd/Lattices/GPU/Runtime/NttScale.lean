import SigabaNeoStd.Lattices.GPU.Runtime.NttCopy
import SigabaNeoStd.Lattices.GPU.Runtime.NttScaleLoop

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 11100000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

theorem scaleStep (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (r : Accesses P.init M (ro 1)) (row : v.holdsRow M p (v.last p))
    (target : v.holdsRow N p (v.result p)) (inv : v.inv = true) (hi : i < v.n) :
    Pass P t (v.cell p i) M (v.scaleHead L t p i) N (v.scaleHead L t p (i+256)) := by
  refine report (Through.chain ?_ (scaleNext h d hi)) (write_agree target hi M)
  have u := Regs.source (d.io t) (available (v:=v) r (v.cell p i))
  have q := h.modulus p
  have val : Wide.product (v.last p i) (v.scale p) (v.q p) = v.result p i := by
    simp only [Input.result,inv,↓reduceIte]
    exact Wide.product_eq ((levels_lt h p v.n.log2 i).trans_le q.2)
      (Nat.mod_lt _ (by decide)) q.1 q.2
  let after := v.put M p i (v.result p i)
  rw [Input.scaleHead,ite_eq_left hi,scaledCell]
  rcases h.shape.width with width|width
  · simp only [ite_eq_left width]
    have g := readOutput (j:=2) (t:=t) (R:=access (v.cell p i)) h d hp hi width row
      (fun _ => Or.inr) (.inr rfl)
    have read := move g (congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 2) (placed h hp hi))
    have put := putAt (j:=2) (t:=t) h d hp hi width (.inl rfl) val M
    refine through (path:=.block 81 [.load (L.outAddrs 0),.load (v.last p i),.store after]
      .stop) (d.code t) ?_
    exact path%[u.output,4,read,74,put,rfl,rfl,kept% 31]
  · simp only [ite_eq_right (show v.s.width ≠ 4 by omega)]
    have g := readOutput (j:=3) (t:=t) (R:=access (v.cell p i)) h d hp hi width row
      (fun _ => Or.inr) (.inr rfl)
    have read := move g (congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) (placed h hp hi))
    have put := putAt (j:=3) (t:=t) h d hp hi width (.inr rfl) val M
    refine through (path:=.block 81 [.load (L.outAddrs 0),.load (v.last p i),.store after]
      .stop) (d.code t) ?_
    exact path%[u.output,4,read,74,put,rfl,rfl,kept% 31]

theorem skipScale (d : Device v.call P L code true) (inv : v.inv = false) :
    Through P t R W M (v.scaleStart L t p) M (v.tailRow L t p) := by
  have take : some (taken (bit (decide (v.n ≤ t.2.val) || !v.inv))) = some true := by
    simp [taken_bit,inv]
  refine through (path:=.branch true .stop) (d.code t) ?_
  exact path%[take,rfl,rfl,kept% 30]

theorem scalePass (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (r : Accesses P.init M (ro 1)) (row : v.holdsRow M p (v.last p))
    (target : v.holdsRow N p (v.result p)) :
    Pass P t (Stride.stripe (v.cell p) v.n 256 t.2.val) M (v.scaleStart L t p) N
      (v.nextRow L t (p+v.call.blocks)) := by
  refine Pass.after ?_ (rowNext h d hp)
  cases inv : v.inv
  · refine beforePass (skipScale d inv) (idlePass ?_)
    rintro l ⟨i,hi,hl⟩
    exact Word.eq_on (row _ hi) (target _ hi) (by simp [Input.result,inv]) _ hl
  · refine beforePass (scaleEnter h d inv) ?_
    refine repeatPass (disjointCells v p) (v.scaleHead L t p) _
      (fun _ => scaleStep h d hp r row target inv) ?_
    intro i hi
    rw [Input.scaleHead,ite_eq_right (Nat.not_lt.mpr hi)]


end SigabaNeo.Lattices.GPU.Runtime.Ntt
