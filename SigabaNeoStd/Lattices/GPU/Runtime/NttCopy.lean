import SigabaNeoStd.Lattices.GPU.Runtime.NttBus
import SigabaNeoStd.Lattices.GPU.Runtime.NttRow
import SigabaNeoStd.Lattices.GPU.Runtime.NttCopyLoop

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

theorem putAt (h : Valid v) (d : Device v.call P L code true)
    (hp : p < v.rows) (hi : i < v.n) (hw : v.s.width = 2^j) (small : j = 2 ∨ j = 3)
    (val : x = y) (M : Mem) :
    let after := v.put M p i y
    Written (v.cell p i) M after (Store (P.env t) after (.sp .global) (2^j)
      (IntOp.ptr (L.outAddrs 0) (plus i (p*v.n)) j) x) := by
  rw [placed h hp hi,val]
  exact storeAt (d.io t) (h.index hp hi) hw small (fun _ => id) (.inr rfl) M y

theorem copyStep (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (r : Accesses P.init M (ro 1)) (target : v.holdsRow N p (v.levels p 0)) (hi : i < v.n) :
    Pass P t (v.cell p i) M (v.copyHead L t p i) N (v.copyHead L t p (i+256)) := by
  refine report (Through.chain ?_ (copyNext h d hi)) (write_agree target hi M)
  have u := Regs.source (d.io t) (available (v:=v) r (v.cell p i))
  obtain ⟨mu,q⟩ := reload h (P:=P) (t:=t) u p
  have lim := h.modulus p
  have val : norm (v.s.atWord v.x (v.index p i)) (v.q p) = v.levels p 0 i :=
    norm_eq (h.shape.at_lt v.x _) lim.1 lim.2
  let after := v.put M p i (v.levels p 0 i)
  rw [Input.copyHead,ite_eq_left hi,copied]
  rcases h.shape.width with width|width
  · simp only [ite_eq_left width]
    have g := u.readAt (j:=2) (v:=v.s.matrix v.x) 0 rfl (h.index hp hi) width (by decide)
    have read := move g (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 2) (placed h hp hi))
    have put := putAt (j:=2) (t:=t) h d hp hi width (.inl rfl) val M
    refine through (path:=
      .block 18 [.load (L.outAddrs 0),.load (L.inAddrs 0),.load (v.s.atWord v.x (v.index p i)),.load ((Wide.mu (v.q p)).2),.load (v.q p%B),.store after]
      .stop) (d.code t) ?_
    exact path%[u.output,1,u.input 0,4,read,mu,1,q,6,put,rfl,rfl,kept% 31]
  · simp only [ite_eq_right (show v.s.width ≠ 4 by omega)]
    have g := u.readAt (j:=3) (v:=v.s.matrix v.x) 0 rfl (h.index hp hi) width (by decide)
    have read := move g (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 3) (placed h hp hi))
    have put := putAt (j:=3) (t:=t) h d hp hi width (.inr rfl) val M
    refine through (path:=
      .block 18 [.load (L.outAddrs 0),.load (L.inAddrs 0),.load ((Wide.mu (v.q p)).2),.load (v.s.atWord v.x (v.index p i)),.load (v.q p%B),.store after]
      .stop) (d.code t) ?_
    exact path%[u.output,1,u.input 0,4,mu,read,1,q,6,put,rfl,rfl,kept% 31]

theorem copyPass (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (r : Accesses P.init M (ro 1)) (target : v.holdsRow N p (v.levels p 0)) :
    Pass P t (Stride.stripe (v.cell p) v.n 256 t.2.val) M (v.nextRow L t p) N (v.gate L t p 0) := by
  refine beforePass ((selectRow h d hp r).chain (copyEnter h d)) ?_
  refine repeatPass (disjointCells v p) (v.copyHead L t p) _
    (fun _ => copyStep h d hp r target) ?_
  intro i hi
  rw [Input.copyHead,ite_eq_right (Nat.not_lt.mpr hi)]
  rfl


end SigabaNeo.Lattices.GPU.Runtime.Ntt
