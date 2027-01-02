import SigabaNeoStd.Lattices.GPU.Runtime.IntegerLoop
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTraverse

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 17000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

theorem digit64 (h : Valid v) (i : ℕ) (hk : k < v.s.limbs) : v.digit i k < B :=
  ((v.stream i).digit_lt (k:=k) (h.q hk).1).trans_le (h.q hk).2

def Input.iterated (v : Input) (L : PtxHeapLayout v.arity 1) (i k j x : ℕ) :=
  if v.s.width = 4 then point 213 ([(101,j),(75,x)] ++ v.colRegs L i k)
  else point 506 ([(343,j+1),(342,x),(338,plus L.scratchAddr (scaled (v.scratch i j) 3)),
    (341,Mixed.slot L.paramsAddr v.origin j)] ++ v.colRegs L i k)

theorem iteration (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) (r : Accesses P.init M (v.access i)) (old : v.saved i k M)
    (hj : j < k) (hx : x < v.q k) :
    Through P t (v.access i) W M (v.inner L i k (j+1) x) M
      (v.iterated L i k j ((v.q j*x+v.digit i j)%v.q k)) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have lt := hj.trans hk
  have fit : j+1 < B := lt_of_le_of_lt hj (hk.trans h.shape.small.2.2.2.1)
  have ix := Mixed.lookup (b:=0) (i:=j) (j:=0) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) lt (by decide)
    ((h.index j lt).trans h.shape.small.2.2.2.1)
  have modulus := u.field args (h.index j lt) rfl
  have mem := fun {addr : ℕ} => Storage.load (addr:=addr) (d.io t) (fitsBuf hi lt) (R:=v.access i)
    (fun l w => .inr (ownBuf v i lt l w)) (old j hj)
  have value := congrArg some (Mixed.horner (h.q hk).1 (h.q hk).2 (h.q lt).1 (h.q lt).2
    (hx.trans_le (h.q hk).2) (digit64 h i lt))
  have step := congrArg some (dec fit)
  rw [Input.inner,ite_eq_right (Nat.succ_ne_zero _),Input.iterated,Input.colRegs]
  by_cases hw : v.s.width = 4
  · have idx := move ix (congrArg (fun z => offset (Mixed.slot L.paramsAddr v.origin z) 0)
      (dec fit))
    have read := mem (readPrevious v i j L.scratchAddr)
    simp only [hw,ite_true]
    refine through (path:=.block 103 [.load ((v.src j).index),.load (v.q j%B),.load (v.digit i j)]
      .stop) (d.code t) ?_
    exact path%[5,idx,2,modulus,10,read,83,rfl,rfl,step,value,kept% 34]
  · have read := mem (shifted L.scratchAddr (v.scratch i j))
    simp only [hw,ite_false]
    refine through (path:=.block 95 [.load ((v.src j).index),.load (v.q j%B),.load (v.digit i j)]
      .stop) (d.code t) ?_
    exact path%[ix,2,modulus,7,read,83,rfl,rfl,rfl,value,kept% 36]

theorem evalNext (d : Device v.call P L code) (fit : j+1 < B) :
    Through P t R W M (v.iterated L i k j x) M (v.inner L i k j x) := by
  rw [Input.iterated,Input.inner]
  by_cases hw : v.s.width = 4
  · have test := nonzero (show j < B by omega)
    by_cases e : j = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr e)))
      rw [ite_eq_left e,Input.evaluated,Input.colRegs]
      simp only [hw,ite_true]
      refine through (path:=.block 2 [] (.branch false .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 35]
    · have take := congrArg some (test.trans (decide_eq_true e))
      rw [ite_eq_right e,Input.colRegs]
      simp only [hw,ite_true]
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 36]
  · have test := Mixed.prevZero fit
    by_cases e : j = 0
    · have take := congrArg some (test.trans (decide_eq_true e))
      rw [ite_eq_left e,Input.evaluated,Input.colRegs]
      simp only [hw,ite_false]
      refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
      exact path%[4,take,rfl,rfl,kept% 35]
    · have step := congrArg some (dec fit)
      have take := congrArg some (test.trans (decide_eq_false e))
      have buf : plus (plus L.scratchAddr (scaled (v.scratch i j) 3)) (B-8) =
          plus L.scratchAddr (scaled (v.scratch i (j-1)) 3) := by
        cases j with
        | zero => exact (e rfl).elim
        | succ j => rw [records,records,Nat.add_sub_cancel,← Nat.add_assoc,Regs.prev]
      have loc : plus (Mixed.slot L.paramsAddr v.origin j) (B-24) =
          Mixed.slot L.paramsAddr v.origin (j-1) := by
        cases j with
        | zero => exact (e rfl).elim
        | succ j => exact Mixed.previousSlot L.paramsAddr v.origin j
      rw [ite_eq_right e,Input.colRegs]
      simp only [hw,ite_false]
      refine through (path:=.block 4 [] (.branch false (.branch true .stop))) (d.code t) ?_
      exact path%[4,take,rfl,rfl,rfl,step,rfl,congrArg some buf,congrArg some loc,kept% 34]

theorem evalColumn (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.s.limbs) (r : Accesses P.init M (v.access i)) (old : v.saved i k M) :
    Through P t (v.access i) W M (v.collected L i k) M
      (v.evaluated L i k ((v.stream i).value k%v.q k)) := by
  refine (startEval h d hk).chain ?_
  exact Mixed.evaluate (v.stream i) (n:=k) (v.inner L i k) (h.q hk).1
    (fun _ hj _ hx => (iteration h d hi hk r old hj hx).chain
      (evalNext d (lt_of_le_of_lt hj (hk.trans h.shape.small.2.2.2.1))))


end SigabaNeo.Lattices.GPU.Runtime.Integers
