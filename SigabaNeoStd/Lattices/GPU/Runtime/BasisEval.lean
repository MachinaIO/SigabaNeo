import SigabaNeoStd.Lattices.GPU.Runtime.BasisLoad

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 18000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

theorem iteration (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (no : v.weighted = false) (hk : k < v.size i) (r : Accesses P.init M (v.access i))
    (old : v.saved i k M) (hj : j < k) (hx : x < v.q i k) :
    Through P t (v.access i) W M (v.inner L i k (j+1) x) M
      (v.iterated L i k j ((v.q i j*x+v.digit i j)%v.q i k)) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have lt := hj.trans hk
  have fit : j+1 < B := lt_of_le_of_lt hj (hk.trans (h.size64 hi))
  have modulus := u.field args (h.atIndex hi lt) rfl
  have value := congrArg some (Mixed.horner (h.q hi hk).1 (h.q hi hk).2
    (h.q hi lt).1 (h.q hi lt).2 (hx.trans_le (h.q hi hk).2) (h.digit64 hi lt))
  have step := congrArg some (dec fit)
  rw [Input.inner,ite_eq_right (Nat.succ_ne_zero _),Input.iterated,Input.colRegs,Input.digitRegs]
  by_cases hw : v.s.width = 4
  · have idx := decIndex h u hi lt
    have data := decLoad h d t hi no old hk.le hj
    simp only [hw,ite_true]
    refine through (path:=
      .block 103 [.load ((v.atSource i j).index),.load (v.q i j%B),.load (v.digit i j)]
      .stop) (d.code t) ?_
    exact path%[5,idx,2,modulus,10,data,83,rfl,rfl,step,value,kept% 42]
  · have idx := sourceLoad (l:=0) h u hi lt (by decide)
    have data := savedLoad h d t hi no old hk.le hj
    simp only [hw,ite_false]
    refine through (path:=
      .block 97 [.load ((v.atSource i j).index),.load (v.q i j%B),.load (v.digit i j)]
      .stop) (d.code t) ?_
    exact path%[2,idx,2,modulus,7,data,83,rfl,rfl,rfl,value,kept% 46]

theorem evalNext (d : Device v.call P L code) (fit : j+1 < B) :
    Through P t R W M (v.iterated L i k j x) M (v.inner L i k j x) := by
  rw [Input.iterated,Input.inner]
  by_cases hw : v.s.width = 4
  · have test := nonzero (show j < B by omega)
    by_cases e : j = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr e)))
      rw [ite_eq_left e,Input.evaluated,Input.colRegs,Input.digitRegs]
      simp only [hw,ite_true]
      refine through (path:=.block 1 [] (.branch false .stop)) (d.code t) ?_
      exact path%[1,take,rfl,rfl,kept% 43]
    · have take := congrArg some (test.trans (decide_eq_true e))
      rw [ite_eq_right e,Input.colRegs,Input.digitRegs]
      simp only [hw,ite_true]
      refine through (path:=.block 1 [] (.branch true .stop)) (d.code t) ?_
      exact path%[1,take,rfl,rfl,kept% 44]
  · have test := Mixed.prevNonzero fit
    by_cases e : j = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr e)))
      rw [ite_eq_left e,Input.evaluated,Input.colRegs,Input.digitRegs]
      simp only [hw,ite_false]
      refine through (path:=.block 4 [] (.branch false .stop)) (d.code t) ?_
      exact path%[4,take,rfl,rfl,kept% 44]
    · have step := congrArg some (dec fit)
      have take := congrArg some (test.trans (decide_eq_true e))
      have buf : plus (v.slotAt L i j) (neg64 (scaled v.length 3)) =
          v.slotAt L i (j-1) := by
        cases j with
        | zero => exact (e rfl).elim
        | succ j => exact prevBuf v L i j
      have loc : plus (Mixed.slot L.paramsAddr (v.origin i) j) (B-24) =
          Mixed.slot L.paramsAddr (v.origin i) (j-1) := by
        cases j with
        | zero => exact (e rfl).elim
        | succ j => exact Mixed.previousSlot L.paramsAddr (v.origin i) j
      rw [ite_eq_right e,Input.colRegs,Input.digitRegs]
      simp only [hw,ite_false]
      refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
      exact path%[4,take,rfl,rfl,step,rfl,congrArg some buf,congrArg some loc,kept% 43]

theorem evalColumn (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (no : v.weighted = false) (hk : k < v.size i) (r : Accesses P.init M (v.access i))
    (old : v.saved i k M) :
    Through P t (v.access i) W M (v.collected L i k) M
      (v.evaluated L i k ((v.stream i).value k%v.q i k)) := by
  refine (startEval h d hi hk).chain ?_
  exact Mixed.evaluate (v.stream i) (n:=k) (v.inner L i k) (h.q hi hk).1
    (fun _ hj _ hx => (iteration h d hi no hk r old hj hx).chain
      (evalNext d (lt_of_le_of_lt hj (hk.trans (h.size64 hi)))))


end SigabaNeo.Lattices.GPU.Runtime.Basis
