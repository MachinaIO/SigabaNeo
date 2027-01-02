import SigabaNeoStd.Lattices.GPU.Runtime.NttButterfly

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

def Input.commit (v : Input) (M : Mem) (p j i : ℕ) (side : Bool) :=
  v.put M p (v.pos j i side) (v.answer p j i side)

theorem writeFirst (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (hi : i < v.n/2) :
    Through P t R (v.pair p j i) M (v.firstStore L t p j i) (v.commit M p j i false)
      (v.computed L t p j i) := by
  have w := isFour h.shape.width_lt
  have idx := h.index hp (h.pair hj hi false)
  let after := v.commit M p j i false
  have own : ∀ l, v.cell p (v.pos j i false) l → v.pair p j i l := fun _ a => ⟨false,a⟩
  rcases h.shape.width with hw|hw
  · have take := congrArg some (w.trans (decide_eq_true hw))
    have put := storeAt (d.io t) (j:=2) idx hw (.inl rfl) own (.inl rfl) M (v.answer p j i false)
    refine through (path:=.branch true (.block 3 [.store after] (.branch true
      .stop))) (d.code t) ?_
    exact path%[take,2,put,rfl,rfl,rfl,kept% 39]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) (j:=3) idx hw (.inr rfl) own (.inl rfl) M (v.answer p j i false)
    refine through (path:=.branch false (.branch true (.block 3 [.store after]
      .stop))) (d.code t) ?_
    exact path%[take,rfl,2,put,rfl,rfl,kept% 39]

theorem writeSecond (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (hi : i < v.n/2) :
    Through P t R (v.pair p j i) M (v.secondStore L t p j i) (v.commit M p j i true)
      (point 520 (v.pairRegs L t p j i)) := by
  have w := isFour h.shape.width_lt
  have idx := h.index hp (h.pair hj hi true)
  let after := v.commit M p j i true
  have own : ∀ l, v.cell p (v.pos j i true) l → v.pair p j i l := fun _ a => ⟨true,a⟩
  rcases h.shape.width with hw|hw
  · have take := congrArg some (w.trans (decide_eq_true hw))
    have put := storeAt (d.io t) (j:=2) idx hw (.inl rfl) own (.inl rfl) M (v.answer p j i true)
    refine through (path:=.branch true (.block 3 [.store after] (.branch true
      .stop))) (d.code t) ?_
    exact path%[take,2,put,rfl,rfl,rfl,kept% 33]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have put := storeAt (d.io t) (j:=3) idx hw (.inr rfl) own (.inl rfl) M (v.answer p j i true)
    refine through (path:=.branch false (.branch true (.block 3 [.store after]
      .stop))) (d.code t) ?_
    exact path%[take,rfl,2,put,rfl,rfl,kept% 33]

theorem pairAgree (h : Valid v) (hj : j < v.n.log2) (hi : i < v.n/2)
    (target : v.holdsRow N p (v.levels p (j+1))) (M : Mem) :
    ∀ l, v.pair p j i l → v.commit (v.commit M p j i false) p j i true l = N l := by
  rintro l ⟨b,hl⟩
  cases b
  · have safe : ¬v.cell p (v.pos j i true) l := by
      intro w
      have e := (cell_unique (h.pair hj hi false) (h.pair hj hi true) hl w).2
      exact Bool.false_ne_true (Pairing.injective (h.split hj).pos e).2
    exact (Word.frame _ safe).symm.trans (write_agree target (h.pair hj hi false) M l hl)
  · exact write_agree target (h.pair hj hi true) _ l hl

theorem pairStep (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (r : Accesses P.init M (ro 1)) (row : v.holdsRow M p (v.levels p j))
    (target : v.holdsRow N p (v.levels p (j+1))) (hi : i < v.n/2) :
    Pass P t (v.pair p j i) M (v.pairHead L t p j i) N (v.pairHead L t p j (i+256)) := by
  refine report ?_ (pairAgree h hj hi target M)
  have args : Accesses P.init (v.commit M p j i false) (access (v.pair p j i)) :=
    (available (v:=v) r (v.pair p j i)).put (k:=6) (by decide) _ _ _
  refine (twiddle h d hp hj hi).chain ((operands h d hp hj hi r row).chain ?_)
  refine (preMultiply h d).chain ((sumDiff h d hj).chain ?_)
  refine (writeFirst h d hp hj hi).chain ((postMultiply h d hj args).chain ?_)
  exact (writeSecond h d hp hj hi).chain (pairNext h d hi)

theorem pairPass (h : Valid v) (d : Device v.call P L code true) (hp : p < v.rows)
    (hj : j < v.n.log2) (r : Accesses P.init M (ro 1)) (row : v.holdsRow M p (v.levels p j))
    (target : v.holdsRow N p (v.levels p (j+1))) :
    Pass P t (Stride.stripe (v.pair p j) (v.n/2) 256 t.2.val) M
      (v.resumeAt L t p j) N (v.gate L t p (j+1)) := by
  refine beforePass ((resumeGate h d hj.le).chain (pairEnter h d hj)) ?_
  refine Pass.after ?_ (arriveGate h d hj)
  refine repeatPass (disjointPairs h p hj) (v.pairHead L t p j) _
    (fun _ => pairStep h d hp hj r row target) ?_
  intro i hi
  rw [Input.pairHead,ite_eq_right (Nat.not_lt.mpr hi)]


end SigabaNeo.Lattices.GPU.Runtime.Ntt
