import SigabaNeoStd.Lattices.GPU.Runtime.MonomialArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Monomial
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7200000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! The exponent is reduced modulo the negacyclic period before the
grid-stride loop. Both signed formats use the same natural residue. -/
open Multiword

private theorem shift (b : ℕ) : plus (scaled (b+1) 3) (B-8) = scaled b 3 := by
  simp only [plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod]
  omega

theorem single (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init M R) (hb : b < v.words) (hx : x < v.s.period) :
    Through P t R W M (head v L t (b+1) x) M
      (head v L t b (step v.data 0 (v.s.period) b x)) := by
  have u := source (d.io t) r
  have pos := Nat.ne_of_gt (Nat.zero_lt_of_lt hb)
  have sm : b+1 < B := Nat.lt_of_le_of_lt hb h.words
  have lim : b+1 < v.data.count := by simpa [Input.data,pos] using hb
  have read := u.genericAt (v:=v.data) 0 rfl lim (j:=3) rfl (by decide)
  have q := h.shape.period
  have val := congrArg some
    (Multiword.reduce (a:=v.data) (start:=0) (b:=b) rfl hx q.1 q.2.le)
  simp only [zero_add,Wide.reduce,Nat.mod_eq_of_lt q.2] at val
  have count := dec sm
  have test : IntOp.taken (AluOp.apply (.setp .ne 64 true) [plus (b+1) (B-1),0]) =
      decide (b ≠ 0) := by rw [count,nonzero (show b < B by omega)]
  by_cases z : b = 0
  · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
    simp only [head,ite_eq_right (Nat.succ_ne_zero b),
      ite_eq_left z]
    refine through (path:=.block 77 [.load (v.data.get (b+1))] (.branch false
      .stop)) (d.code t) ?_
    exact path%[1,read,75,take,rfl,rfl,val,kept% 20]
  · have take := congrArg some (test.trans (decide_eq_true z))
    simp only [head,ite_eq_right (Nat.succ_ne_zero b),
      ite_eq_right z]
    refine through (path:=.block 77 [.load (v.data.get (b+1))] (.branch true
      .stop)) (d.code t) ?_
    exact path%[1,read,75,take,rfl,rfl,congrArg some count,congrArg some (shift b),val,kept% 20]

theorem sign (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init M R) (nw : v.words ≠ 0) :
    Through P t R W M (head v L t 0 (magnitude v.data 0 v.words%v.s.period))
      M (ready v L t) := by
  have u := source (d.io t) r
  have lim : 0 < v.data.count := by simp [Input.data]
  have read := u.genericAt (v:=v.data) 0 rfl lim (j:=3) rfl (by decide)
  have read := move read (show offset (L.inAddrs 0) 0 = IntOp.ptr (L.inAddrs 0) 0 3 by
    rw [offset_eq,Regs.ptr_eq,Nat.zero_mul])
  have test := zero64 (show v.data.get 0 < B from v.data.fits _)
  have q := h.shape.period
  have fac : v.k = residue v.data 0 v.words (v.s.period) := ite_eq_right nw
  simp only [head,ready,ite_true]
  by_cases z : v.data.get 0 = 0
  · have take := congrArg some (test.trans (decide_eq_true z))
    have val := congrArg some ((Multiword.positive z v.words (v.s.period)).trans fac.symm)
    refine through (path:=.block 2 [.load (v.data.get 0)] (.branch true .stop)) (d.code t) ?_
    exact path%[read,1,take,rfl,rfl,val,kept% 19]
  · have take := congrArg some (test.trans (decide_eq_false z))
    have val := congrArg some ((Multiword.negative z v.words q.1 q.2.le).trans fac.symm)
    rw [Nat.mod_eq_of_lt q.2] at val
    refine through (path:=.block 2 [.load (v.data.get 0)] (.branch false (.block 3 []
      (.branch true .stop)))) (d.code t) ?_
    exact path%[read,1,take,3,rfl,rfl,rfl,val,kept% 19]

theorem small (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init P.init R) (nw : v.words = 0) :
    Through P t R W P.init (point 109 (v.initial L t)) P.init (ready v L t) := by
  have u := source (d.io t) r
  have lim : 0 < v.data.count := Nat.zero_lt_succ _
  have read := u.readAt (v:=v.data) 0 rfl lim (j:=3) rfl (by decide)
  have read := move read (show offset (L.inAddrs 0) 0 = IntOp.ptr (L.inAddrs 0) 0 3 by
    rw [offset_eq,Regs.ptr_eq,Nat.zero_mul])
  have q := h.shape.period
  have b : v.data.get 0 < B := v.data.fits _
  have sg := sign_eq b
  have fac : v.k = signed (v.data.get 0) v.s.period := ite_eq_left nw
  by_cases neg : 2^63 ≤ v.data.get 0
  · have take := congrArg some (sg.trans (decide_eq_true neg))
    have val := congrArg some ((signed_neg b q.1 q.2.le neg).trans fac.symm)
    simp only [Reduction.norm,Nat.mod_eq_of_lt q.2] at val
    refine through (path:=.block 4 [.load (L.inAddrs 0),.load (v.data.get 0)] (.branch true
      (.block 10 [] .stop))) (d.code t) ?_
    exact path%[u.input 0,1,read,1,take,10,rfl,rfl,val,kept% 19]
  · have take := congrArg some (sg.trans (decide_eq_false neg))
    have val := congrArg some ((signed_pos b q.1 q.2.le neg).trans fac.symm)
    simp only [Reduction.norm,Nat.mod_eq_of_lt q.2] at val
    refine through (path:=.block 4 [.load (L.inAddrs 0),.load (v.data.get 0)] (.branch false
      (.block 6 [] (.branch true .stop)))) (d.code t) ?_
    exact path%[u.input 0,1,read,1,take,6,rfl,rfl,rfl,val,kept% 19]

theorem factor (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init P.init R) :
    Through P t R W P.init (selected v L t) P.init (ready v L t) := by
  rw [selected]
  split
  · exact small h d r ‹_›
  · rename_i nw
    refine (traverse (head:=head v L t) (a:=v.data) (start:=0) (n:=v.words) (h.shape.period).1
      (fun _ hb _ hx => single h d r hb hx) le_rfl (h.shape.period).1).chain ?_
    rw [begin_eq]
    exact sign h d r nw

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) :=
  (beginExponent h d r).chain ((factor h d r).chain (start h d))

end SigabaNeo.Lattices.GPU.Runtime.Monomial
