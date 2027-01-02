import SigabaNeoStd.Lattices.GPU.Runtime.LiftArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Lift
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

open Multiword

theorem single (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (hb : b < v.words) (hx : x < v.s.q i) :
    Through P t R W M (head v L i (b+1) x) M
      (head v L i b (step v.data (v.start i) (v.s.q i) b x)) := by
  have u := source (d.io t) r
  have sm : b+1 < B := Nat.lt_of_le_of_lt hb h.words
  have read := u.readAt (v:=v.data) 0 rfl (h.range hi hb) (j:=3) rfl (by decide)
  have q := h.shape.q i
  have val := congrArg some
    (Multiword.reduce (a:=v.data) (start:=v.start i) (b:=b) rfl hx q.1 q.2)
  have count := dec sm
  have test : IntOp.taken (AluOp.apply (.setp .ne 64 true) [plus (b+1) (B-1),0]) =
      decide (b ≠ 0) := by rw [count,nonzero (show b < B by omega)]
  rcases h.shape.width with w|w
  · have back := congrArg some (show plus (ptr v L i (b+1)) (B-8) = ptr v L i b by
      rw [ptr,ptr,← Nat.add_assoc,prev])
    by_cases z : b = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
      simp only [head,ite_eq_left w,ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_left z]
      refine through (path:=.block 76 [.load (v.data.get (v.start i+(b+1)))] (.branch false
        .stop)) (d.code t) ?_
      exact path%[read,75,take,rfl,rfl,val,kept% 18]
    · have take := congrArg some (test.trans (decide_eq_true z))
      simp only [head,ite_eq_left w,ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_right z]
      refine through (path:=.block 76 [.load (v.data.get (v.start i+(b+1)))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[read,75,take,rfl,rfl,congrArg some count,back,val,kept% 18]
  · have addr := congrArg (fun k => IntOp.ptr (L.inAddrs 0) k 3) (address_eq h hi hb)
    have read := move read addr
    by_cases z : b = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
      simp only [head,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_left z]
      refine through (path:=.block 78 [.load (v.data.get (v.start i+(b+1)))] (.branch false
        .stop)) (d.code t) ?_
      exact path%[3,read,74,take,rfl,rfl,val,kept% 18]
    · have take := congrArg some (test.trans (decide_eq_true z))
      simp only [head,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_right z]
      refine through (path:=.block 78 [.load (v.data.get (v.start i+(b+1)))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[3,read,74,take,rfl,rfl,congrArg some count,val,kept% 18]

theorem applySign (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (nw : v.words ≠ 0) :
    Through P t R W M (head v L i 0 (magnitude v.data (v.start i) v.words%v.s.q i))
      M (ready v L i) := by
  have u := source (d.io t) r
  have lim : v.start i < v.data.count := by simpa using h.range hi (Nat.zero_le _)
  have read := u.readAt (v:=v.data) 0 rfl lim (j:=3) rfl (by decide)
  have test := zero64 (show v.data.get (v.start i) < B from v.data.fits _)
  have q := h.shape.q i
  have fac : v.scalar i = residue v.data (v.start i) v.words (v.s.q i) := ite_eq_right nw
  rcases h.shape.width with w|w
  · simp only [head,ready,ite_eq_left w,ite_true]
    by_cases z : v.data.get (v.start i) = 0
    · have take := congrArg some (test.trans (decide_eq_true z))
      have val := congrArg some ((Multiword.positive z v.words (v.s.q i)).trans fac.symm)
      refine through (path:=.block 4 [.load (v.data.get (v.start i))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[2,read,1,take,rfl,rfl,val,kept% 13]
    · have take := congrArg some (test.trans (decide_eq_false z))
      have val := congrArg some ((Multiword.negative z v.words q.1 q.2).trans fac.symm)
      refine through (path:=.block 4 [.load (v.data.get (v.start i))] (.branch false (.block 3 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[2,read,1,take,3,rfl,rfl,rfl,val,kept% 13]
  · simp only [head,ready,ite_eq_right (show v.s.width ≠ 4 by omega),ite_true]
    by_cases z : v.data.get (v.start i) = 0
    · have take := congrArg some (test.trans (decide_eq_true z))
      have val := congrArg some ((Multiword.positive z v.words (v.s.q i)).trans fac.symm)
      refine through (path:=.block 4 [.load (v.data.get (v.start i))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[2,read,1,take,rfl,rfl,val,kept% 13]
    · have take := congrArg some (test.trans (decide_eq_false z))
      have val := congrArg some ((Multiword.negative z v.words q.1 q.2).trans fac.symm)
      refine through (path:=.block 4 [.load (v.data.get (v.start i))] (.branch false (.block 3 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[2,read,1,take,3,rfl,rfl,rfl,val,kept% 13]

theorem small (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init M R) (nw : v.words = 0) :
    Through P t R W M (one v L i) M (ready v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have ty := u.viaTail (j:=1) args rfl (bool_lt v.asSigned)
  have q := h.shape.q i
  have b : v.raw i < B := v.data.fits _
  have sg := sign_eq b
  have raw (s : v.asSigned = false) : norm (v.raw i) (v.s.q i) = v.scalar i := by
    simp [norm_eq b q.1 q.2,Input.scalar,nw,s]
  have signed (s : v.asSigned = true) : Reduction.signed (v.raw i) (v.s.q i) = v.scalar i := by
    simp [Input.scalar,nw,s]
  rcases h.shape.width with w|w
  · simp only [one,ready,ite_eq_left w]
    cases s : v.asSigned
    · have unsigned := congrArg some ((flag v.asSigned).trans (decide_eq_true s))
      have val := congrArg some (raw s)
      refine through (path:=.block 2 [.load v.asSigned.toNat] (.branch true (.block 6 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[ty,1,unsigned,6,rfl,rfl,rfl,val,kept% 13]
    · have unsigned := congrArg some ((flag v.asSigned).trans (decide_eq_false (by simp [s])))
      by_cases neg : 2^63 ≤ v.raw i
      · have take := congrArg some (sg.trans (decide_eq_true neg))
        have val := congrArg some ((signed_neg b q.1 q.2 neg).trans (signed s))
        refine through (path:=.block 2 [.load v.asSigned.toNat] (.branch false (.block 1 []
          (.branch true (.block 10 [] .stop))))) (d.code t) ?_
        exact path%[ty,1,unsigned,1,take,10,rfl,rfl,val,kept% 13]
      · have take := congrArg some (sg.trans (decide_eq_false neg))
        have val := congrArg some ((signed_pos b q.1 q.2 neg).trans (signed s))
        refine through (path:=.block 2 [.load v.asSigned.toNat] (.branch false (.block 1 []
          (.branch false (.block 6 [] (.branch true .stop)))))) (d.code t) ?_
        exact path%[ty,1,unsigned,1,take,6,rfl,rfl,rfl,val,kept% 13]
  · simp only [one,ready,ite_eq_right (show v.s.width ≠ 4 by omega)]
    cases s : v.asSigned
    · have unsigned := congrArg some ((flag v.asSigned).trans (decide_eq_true s))
      have val := congrArg some (raw s)
      refine through (path:=.block 2 [.load v.asSigned.toNat] (.branch true (.block 6 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[ty,1,unsigned,6,rfl,rfl,rfl,val,kept% 13]
    · have unsigned := congrArg some ((flag v.asSigned).trans (decide_eq_false (by simp [s])))
      by_cases neg : 2^63 ≤ v.raw i
      · have take := congrArg some (sg.trans (decide_eq_true neg))
        have val := congrArg some ((signed_neg b q.1 q.2 neg).trans (signed s))
        refine through (path:=.block 2 [.load v.asSigned.toNat] (.branch false (.block 1 []
          (.branch true (.block 10 [] .stop))))) (d.code t) ?_
        exact path%[ty,1,unsigned,1,take,10,rfl,rfl,val,kept% 13]
      · have take := congrArg some (sg.trans (decide_eq_false neg))
        have val := congrArg some ((signed_pos b q.1 q.2 neg).trans (signed s))
        refine through (path:=.block 2 [.load v.asSigned.toNat] (.branch false (.block 1 []
          (.branch false (.block 6 [] (.branch true .stop)))))) (d.code t) ?_
        exact path%[ty,1,unsigned,1,take,6,rfl,rfl,rfl,val,kept% 13]

theorem lift (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M (selected v L i) M (ready v L i) := by
  rw [selected]
  split
  · exact small h d r ‹_›
  · rename_i nw
    refine (traverse (head:=head v L i) (a:=v.data) (start:=v.start i) (n:=v.words)
      (h.shape.q i).1 (fun _ hb _ hx => single h d hi r hb hx) le_rfl (h.shape.q i).1).chain ?_
    rw [begin_eq]
    exact applySign h d hi r nw

end SigabaNeo.Lattices.GPU.Runtime.Lift
