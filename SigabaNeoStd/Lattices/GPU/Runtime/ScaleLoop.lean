import SigabaNeoStd.Lattices.GPU.Runtime.ScaleArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Scale
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7600000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! The multiword branch. The two word widths use different address updates
but implement exactly the same descending Horner loop. -/
open Multiword

private theorem shift (b : ℕ) : plus (scaled (b+1) 3) (B-8) = scaled b 3 := by
  simp only [plus_eq,scaled_eq (by decide : 3 ≤ 64),base,Nat.mod_add_mod]
  omega

theorem single (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init M R) (hb : b < v.words) (hx : x < v.s.q i) :
    Through P t R W M (head v L i (b+1) x) M
      (head v L i b (step v.data 0 (v.s.q i) b x)) := by
  have u := source (d.io t) r
  have pos := Nat.ne_of_gt (Nat.zero_lt_of_lt hb)
  have sm : b+1 < B := Nat.lt_of_le_of_lt hb h.words
  have lim : b+1 < v.data.count := by simpa [Input.data,pos] using hb
  have read := u.genericAt (v:=v.data) 0 rfl lim (j:=3) rfl (by decide)
  have q := h.shape.q i
  have val := congrArg some
    (Multiword.reduce (a:=v.data) (start:=0) (b:=b) rfl hx q.1 q.2)
  simp only [zero_add] at val
  have count := dec sm
  have test : IntOp.taken (AluOp.apply (.setp .ne 64 true) [plus (b+1) (B-1),0]) =
      decide (b ≠ 0) := by rw [count,nonzero (show b < B by omega)]
  rcases h.shape.width with w|w
  · by_cases z : b = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
      simp only [head,ite_eq_left w,ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_left z]
      refine through (path:=.block 77 [.load (v.data.get (b+1))] (.branch false
        .stop)) (d.code t) ?_
      exact path%[1,read,75,take,rfl,rfl,val,kept% 15]
    · have take := congrArg some (test.trans (decide_eq_true z))
      simp only [head,ite_eq_left w,ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_right z]
      refine through (path:=.block 77 [.load (v.data.get (b+1))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[1,read,75,take,rfl,rfl,congrArg some count,congrArg some (shift b),val,kept% 15]
  · by_cases z : b = 0
    · have take := congrArg some (test.trans (decide_eq_false (not_not.mpr z)))
      simp only [head,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_left z]
      refine through (path:=.block 77 [.load (v.data.get (b+1))] (.branch false
        .stop)) (d.code t) ?_
      exact path%[2,read,74,take,rfl,rfl,val,kept% 15]
    · have take := congrArg some (test.trans (decide_eq_true z))
      simp only [head,ite_eq_right (show v.s.width ≠ 4 by omega),ite_eq_right (Nat.succ_ne_zero b),
        ite_eq_right z]
      refine through (path:=.block 77 [.load (v.data.get (b+1))] (.branch true
        .stop)) (d.code t) ?_
      exact path%[2,read,74,take,rfl,rfl,congrArg some count,val,kept% 15]

theorem sign (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init M R) (nw : v.words ≠ 0) :
    Through P t R W M (head v L i 0 (magnitude v.data 0 v.words%v.s.q i))
      M (ready v L i) := by
  have u := source (d.io t) r
  have lim : 0 < v.data.count := by simp [Input.data,nw]
  have read := u.genericAt (v:=v.data) 0 rfl lim (j:=3) rfl (by decide)
  have read := move read (show offset (L.inAddrs 0) 0 = IntOp.ptr (L.inAddrs 0) 0 3 by
    rw [offset_eq,Regs.ptr_eq,Nat.zero_mul])
  have test := zero64 (show v.data.get 0 < B from v.data.fits _)
  have q := h.shape.q i
  have fac : v.factor i = residue v.data 0 v.words (v.s.q i) := ite_eq_right nw
  rcases h.shape.width with w|w
  · simp only [head,ready,ite_eq_left w,ite_true]
    by_cases z : v.data.get 0 = 0
    · have take := congrArg some (test.trans (decide_eq_true z))
      have val := congrArg some ((Multiword.positive z v.words (v.s.q i)).trans fac.symm)
      refine through (path:=.block 2 [.load (v.data.get 0)] (.branch true .stop)) (d.code t) ?_
      exact path%[read,1,take,rfl,rfl,val,kept% 14]
    · have take := congrArg some (test.trans (decide_eq_false z))
      have val := congrArg some ((Multiword.negative z v.words q.1 q.2).trans fac.symm)
      refine through (path:=.block 2 [.load (v.data.get 0)] (.branch false (.block 3 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[read,1,take,3,rfl,rfl,rfl,val,kept% 14]
  · simp only [head,ready,ite_eq_right (show v.s.width ≠ 4 by omega),ite_true]
    by_cases z : v.data.get 0 = 0
    · have take := congrArg some (test.trans (decide_eq_true z))
      have val := congrArg some ((Multiword.positive z v.words (v.s.q i)).trans fac.symm)
      refine through (path:=.block 2 [.load (v.data.get 0)] (.branch true .stop)) (d.code t) ?_
      exact path%[read,1,take,rfl,rfl,val,kept% 14]
    · have take := congrArg some (test.trans (decide_eq_false z))
      have val := congrArg some ((Multiword.negative z v.words q.1 q.2).trans fac.symm)
      refine through (path:=.block 2 [.load (v.data.get 0)] (.branch false (.block 3 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[read,1,take,3,rfl,rfl,rfl,val,kept% 14]

theorem factor (h : Valid v) (d : Device v.call P L code)
    (r : Accesses P.init M R) :
    Through P t R W M (selected v L i) M (ready v L i) := by
  rw [selected]
  split
  · exact fun s live => ⟨s,Segment.refl,live⟩
  · rename_i nw
    refine (traverse (head:=head v L i) (a:=v.data) (start:=0) (n:=v.words) (h.shape.q i).1
      (fun _ hb _ hx => single h d r hb hx) le_rfl (h.shape.q i).1).chain ?_
    rw [begin_eq]
    exact sign h d r nw

end SigabaNeo.Lattices.GPU.Runtime.Scale
