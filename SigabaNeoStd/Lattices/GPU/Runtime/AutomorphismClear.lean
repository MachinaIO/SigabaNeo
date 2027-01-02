import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismGCD

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! A nonunit takes a distinct grid-stride loop. The lane identifiers
remain live across the entire loop for the subsequent status write. -/

def ids (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) : Bindings :=
  [(254,t.2.val),(250,t.1.val),(7,L.statusAddr)]
def finish (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) :=
  point 332 (ids v L t)
def erase (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) (i : ℕ) :=
  point (if v.s.width = 4 then 313 else 323)
    ([(256,i),(258,v.s.count),(263,v.call.step),(33,L.outViewsDescAddr)] ++ ids v L t)
def clearing (v : Input) (L : PtxHeapLayout 2 1) (t : v.call.Id) (i : ℕ) :=
  if i < v.s.count then erase v L t i else finish v L t

theorem beginClear (h : Valid v) (d : Device v.call P L code) (bad : v.gcd ≠ 1)
    (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init (clearing v L t (v.call.index t)) := by
  refine (check h d r).chain ?_
  have cmp := Regs.guard t (size_eq h) h.limit
  have w := isFour h.shape.width_lt
  have ix := congrArg some (Regs.index t)
  have ct := congrArg some (size_eq h)
  have step := congrArg some (Regs.step v.call)
  simp only [checked,ite_eq_right bad]
  rw [clearing]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [erase]
    split
    · rename_i width
      have take := congrArg some (w.trans (decide_eq_true width))
      refine through (path:=.block 10 [] (.branch false (.block 4 [] (.branch true
        .stop)))) (d.code t) ?_
      exact path%[10,enter,4,take,rfl,rfl,ix,ct,step,kept% 4]
    · rename_i width
      have take := congrArg some (w.trans (decide_eq_false width))
      refine through (path:=.block 10 [] (.branch false (.block 4 [] (.branch false (.branch true
        .stop))))) (d.code t) ?_
      exact path%[10,enter,4,take,rfl,rfl,rfl,ix,ct,step,kept% 4]
  · rename_i idle
    have take := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    refine through (path:=.block 10 [] (.branch true .stop)) (d.code t) ?_
    exact path%[10,take,rfl,rfl,kept% 3]

theorem eraseWord (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M (clearing v L t i) (Word.put M 6 (v.s.width*i) v.s.width 0)
      (clearing v L t (i+v.call.step)) := by
  let after := Word.put M 6 (v.s.width*i) v.s.width 0
  have u := source (d.io t) r
  have next := Regs.succ (p:=v.call) hi h.limit
  have b : plus i v.call.step < B := by rw [next];have := v.call.step_lt;have := h.limit;omega
  have test := IntOp.lt_branch b (h.limit.trans (by decide : 2^62 < B))
  rw [← next,clearing,ite_eq_left hi,clearing]
  rcases h.shape.width with w|w
  · have put := storeAt (d.io t) hi (j:=2) w (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M 0
    simp only [erase,ite_eq_left w]
    split
    · rename_i yes
      have take := congrArg some (test.trans (decide_eq_true yes))
      refine through (path:=.block 8 [.load (L.outAddrs 0),.store after] (.branch true
        .stop)) (d.code t) ?_
      exact path%[u.output,4,put,2,take,rfl,rfl,kept% 7]
    · rename_i no
      have take := congrArg some (test.trans (decide_eq_false no))
      refine through (path:=.block 8 [.load (L.outAddrs 0),.store after] (.branch false
        (.branch true .stop))) (d.code t) ?_
      exact path%[u.output,4,put,2,take,rfl,rfl,rfl,kept% 3]
  · have put := storeAt (d.io t) hi (j:=3) w (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M 0
    simp only [erase,ite_eq_right (show v.s.width ≠ 4 by omega)]
    split
    · rename_i yes
      have take := congrArg some (test.trans (decide_eq_true yes))
      refine through (path:=.block 8 [.load (L.outAddrs 0),.store after] (.branch true
        .stop)) (d.code t) ?_
      exact path%[u.output,4,put,2,take,rfl,rfl,kept% 7]
    · rename_i no
      have take := congrArg some (test.trans (decide_eq_false no))
      refine through (path:=.block 8 [.load (L.outAddrs 0),.store after] (.branch false
        .stop)) (d.code t) ?_
      exact path%[u.output,4,put,2,take,rfl,rfl,kept% 3]

def isOther (t : v.call.Id) := IntOp.nonzero32 (AluOp.apply (.or 32) [t.2.val,t.1.val])

theorem other (t : v.call.Id) : isOther (v:=v) t = decide (v.call.index t ≠ 0) := by
  have a : t.1.val < 2^32 := by
    have := t.1.isLt
    have := v.call.blocks_lt
    have := v.call.grid_eq
    omega
  have b : t.2.val < 2^32 := t.2.isLt.trans (by decide : 256 < 2^32)
  have c := Nat.or_lt_two_pow b a
  have orEq : AluOp.apply (.or 32) [t.2.val,t.1.val] = t.2.val ||| t.1.val :=
    Nat.mod_eq_of_lt c
  unfold isOther
  rw [orEq,IntOp.nonzero32_eq c,Bool.eq_iff_iff,decide_eq_true_eq,decide_eq_true_eq]
  change (t.2.val ||| t.1.val) ≠ 0 ↔ t.1.val*256+t.2.val ≠ 0
  rw [ne_eq,ne_eq,Nat.or_eq_zero_iff];omega

theorem report (d : Device v.call P L code) (z : v.call.index t = 0)
    (own : ∀ l, stat l → W l) :
    Through P t R W M (finish v L t) (Word.put M 5 0 4 2) (point 569 []) := by
  have addr := (d.io t).view.status
  have b : L.statusAddr < B := by have := (d.io t).ok.status_bounds.2.1;omega
  have eq : offset L.statusAddr 0 = L.statusAddr := by
    rw [offset_eq,add_zero,Nat.mod_eq_of_lt b]
  rw [toNat_ofNat_lt b,← eq] at addr
  have put := Word.store M 2 addr own
  let after := Word.put M 5 0 4 2
  have take := congrArg some ((other (v:=v) t).trans (decide_eq_false (not_not.mpr z)))
  refine through (path:=.block 2 [] (.branch false (.block 3 [.store after] (.branch true
    .stop)))) (d.code t) ?_
  exact path%[2,take,2,put,rfl,rfl,rfl,True.intro]

theorem skip (d : Device v.call P L code) (z : v.call.index t ≠ 0) :
    Through P t R W M (finish v L t) M (point 569 []) := by
  have take := congrArg some ((other (v:=v) t).trans (decide_eq_true z))
  refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
  exact path%[2,take,rfl,rfl,True.intro]

end SigabaNeo.Lattices.GPU.Runtime.Automorphism
