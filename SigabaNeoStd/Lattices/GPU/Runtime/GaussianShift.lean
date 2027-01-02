import SigabaNeoStd.Lattices.GPU.Runtime.GaussianDouble

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8200000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
variable {q : Ratio} {cap : ℕ}

def shiftRegs (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ) (z : Bool) (c : Cursor)
    (q : Ratio) : Bindings :=
  let limit := limbs (v.budget c+k)
  [(383,limit.1),(387,limit.2)] ++ ratioRegs q ++ checkRegs v L i j k x z c true

def atShift (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ) (z : Bool) (c : Cursor)
    (q : Ratio) (n : ℕ) :=
  let regs := shiftRegs v L i j k x z c q
  if n ≠ 0 ∧ q.whole ≤ v.budget c+k then point 584 ((391,n)::regs)
  else point 633 regs

def shiftTest (n f : ℕ) (q cap : Pair) :=
  either (either (eq32 (twice32 n) 0) f) (asPred (pairTest .gt q cap))

theorem shift_test (h : Valid v) (x : ℕ) (u : q.Valid v) (b : cap < D) :
    IntOp.taken (shiftTest v.precision (bit (v.fits x)) (limbs q.whole) (limbs cap)) =
      decide (¬(v.shifts x ≠ 0 ∧ q.whole ≤ cap)) := by
  rw [shiftTest,twice32_eq h,eq32_eq h.precision (by decide),pair_gt u.1 b,pred_mask,
    either_eq,either_eq,taken_bit,Bool.eq_iff_iff]
  rw [decide_eq_true_eq]
  simp only [Input.shifts,Bool.or_eq_true,decide_eq_true_eq]
  cases v.fits x <;> simp;omega

theorem enterShift (h : Valid v) (d : Device v.call P L code) (i j k : ℕ) (hx : x < B)
    (z : Bool) (ok : c.Valid v.words) (l : k ≤ 2^63) :
    let q := Ratio.quotient (v.square x) v.denom
    Through P t R W M (divided v L i j k x z c) M (atShift v L i j k x z c q (v.shifts x)) := by
  have bound := capBound h ok l
  have cmp := shift_test h x (ratioBound h hx) (by omega : v.budget c+k < D)
  rw [← cap_eq h ok l] at cmp
  have lo := congrArg some (congrArg Prod.fst (cap_eq h ok l))
  have high := congrArg some (congrArg Prod.snd (cap_eq h ok l))
  dsimp only [atShift]
  split
  · rename_i go
    have take := congrArg some (cmp.trans (decide_eq_false (not_not.mpr go)))
    have count : twice32 v.precision = v.shifts x := by
      have nz := go.1
      unfold Input.shifts at nz ⊢
      split <;> simp_all [twice32_eq h]
    refine through (path:=.block 37 [] (.branch false .stop)) (d.code t) ?_
    exact path%[37,take,rfl,rfl,congrArg some count,lo,high,kept% 39]
  · rename_i stop
    have take := congrArg some (cmp.trans (decide_eq_true stop))
    refine through (path:=.block 37 [] (.branch true .stop)) (d.code t) ?_
    exact path%[37,take,rfl,rfl,lo,high,kept% 39]

theorem moreShifts (pos : 0 < n) (b : n < 2^32) (u : q.Valid v) (l : cap < D) :
    IntOp.taken (both (AluOp.apply (.setp .ne 32 true) [previous n,0])
      (asPred (pairTest .le (limbs q.whole) (limbs cap)))) =
      decide (n-1 ≠ 0 ∧ q.whole ≤ cap) := by
  rw [previous_eq pos b,again32 (by omega),pair_le u.1 l,pred_mask,both_eq,taken_bit]
  rw [Bool.eq_iff_iff,Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq,decide_eq_true_eq]

theorem shiftStep (h : Valid v) (d : Device v.call P L code) (i j x : ℕ) (z : Bool)
    (ok : c.Valid v.words) (l : k ≤ 2^63) (u : q.Valid v)
    (go : q.whole ≤ v.budget c+k) (b : n+1 < 2^32) :
    Through P t R W M (atShift v L i j k x z c q (n+1)) M
      (atShift v L i j k x z c (q.twice v.denom) n) := by
  have cap := capBound h ok l
  have small : q.whole < B := by omega
  have next := doubleBound h u small
  have cmp := moreShifts (Nat.succ_pos _) b next (by omega : v.budget c+k < D)
  have e := (previous_eq (Nat.succ_pos _) b).trans (Nat.add_sub_cancel n 1)
  have add := congrArg some e
  obtain ⟨whole,rem⟩ := twice_eq h u small
  rw [← whole] at cmp
  have q0 := congrArg some (congrArg Prod.fst whole)
  have q1 := congrArg some (congrArg Prod.snd whole)
  have r0 := congrArg some (congrArg Prod.fst rem)
  have r1 := congrArg some (congrArg Prod.snd rem)
  rw [atShift,ite_eq_left ⟨Nat.succ_ne_zero _,go⟩,atShift]
  split
  · rename_i yes
    have take := congrArg some (cmp.trans (decide_eq_true yes))
    refine through (path:=.block 48 [] (.branch true .stop)) (d.code t) ?_
    exact path%[48,take,rfl,rfl,add,rfl,rfl,q0,q1,r0,r1,kept% 35]
  · rename_i no
    have take := congrArg some (cmp.trans (decide_eq_false no))
    refine through (path:=.block 48 [] (.branch false .stop)) (d.code t) ?_
    exact path%[48,take,rfl,rfl,rfl,rfl,q0,q1,r0,r1,kept% 35]

theorem shiftRun (h : Valid v) (d : Device v.call P L code) (i j x : ℕ) (z : Bool)
    (ok : c.Valid v.words) (l : k ≤ 2^63) (u : q.Valid v) (b : n < 2^32) :
    let dest := Ratio.shift v.denom (v.budget c+k) q n
    Through P t R W M (atShift v L i j k x z c q n) M
      (point 633 (shiftRegs v L i j k x z c dest)) ∧ dest.Valid v := by
  induction n generalizing q with
  | zero =>
    simp only [atShift,ne_eq,not_true_eq_false,false_and,ite_false,Ratio.shift]
    exact ⟨fun s live => ⟨s,Segment.refl,live⟩,u⟩
  | succ n ih =>
    dsimp only
    rw [Ratio.shift]
    split
    · rename_i halt
      rw [atShift,ite_eq_right (fun e => Nat.not_le.mpr halt e.2)]
      exact ⟨fun s live => ⟨s,Segment.refl,live⟩,u⟩
    · rename_i more
      have := capBound h ok l
      obtain ⟨run,valid⟩ := ih (doubleBound h u (by omega)) (by omega)
      exact ⟨(shiftStep h d i j x z ok l u (Nat.le_of_not_gt more) b).chain run,valid⟩

theorem ratioRun (h : Valid v) (d : Device v.call P L code) (access : Accesses P.init M R)
    (i j : ℕ) (hx : x < B) (z : Bool) (ok : c.Valid v.words) (l : k ≤ 2^63) :
    let a := v.ratio x (v.budget c+k)
    Through P t R W M (ratioStart v L i j k x z c) M
      (point 633 (shiftRegs v L i j k x z c a)) ∧ a.Valid v := by
  have b : v.shifts x < 2^32 := by
    have := h.precision
    unfold Input.shifts;split <;> omega
  obtain ⟨run,valid⟩ := shiftRun (R:=R) (W:=W) (t:=t) (M:=M) h d i j x z ok l (ratioBound h hx) b
  exact ⟨(divideRun h d access i j k hx z c).chain ((enterShift h d i j k hx z ok l).chain run),valid⟩

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
