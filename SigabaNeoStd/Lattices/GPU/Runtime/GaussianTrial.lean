import SigabaNeoStd.Lattices.GPU.Runtime.GaussianAttempt

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
def missAt (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) := point 981 (v.regs L i)
def loopHead (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (c : Cursor) :=
  if j < v.attempts then attemptStart v L i j c else missAt v L i

def stop (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) : Option ℕ → Thread
  | none => missAt v L i
  | some x => v.done L i x

theorem rejectedRun (h : Valid v) (d : Device v.call P L code)
    (i : ℕ) (hj : j < v.attempts) (c : Cursor) (on : Bool) :
    Through P t R W M (rejected v L i j c on) M
      (if on then loopHead v L i (j+1) c else missAt v L i) := by
  have u : j+1 < B := lt_of_le_of_lt hj h.trials
  have test : IntOp.taken (both (alive on.toNat) (ltU 64 (plus j 1) v.attempts)) =
      (on && decide (j+1 < v.attempts)) := by
    rw [alive_eq,inc u,ltU_eq u h.trials,both_eq,taken_bit]
  cases on
  · have take := congrArg some test
    rw [ite_eq_right Bool.false_ne_true]
    refine through (path:=.block 5 [] (.branch false .stop)) (d.code t) ?_
    exact path%[5,take,rfl,rfl,kept% 25]
  · rw [ite_eq_left rfl,loopHead]
    split
    · rename_i more
      have take := congrArg some (test.trans (by simp [more] : _ = true))
      refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,congrArg some (inc u),kept% 30]
    · rename_i last
      have take := congrArg some (test.trans (by simp [last] : _ = false))
      refine through (path:=.block 5 [] (.branch false .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,kept% 25]

theorem loopRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (ok : c.Valid v.words) (steps : j+n = v.attempts) :
    Through P t R W M (loopHead v L i j c) M (stop v L i (v.loop i c n)) := by
  induction n generalizing j c with
  | zero =>
    rw [loopHead,ite_eq_right (by omega),Input.loop,stop]
    exact fun s e => ⟨s,Segment.refl,e⟩
  | succ n ih =>
    have hj : j < v.attempts := by omega
    rw [loopHead,ite_eq_left hj]
    refine (attemptRun h d hi access j ok).chain ?_
    rw [Input.loop,outcome]
    cases on : (v.attempt i c).ok with
    | false =>
      simp only [Bool.not_false,Bool.true_or,ite_true,stop]
      exact rejectedRun h d i hj _ false
    | true =>
      simp only [Bool.not_true,Bool.false_or,Bool.false_eq_true,ite_false,decide_eq_true_eq]
      split
      · exact (rejectedRun h d i hj _ true).chain
          (ih (j:=j+1) (attempt_valid h i ok) (by omega))
      · exact fun s e => ⟨s,Segment.refl,e⟩

theorem miss (d : Device v.call P L code) (i : ℕ) :
    Atomic P t target R W M (missAt v L i) M (v.done L i 0) 1 := by
  obtain ⟨addr,ptr⟩ := Sample.address d t
  have write : Atomic P t target R W M (missAt v L i) M (point 982 (v.regs L i)) 1 := by
    refine Atomic.issue (w:=target) (dest:=628) (ptr:=.disp 47 64 0) (src:=.imm 1)
      (by rw [d.code];rfl) (congrArg some ptr) rfl (by decide) addr rfl ?_
    exact fun _ => kept% 25
  refine write.step ?_
  refine through (path:=.block 1 [] .stop) (d.code t) ?_
  exact path%[1,rfl,rfl,kept% 26]

theorem choose (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) :
    Atomic P t target R W M ((v.cycle L).body i) M (v.done L i (v.word i)) (v.bad i).toNat := by
  have start : Through P t R W M ((v.cycle L).body i) M (loopHead v L i 0 .empty) := by
    rw [loopHead,ite_eq_left h.attempts]
    have take := congrArg some ((zero64 h.trials).trans (decide_eq_false h.attempts.ne'))
    have ptr := congrArg some (initialPtr v L i)
    refine through (path:=.block 1 [] (.branch false (.block 8 [] .stop))) (d.code t) ?_
    exact path%[1,take,8,rfl,rfl,rfl,rfl,rfl,ptr,kept% 27]
  have run : Through P t R W M (loopHead v L i 0 .empty) M (stop v L i (v.choice i)) :=
    loopRun h d hi r (Cursor.start _) (zero_add _)
  refine (start.chain run).before ?_
  unfold Input.word Input.bad
  cases v.choice i with
  | none => exact miss d i
  | some x =>
    refine Through.atomic (α:=ℕ) ?_
    exact fun s e => ⟨s,Segment.refl,e⟩

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
