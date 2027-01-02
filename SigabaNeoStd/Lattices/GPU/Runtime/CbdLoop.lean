import SigabaNeoStd.Lattices.GPU.Runtime.CbdRead

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k n : ℕ} {c : Cursor}

/-! The two population-count loops have identical tape invariants.
The second loop retains the count from the first. -/

def beginCursor (v : Input) (i : ℕ) (negative : Bool) : Cursor :=
  if negative then (v.positive i).cursor else .empty

def acc (v : Input) (i : ℕ) (negative : Bool) := v.pass i (beginCursor v i negative)
def rest (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (negative : Bool) :=
  (if negative then (120,(v.positive i).total)
   else (115,AluOp.apply (.setp .eq 64 true) [v.eta,0])) :: v.regs L i

def tapeRegs (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (c : Cursor) : Bindings :=
  [(114,ptr v L i c),(119,c.left v.words),(117,c.avail),(118,c.buffer)]

def carried (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (negative : Bool) (j : ℕ) : Bindings :=
  let a := acc v i negative j
  [(if negative then 116 else 120,a.total),(if negative then 157 else 121,64*j)] ++
    tapeRegs v L i a.cursor ++ rest v L i negative

def running (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (negative : Bool) (j : ℕ) :=
  let pc := if j < v.rounds then if negative then 200 else 143 else if negative then 254 else 197
  point pc (carried v L i negative j)

def counted (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (negative : Bool) (j : ℕ) :=
  let a := acc v i negative j
  let c := a.cursor
  point (if negative then 248 else 191)
    ([(if negative then 159 else 123,c.take (v.xs i) (v.width j))] ++
      tapeRegs v L i (c.after (v.xs i) (v.width j)) ++
      [(if negative then 116 else 120,a.total),(if negative then 157 else 121,64*j)] ++
      rest v L i negative)

theorem collect (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) (negative : Bool) (hj : j < v.rounds) :
    Through P t R W M (running v L i negative j) M (counted v L i negative j) := by
  have fits : enough v (beginCursor v i negative) := by
    rw [beginCursor];split
    · exact second h i
    · exact start v
  obtain ⟨ok,draw⟩ := available h i fits hj
  have nz := congrArg some (nonempty h hj)
  have cmp := test h hj ok
  simp only [running,hj,ite_true]
  by_cases need : (acc v i negative j).cursor.avail < v.width j
  · have take := congrArg some (cmp.trans (decide_eq_true need))
    obtain ⟨left,read,x,ptr,words,av,buf⟩ := refill h d hi r hj ok draw need (t:=t)
    cases negative
    ·
      refine through (path:=.block 6 [] (.branch false (.block 4 [] (.branch true (.block 3 []
        (.branch false (.block 15 [.load (v.xs i (acc v i false j).cursor.used)] (.branch true
        (.block 9 [] .stop))))))))) (d.code t) ?_
      exact path%[6,nz,4,take,3,congrArg some left,5,read,9,rfl,9,rfl,rfl,congrArg some x,
        congrArg some ptr,congrArg some words,congrArg some av,congrArg some buf,kept% 17]
    ·
      refine through (path:=.block 6 [] (.branch false (.block 4 [] (.branch true (.block 3 []
        (.branch false (.block 15 [.load (v.xs i (acc v i true j).cursor.used)] (.branch true
        (.block 9 [] .stop))))))))) (d.code t) ?_
      exact path%[6,nz,4,take,3,congrArg some left,5,read,9,rfl,9,rfl,rfl,congrArg some x,
        congrArg some ptr,congrArg some words,congrArg some av,congrArg some buf,kept% 17]
  · have take := congrArg some (cmp.trans (decide_eq_false need))
    obtain ⟨x,used,av,buf⟩ := buffered h i hj ok need
    have eq := congrArg some (congrArg (fun u => atWord L.coinsAddr i v.words u) used)
    have left := congrArg some (congrArg (fun u => v.words-u) used)
    cases negative
    ·
      refine through (path:=.block 6 [] (.branch false (.block 4 [] (.branch false (.branch true
        (.block 15 [] .stop)))))) (d.code t) ?_
      exact path%[6,nz,4,take,rfl,15,rfl,rfl,congrArg some x,eq,left,congrArg some av,
        congrArg some buf,kept% 17]
    ·
      refine through (path:=.block 6 [] (.branch false (.block 4 [] (.branch false (.branch true
        (.block 15 [] .stop)))))) (d.code t) ?_
      exact path%[6,nz,4,take,rfl,15,rfl,rfl,congrArg some x,eq,left,congrArg some av,
        congrArg some buf,kept% 17]

theorem advance (h : Valid v) (d : Device v.call P L code) (i : ℕ)
    (negative : Bool) (hj : j < v.rounds) :
    Through P t R W M (counted v L i negative j) M (running v L i negative (j+1)) := by
  obtain ⟨inc,cmp⟩ := advancing h hj
  have add := congrArg some (update h i (beginCursor v i negative) hj)
  rw [running]
  split
  · rename_i next
    have take := congrArg some (cmp.trans (decide_eq_true next))
    cases negative
    ·
      refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,add,congrArg some inc,kept% 19]
    ·
      refine through (path:=.block 5 [] (.branch true .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,add,congrArg some inc,kept% 19]
  · rename_i next
    have take := congrArg some (cmp.trans (decide_eq_false next))
    cases negative
    ·
      refine through (path:=.block 5 [] (.branch false .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,add,congrArg some inc,kept% 19]
    ·
      refine through (path:=.block 5 [] (.branch false .stop)) (d.code t) ?_
      exact path%[5,take,rfl,rfl,add,congrArg some inc,kept% 19]

theorem run (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) (negative : Bool) :
    Through P t R W M (running v L i negative 0) M (running v L i negative v.rounds) := by
  suffices ∀ j, j ≤ v.rounds →
      Through P t R W M (running v L i negative 0) M (running v L i negative j) from
    this _ le_rfl
  intro j
  induction j with
  | zero => exact fun _ s a => ⟨s,Segment.refl,a⟩
  | succ j ih =>
    intro b
    exact (ih (by omega)).chain ((collect h d hi r negative b).chain (advance h d i negative b))

end SigabaNeo.Lattices.GPU.Runtime.Cbd
