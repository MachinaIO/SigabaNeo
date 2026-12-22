import ExpLUT.InitRingCorrect
import ExpLUT.InitRingBridge

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open LachesisReplayLink Replay

structure Target where
  offset : Nat
  count : Nat
  expr : Expr

def Target.inspect (c : Context) (cs : Verify.Body) (f : Target) : List T × List T :=
  let g := graph c cs
  (((List.range (16*f.count)).map fun j => g.word c.dest (f.offset+8*j)),
    generate c.a.L f.count f.expr)

namespace Formula

def first (c : Context) : Target :=
  ⟨c.a.destinationPort.off+c.i*c.a.stride,
   if c.a.task = .key then c.a.L else 2*c.a.L,principal c⟩

def msg (c : Context) : Target :=
  let l := c.a.L
  let n := c.a.rows+3*l
  ⟨n*Layout.poly l,2*l,message l n c.msg⟩

def row (c : Context) (h : Nat) : Target :=
  let l := c.a.L
  let n := c.a.rows+3*l
  ⟨(n+1+h*(6*l)+c.i)*Layout.poly l,2*l,if h < 4 then helper l n c.i h
    else lower l n c.i (h-4) (if h = 4 then c.x else c.y)⟩

def fields (c : Context) : List Target :=
  if c.a.task != .enc then [first c] else
    first c :: ((if c.i = 0 then [msg c] else []) ++
      if c.i < 6*c.a.L then (List.range 6).map (row c) else [])

theorem inspect_eq (c : Context) (cs : Verify.Body) :
    inspect c cs = (fields c).map (Target.inspect c cs) := by
  unfold inspect fields
  dsimp only
  split
  · rfl
  rw [List.map_cons,List.map_append]
  congr 2
  · split <;> rfl
  split
  · rw [List.map_map];rfl
  rfl

theorem certified {g : Launch} (check : verify g.a g.body.toArray)
    (steps : g.steps = 1 ∨ g.steps = 2) {i : Nat} (hi : i < g.a.n)
    {f : Target} (mem : f ∈ fields (g.cfg i)) :
    let ps := f.inspect (g.cfg i) g.body.toArray
    Ring.compare ps.1 ps.2 = true := by
  have j := (ranks (a := g.a) (p := g.args) i steps).1
  have h := List.all_eq_true.mp (List.all_eq_true.mp check _
    (List.mem_range.mpr j)) i (List.mem_range.mpr hi)
  change (inspect (g.cfg i) g.body.toArray).all _ = true at h
  rw [inspect_eq] at h
  exact List.all_eq_true.mp h _ (List.mem_map.mpr ⟨f,mem,rfl⟩)

def Located (c : Context) (f : Target) :=
  ∃ d ∈ c.ranges, c.i < d.count ∧ f.offset = d.base+c.i*d.stride ∧ 16*f.count = d.width/8

theorem principal_location {c : Context} (hi : c.i < c.a.n) : Located c (first c) := by
  rcases c with ⟨⟨task,b⟩,i,x,y,z,k⟩
  cases task <;> cases b <;>
    simp only [Located,Context.ranges] <;>
    refine ⟨_,List.mem_cons_self,hi,?_,?_⟩ <;> rfl

theorem geometry {c : Context} {f : Target} (hi : c.i < c.a.n) (hf : f ∈ fields c) :
    f.count ≤ 2*c.a.L ∧ Located c f := by
  have head : (first c).count ≤ 2*c.a.L ∧ Located c (first c) := by
    exact ⟨by unfold first;dsimp only;split <;> omega,principal_location hi⟩
  unfold fields at hf
  split at hf
  · rw [List.mem_singleton] at hf;subst f;exact head
  next enc =>
    have enc' : c.a.task = .enc := by simpa using enc
    rcases List.mem_cons.mp hf with rfl | extra
    · exact head
    rcases List.mem_append.mp extra with message | rows
    · split at message
      next zero =>
        rw [List.mem_singleton] at message;subst f
        refine ⟨le_rfl,?_⟩
        simp only [Located,Context.ranges,enc']
        refine ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,by dsimp only;omega,?_,?_⟩
        · simp [msg,Layout.poly,zero]
        · dsimp only [msg];omega
      simp at message
    split at rows
    next bound =>
      obtain ⟨h,hh,rfl⟩ := List.mem_map.mp rows
      refine ⟨le_rfl,?_⟩
      simp only [Located,Context.ranges,enc']
      refine ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨h,hh,rfl⟩)),
        bound,?_,?_⟩
      · simp only [row,Layout.poly,Nat.add_mul]
      · dsimp only [row];omega
    simp at rows

end Formula
end ExpLUT.InitPTX.Ring
