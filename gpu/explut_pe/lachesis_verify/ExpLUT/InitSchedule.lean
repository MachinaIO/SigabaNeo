import ExpLUT.InitSeed

/-! Static certificate, including the complete ordered global write
schedule. The compiler never takes input memory or register values.
The bounds are counts of sparse source steps, not hardware timing. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify


abbrev Address := Bank × Nat

def slotList (c : Context) (d : PEArray) : List Address :=
  if c.i < d.count then (List.range (d.width/8)).map
    (fun j => (c.dest,d.base+c.i*d.stride+8*j)) else []

def plan (c : Context) : List Address :=
  c.ranges.zipIdx.flatMap fun (d,k) =>
    let row := slotList c d
    if c.a.task = .enc ∧ k = 1 ∧ c.msg then row ++ row else row

def record (a : Act) (acc : List Address) : List Address :=
  match a with
  | .write _ b u => (b,u)::acc
  | _ => acc

inductive Audit where
  | pass (cost : Nat) (writes : List Address)
  | fail (pc used : Nat)
  deriving Repr

def certify (c : Context) (cs : Body) : Nat → State → Nat → List Address → Audit
  | 0,s,k,_ => .fail s.pc k
  | n+1,s,k,acc =>
    match cs[s.pc]? with
    | some (none,.exit) => .pass (k+1) acc
    | some line =>
      match decodeStep c cs s line with
      | some z => certify c cs n z.next (k+z.cost) (record z.act acc)
      | none => .fail s.pc k
    | none => .fail s.pc k

def variants (a : Mode) : Nat := match a.task with
  | .enc => 8
  | .key => 2
  | _ => 1

def variant (a : Mode) (i j : Nat) : Context :=
  ⟨a,i,j.testBit 0,j.testBit 1,j.testBit 2,j+1⟩

def rank (a : Mode) (p : Args) (steps : Nat) : Nat := match a.task with
  | .enc => p.x.toNat+2*p.y.toNat+4*p.msg.toNat
  | .key => steps-1
  | _ => 0

def context (a : Mode) (p : Args) (steps i : Nat) :=
  variant a i (rank a p steps)

theorem ranks {a : Mode} {p : Args} {steps : Nat} (i : Nat) (hs : steps = 1 ∨ steps = 2) :
    rank a p steps < variants a ∧
    (a.task = .enc → let c := context a p steps i
                     (c.x,c.y,c.msg) = (p.x,p.y,p.msg)) ∧
    (a.task = .key → (context a p steps i).steps = steps) := by
  cases ht : a.task <;> simp [context,variant,rank,variants,ht]
  all_goals first | omega | cases p.x <;> cases p.y <;> cases p.msg <;> decide

def ceiling (a : Mode) : Nat :=
  match a.task with
  | .setup => if a.wide then 8495362 else 937112
  | .companion => if a.wide then 151023 else 86992
  | .enc => if a.wide then 349382 else 200084
  | .key => if a.wide then 7484223 else 2335986

def validCode (a : Mode) (cs : Body) : Bool :=
  (List.range a.n).all fun i => (List.range (variants a)).all fun j =>
    let c := variant a i j
    match certify c cs (ceiling a) (start c) 0 [] with
    | .pass k writes => decide (k+(a.prologue.length+1) ≤ ceiling a) && writes.reverse == plan c
    | .fail .. => false

theorem valid_for {a : Mode} {p : Args} {steps i : Nat} {cs : Body}
    (ok : validCode a cs) (hi : i < a.n) (hs : steps = 1 ∨ steps = 2) :
    let c := context a p steps i
    ∃ k, certify c cs (ceiling a) (start c) 0 [] = .pass k (plan c).reverse ∧
      k+(a.prologue.length+1) ≤ ceiling a := by
  have hh := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
    (rank a p steps) (List.mem_range.mpr (ranks i hs).1)
  dsimp only [context] at *
  split at hh
  next k writes eq =>
    simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at hh
    refine ⟨k,?_,hh.1⟩
    rw [eq,← hh.2,List.reverse_reverse]
  contradiction

end Verify
end ExpLUT.InitPTX
