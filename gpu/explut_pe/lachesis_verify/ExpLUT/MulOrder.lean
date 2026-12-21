import ExpLUT.MulFetch

/-! Local-memory schedule. Projection removes global reads only. Its inverse
reinserts each of them with the stable heap image at that precise point. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace MulTail
open Switch (unroll)
open ProductNTT (Node nodes events)

inductive Walk (p : Lane) (h : Heap) (u : ByteMemory) : Bytes → List Access → Bytes → Prop
  | nil {m} : Stable h u m → Walk p h u m [] m
  | next {m n r x xs} : Stable h u m → Runs p h m [x] n →
      Walk p h u n xs r → Walk p h u m (x::xs) r

inductive Touch where
  | gather (i : Nat)
  | save (i : Nat)
deriving DecidableEq

def project : Node → List Touch
  | .src i => [.gather i]
  | .store i .. => [.save i]
  | _ => []

def checkedNode : Node → Bool
  | .read f => globalInput f
  | .forward .. => false
  | _ => true

def Lane.touch (p : Lane) (j : Nat) : Touch → List Access
  | .gather i => (Node.src i).events (c p.L) (p.params j) (p.tower j)
  | .save i => (Node.store i 0).events (c p.L) (p.params j) (p.tower j)

def order (i : Nat) := if i = 0 then 0 else if i = 15 then 1 else i+1
def touches := unroll (fun i => [Touch.gather (order i)]) 0 16 ++
    unroll (fun i => [Touch.save i]) 0 16

def Lane.gatherAt (p : Lane) (j i : Nat) := p.touch j (.gather (order i))
def Lane.saveAt (p : Lane) (j i : Nat) := p.touch j (.save i)

variable {p : Lane} {h : Heap} {m n r : Bytes} {u : ByteMemory} {j : Nat}
  {xs ys : List Access}

private theorem startStable (walk : Walk p h u m xs n) : Stable h u m := by
  cases walk with
  | nil h => exact h
  | next h _ _ => exact h

private theorem insertGlobal (ok : p.Ready) (data : Resident p u) (hj : j < p.L)
    (gs : List Node) (valid : gs.all checkedNode)
    (walk : Walk p h u m ((gs.flatMap project).flatMap (p.touch j)) n) :
    Walk p h u m (events (c p.L) (p.params j) (p.tower j) gs) n := by
  induction gs generalizing m with
  | nil => exact walk
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    simp only [List.flatMap_cons,List.flatMap_append] at walk
    rw [events,List.flatMap_cons,← events]
    have stable := startStable walk
    cases g with
    | read f => exact .next stable (mul_fetch ok data stable hj _ valid.1) (ih valid.2 walk)
    | forward => simp [checkedNode] at valid
    | src | store =>
      cases walk with
      | next _ run tail => exact .next stable run (ih valid.2 tail)
    | _ => exact ih valid.2 walk

end MulTail
open MulTail
open ProductNTT (nodes)
open Switch (unroll)

variable {p : Lane} {h : Heap} {m n r : Bytes} {u : ByteMemory} {j : Nat}
  {xs ys : List Access}

theorem MulTail.Walk.append (left : Walk p h u m xs n) (right : Walk p h u n ys r) :
    Walk p h u m (xs ++ ys) r := by
  induction left with
  | nil => exact right
  | next st run _ ih => exact .next st run (ih right)

theorem MulTail.Walk.runs (walk : Walk p h u m xs n) : Runs p h m xs n := by
  induction walk with
  | nil => exact Runs.nil _ _ _
  | next _ run _ ih => exact run.append ih

theorem mul_order (ok : p.Ready) (data : Resident p u) (hj : j < p.L)
    (walk : Walk p h u m (unroll (p.gatherAt j) 0 16 ++ unroll (p.saveAt j) 0 16) n) :
    Runs p h m (p.round j) n := by
  have checked {L} (shape : L = 4 ∨ L = 7) :
      (nodes (c L)).all checkedNode = true ∧ (nodes (c L)).flatMap project = touches := by
    rcases shape with rfl|rfl <;> decide +kernel
  apply Walk.runs (u := u)
  apply insertGlobal ok data hj _ (checked ok.shape).1
  rw [(checked ok.shape).2]
  exact walk

#print axioms MulTail.Walk.append
#print axioms MulTail.Walk.runs
#print axioms mul_order
end ExpLUT
