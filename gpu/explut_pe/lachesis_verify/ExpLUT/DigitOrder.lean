import ExpLUT.DigitFetch

/-! Local-memory schedule. Projection removes global reads only. Its inverse
reinserts each of them with the stable heap image at that precise point. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (unroll)

inductive Walk (p : Lane) (h : Heap) (u : ByteMemory) : Bytes → List Access → Bytes → Prop
  | nil {m} : Stable h u m → Walk p h u m [] m
  | next {m n r x xs} : Stable h u m → Runs p h m [x] n →
      Walk p h u n xs r → Walk p h u m (x::xs) r

inductive Touch where

  | gather (i : Nat)
  | save (i : Nat)
deriving DecidableEq

def project : Node → List Touch
  | .read (.source i) => [.gather i]

  | .save i .. => [.save i]
  | _ => []

def checkedNode : Node → Bool
  | .read (.source _) => true
  | .read f => globalInput f
  | _ => true

def Lane.touch (p : Lane) (j : Nat) : Touch → List Access

  | .gather i => (Node.read (.source i)).events p.L (p.ptr j) (p.tower j)
  | .save i => (Node.save i 0).events p.L (p.ptr j) (p.tower j)

def shuffleIndex (i : Nat) := if i = 15 then 0 else i+1

def touches := unroll (fun i => [Touch.gather (shuffleIndex i)]) 0 16 ++
    unroll (fun i => [Touch.save i]) 0 16

def Lane.gatherAt (p : Lane) (j i : Nat) := p.touch j (.gather (shuffleIndex i))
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
    Walk p h u m (events p.L (p.ptr j) (p.tower j) gs) n := by
  induction gs generalizing m with
  | nil => exact walk
  | cons g gs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at valid
    simp only [List.flatMap_cons,List.flatMap_append] at walk
    rw [events,List.flatMap_cons,← events]
    have stable := startStable walk
    cases g with
    | read f =>
      cases f with
      | source i =>
        cases walk with
        | next _ run tail => exact .next stable run (ih valid.2 tail)
      | _ => exact .next stable (digit_fetch ok data stable hj _ valid.1) (ih valid.2 walk)
    | save =>
      cases walk with
      | next _ run tail => exact .next stable run (ih valid.2 tail)
    | _ => exact ih valid.2 walk

private theorem unrollTouch (p : Lane) (j : Nat) (f : Nat → Touch) (i n : Nat) :
    (unroll (fun z => [f z]) i n).flatMap (p.touch j) =
    unroll (fun z => p.touch j (f z)) i n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [unroll,unroll,List.flatMap_append,List.flatMap_singleton,ih]

end Digit
open Digit
open Switch (unroll)

variable {p : Lane} {h : Heap} {m n r : Bytes} {u : ByteMemory} {j : Nat}
  {xs ys : List Access}

theorem Digit.Walk.append (left : Walk p h u m xs n) (right : Walk p h u n ys r) :
    Walk p h u m (xs ++ ys) r := by
  induction left with
  | nil => exact right
  | next st run _ ih => exact .next st run (ih right)

theorem Digit.Walk.runs (walk : Walk p h u m xs n) : Runs p h m xs n := by
  induction walk with
  | nil => exact Runs.nil _ _ _
  | next _ run _ ih => exact run.append ih

theorem digit_order (ok : p.Ready) (data : Resident p u) (hj : j < p.L)
    (walk : Walk p h u m (unroll (p.gatherAt j) 0 16 ++ unroll (p.saveAt j) 0 16) n) :
    Runs p h m (p.roundAt j) n := by
  have checked {L} (shape : L = 4 ∨ L = 7) :
      (nodes L).all checkedNode = true ∧ (nodes L).flatMap project = touches := by
    rcases shape with rfl|rfl <;> decide +kernel
  apply Walk.runs (u := u)
  apply insertGlobal ok data hj _ (checked ok.shape).1
  rw [(checked ok.shape).2,touches,List.flatMap_append,
    unrollTouch,unrollTouch]
  exact walk

#print axioms Digit.Walk.append
#print axioms Digit.Walk.runs
#print axioms digit_order
end ExpLUT
