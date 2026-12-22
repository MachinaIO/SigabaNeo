import ExpLUT.HelperFetch

/-! Local-memory schedule. Projection removes global reads only. Its inverse
reinserts each of them with the stable heap image at that precise point. -/
namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxRecDepth 10000
set_option maxHeartbeats 2500000
namespace Helper
open Switch (unroll)
open Mac (Node nodes events)

inductive Walk (p : Lane) (h : Heap) (u : ByteMemory) : Bytes → List Access → Bytes → Prop
  | nil {m} : Stable h u m → Walk p h u m [] m
  | next {m n r x xs} : Stable h u m → Runs p h m [x] n →
      Walk p h u n xs r → Walk p h u m (x::xs) r

inductive Touch where

  | gather (i : Nat)
  | acc (i : Nat)
  | save (i : Nat)
deriving DecidableEq

def project : Node → List Touch
  | .read (.digit i) => [.gather i]
  | .read (.acc i) => [.acc i]

  | .save i .. => [.save i]
  | _ => []

def checkedNode : Node → Bool
  | .read (.digit _) | .read (.acc _) => true
  | .read f => globalInput f
  | _ => true

def Lane.touch (p : Lane) (k j : Nat) : Touch → List Access
  | .gather i => (Node.read (.digit i)).events p.L (p.addr k j) (p.row k j)
  | .acc i => (Node.read (.acc i)).events p.L (p.addr k j) (p.row k j)
  | .save i => (Node.save i 0).events p.L (p.addr k j) (p.row k j)

def touches := unroll (fun i => [Touch.gather i]) 0 16 ++
    unroll (fun i => [Touch.acc i,Touch.save i]) 0 16

def Lane.gatherAt (p : Lane) (k j i : Nat) := p.touch k j (.gather i)
def Lane.saveAt (p : Lane) (k j i : Nat) := p.touch k j (.acc i) ++ p.touch k j (.save i)

variable {p : Lane} {h : Heap} {m n r : Bytes} {u : ByteMemory} {j k : Nat}
  {xs ys : List Access}

private theorem startStable (walk : Walk p h u m xs n) : Stable h u m := by
  cases walk with
  | nil h => exact h
  | next h _ _ => exact h

private theorem insertGlobal (ok : p.Ready) (data : Resident p u) (hk : k < 6*p.L) (hj : j < p.L)
    (gs : List Node) (valid : gs.all checkedNode)
    (walk : Walk p h u m ((gs.flatMap project).flatMap (p.touch k j)) n) :
    Walk p h u m (events p.L (p.addr k j) (p.row k j) gs) n := by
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
      | digit i | acc i =>
        cases walk with
        | next _ run tail => exact .next stable run (ih valid.2 tail)
      | _ => exact .next stable (helper_fetch ok data stable hk hj _ valid.1) (ih valid.2 walk)
    | save =>
      cases walk with
      | next _ run tail => exact .next stable run (ih valid.2 tail)
    | _ => exact ih valid.2 walk

end Helper
open Helper
open Mac (nodes)
open Switch (unroll)

variable {p : Lane} {h : Heap} {m n r : Bytes} {u : ByteMemory} {j k : Nat}
  {xs ys : List Access}

theorem Helper.Walk.append (left : Walk p h u m xs n) (right : Walk p h u n ys r) :
    Walk p h u m (xs ++ ys) r := by
  induction left with
  | nil => exact right
  | next st run _ ih => exact .next st run (ih right)

theorem Helper.Walk.runs (walk : Walk p h u m xs n) : Runs p h m xs n := by
  induction walk with
  | nil => exact Runs.nil _ _ _
  | next _ run _ ih => exact run.append ih

theorem helper_order (ok : p.Ready) (data : Resident p u) (hk : k < 6*p.L) (hj : j < p.L)
    (walk : Walk p h u m (unroll (p.gatherAt k j) 0 16 ++ unroll (p.saveAt k j) 0 16) n) :
    Runs p h m (p.round k j) n := by
  have checked {L} (shape : L = 4 ∨ L = 7) :
      (nodes L).all checkedNode = true ∧ (nodes L).flatMap project = touches := by
    rcases shape with rfl|rfl <;> decide +kernel
  apply Walk.runs (u := u)
  apply insertGlobal ok data hk hj _ (checked ok.shape).1
  rw [(checked ok.shape).2]
  exact walk

#print axioms Helper.Walk.append
#print axioms Helper.Walk.runs
#print axioms helper_order
end ExpLUT
