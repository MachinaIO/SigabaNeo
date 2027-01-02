import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Store
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Heap
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Admitted
import SigabaNeoStd.GPU.Controller

/-! # Sequencing actual native calls over a persistent heap -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {κ : Type} {im : κ → Artifact} {dec : κ → KDecoded} {u : Buffers}
  {j : Launch κ} {B C D : Bank} {M N : Mem}

namespace Buffers

theorem Initial.copies (h : u.Initial B M) : Copies M (Bank.memory B) :=
  fun k hk j => ⟨B k j,h k hk j,rfl⟩

def contents (u : Buffers) (B : Bank) (N : Mem) : Contents (u.heap B) :=
  fun i j => some (Bank.byte (N (.heap i j)))

def observe (u : Buffers) (B : Bank) (a : Contents (u.heap B)) : Bank :=
  fun k j => if hk : k < (u.heap B).length then
    let i : Fin (u.heap B).length := ⟨k,hk⟩
    if hj : j < (u.heap B)[i].size then (a i ⟨j,hj⟩).getD 0 else 0
    else 0

theorem observe_contents (u : Buffers) (B : Bank) (N : Mem) :
    u.observe B (u.contents B N) = u.save N := by
  funext k j
  unfold observe
  split
  · rename_i hk
    have lt : k < 9 := by simpa only [length] using hk
    dsimp only
    split
    · rename_i hj
      have lt' : j < u.size k := by rw [size_eq] at hj; exact hj
      rw [save,ite_eq_left ⟨lt,lt'⟩]
      rfl
    · rename_i hj
      rw [size_eq] at hj
      exact (ite_eq_right (fun e : k < 9 ∧ j < u.size k => hj e.2)).symm
  · rename_i hk
    rw [length] at hk
    exact (ite_eq_right (fun e : k < 9 ∧ j < u.size k => hk e.1)).symm

theorem handoff (u : Buffers) (B : Bank) (h : Copies M N) :
    Contents.Handoff (u.contents B N) M := by
  intro i j
  obtain ⟨b,a,c⟩ := h i (by simpa only [length] using i.isLt) j
  rw [a,contents,c,Bank.byte_num]
  rfl

end Buffers

/-- One instruction in a controller. The following call receives its entire
bank from the observed result of this one. -/
def Step (u : Buffers) (im : κ → Artifact) (j : Launch κ) (B C : Bank) : Prop :=
  ∃ a, Resident (im j.op) (j.native (u.heap B)) 1 a ∧ u.observe B a = C

theorem Step.of_total (h : Ready im dec j (u.heap B))
    (run : Total ((j.native (u.heap B)).prog (dec j.op)) 1
      (fun x => Ended ((j.native (u.heap B)).prog (dec j.op)) x ∧ x.mem = M)
      (initial ((j.native (u.heap B)).prog (dec j.op))))
    (same : Copies M N) : Step u im j B (u.save N) :=
  ⟨_,h.resident run (u.handoff B same),u.observe_contents B N⟩

inductive Runs (u : Buffers) (im : κ → Artifact) :
    List (Launch κ) → Bank → Bank → Prop where
  | nil (B : Bank) : Runs u im [] B B
  | cons {j js B C D} (head : Step u im j B C) (tail : Runs u im js C D) :
      Runs u im (j::js) B D

namespace Runs
variable {js ks : List (Launch κ)}

theorem one (h : Step u im j B C) : Runs u im [j] B C := .cons h (.nil _)

theorem append (h : Runs u im js B C) (t : Runs u im ks C D) :
    Runs u im (js ++ ks) B D := by
  induction h with
  | nil => exact t
  | cons first _ ih => exact .cons first (ih t)

theorem concat {α : Type} {f : α → List (Launch κ)} {g : Bank → α → Bank}
    {xs : List α} (h : ∀ x ∈ xs, ∀ A, Runs u im (f x) A (g A x)) :
    Runs u im (xs.flatMap f) B (xs.foldl g B) := by
  induction xs generalizing B with
  | nil => exact .nil _
  | cons x xs ih =>
    exact (h x List.mem_cons_self B).append (ih fun y mem => h y (List.mem_cons_of_mem _ mem))

end Runs

noncomputable section

/-- The native plan is determined only by the artifact, descriptor and
incoming bytes. It has no access to the reference transition or expected
output. The fallback is unreachable on the certified path. -/
def issue (u : Buffers) (im : κ → Artifact) (j : Launch κ) (B : Bank) : LaunchPlan Bank := by
  classical
  let call := j.native (u.heap B)
  exact if h : ∃ a, Resident (im j.op) call 1 a then
    (LaunchPlan.resident (im j.op) call 1 h.choose h.choose_spec).map (u.observe B)
    else .pure B

def launch (u : Buffers) (im : κ → Artifact) : List (Launch κ) → Bank → LaunchPlan Bank
  | [], B => .pure B
  | j::js, B => .bind (issue u im j B) (launch u im js)

theorem Step.issue_eq (h : Step u im j B C) :
    (issue u im j B).eval = C ∧ ∀ w, (issue u im j B).count w = w (im j.op) := by
  obtain ⟨a,ha,eq⟩ := h
  have yes : ∃ a, Resident (im j.op) (j.native (u.heap B)) 1 a := ⟨a,ha⟩
  simp only [issue,yes,↓reduceDIte]
  refine ⟨?_,fun w => rfl⟩
  exact (congrArg (u.observe B) (Resident.unique yes.choose_spec ha)).trans eq

theorem Runs.eval {js : List (Launch κ)} (h : Runs u im js B C) :
    (launch u im js B).eval = C := by
  induction h with
  | nil => rfl
  | cons first _ ih => rw [launch,LaunchPlan.eval,first.issue_eq.1,ih]

theorem Runs.count {js : List (Launch κ)} (h : Runs u im js B C) (w : Artifact → ℕ) :
    (launch u im js B).count w = (js.map fun j => w (im j.op)).sum := by
  induction h with
  | nil => rfl
  | cons first _ ih =>
    rw [launch,LaunchPlan.count,first.issue_eq.1,first.issue_eq.2,ih,List.map_cons,List.sum_cons]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
