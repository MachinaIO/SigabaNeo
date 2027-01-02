import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Run

/-! # Recording the actual entries reached by a controller -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

def keyEntries : List KeyOp :=
  [.common .forward,.common .inverse,.common .transform,.common .product,
   .roots,.uniform,.subtract,.identity,.norm]

def sampleEntries : List SampleOp :=
  [.common .forward,.common .inverse,.common .transform,.common .product,
   .white,.publicLift,.lift,.normV,.first,.init,.advance,.dot,.refill,.gadget,.finish]

def keyImages := keyEntries.map KeyOp.artifact
def sampleImages := sampleEntries.map SampleOp.artifact

theorem key_member (op : KeyOp) : op.artifact ∈ keyImages := by
  apply List.mem_map_of_mem
  cases op with
  | common o => cases o <;> decide
  | _ => decide

theorem sample_member (op : SampleOp) : op.artifact ∈ sampleImages := by
  apply List.mem_map_of_mem
  cases op with
  | common o => cases o <;> decide
  | _ => decide

variable {κ α β : Type} {u : Buffers} {B C : Bank} {js : List (Launch κ)}
  {im : κ → Artifact} {images : List Artifact} {p : LaunchPlan α} {x : α}

def outside (images : List Artifact) (a : Artifact) := if a ∈ images then 0 else 1

structure Matches (images : List Artifact) (p : LaunchPlan α) (x : α) : Prop where
  value : p.eval = x
  known : p.count (outside images) = 0

theorem Matches.pure (x : α) : Matches images (.pure x) x := ⟨rfl,rfl⟩

theorem Matches.bind {f : α → LaunchPlan β} {y : β}
    (h : Matches images p x) (k : Matches images (f x) y) :
    Matches images (.bind p f) y := by
  constructor
  · rw [LaunchPlan.eval,h.value,k.value]
  · rw [LaunchPlan.count,h.value,h.known,k.known,Nat.zero_add]

theorem Matches.map (h : Matches images p x) (f : α → β) :
    Matches images (p.map f) (f x) := h.bind (.pure _)

theorem Runs.matches (h : Runs u im js B C) (listed : ∀ op, im op ∈ images) :
    Matches images (launch u im js B) C := by
  refine ⟨h.eval,?_⟩
  rw [h.count]
  clear h
  induction js with
  | nil => rfl
  | cons j js ih => rw [List.map_cons,List.sum_cons,outside,ite_eq_left (listed _),ih,Nat.zero_add]

theorem Runs.positive (h : Runs u im js B C) (ne : js ≠ []) :
    0 < (launch u im js B).count (fun _ => 1) := by
  rw [h.count]
  cases js with
  | nil => contradiction
  | cons j js => rw [List.map_cons,List.sum_cons]; exact Nat.add_pos_left (by decide) _

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
