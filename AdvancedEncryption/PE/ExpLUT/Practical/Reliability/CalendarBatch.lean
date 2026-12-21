import PE.ExpLUT.Practical.Reliability.CalendarCursor

/-! Stable retry rounds publish exactly the successful per-lane answers up to their completion order. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Batch
variable {σ β : Type}

/-- One call to the job at an original lane index. The continuing state
contains the updated retry counter and the still-live input words. -/
inductive Action (σ β : Type)
  | abort
  | again (next : σ)
  | done (value : β)

variable (f : σ → Action σ β)

def single : ℕ → σ → Option β
  | 0,_ => none
  | n+1,x =>
    match f x with
    | .abort => none
    | .again y => single n y
    | .done z => some z

def sequence (n : ℕ) (xs : List σ) := xs.mapM (single f n)

def push : Action σ β → Option (List σ × List β) → Option (List σ × List β)
  | .abort, _ => none
  | .again y, s => s.map fun p => (y::p.1,p.2)
  | .done z, s => s.map fun p => (p.1,z::p.2)

def sweep : List σ → Option (List σ × List β)
  | [] => some ([],[])
  | x::xs => push (f x) (sweep xs)

/-- Append completions in the order of the bulk rounds.
A single abort cancels publication of the batch. -/
def collect (next : List σ → Option (List β)) (s : Option (List σ × List β)) :=
  s.bind fun p => (next p.1).map (p.2 ++ ·)

def parallel : ℕ → List σ → Option (List β)
  | 0,xs => if xs.isEmpty then some [] else none
  | n+1,xs => collect (parallel n) (sweep f xs)

abbrev Same := @Option.Rel (List β) (List β) List.Perm

def cons (u : Option β) (t : Option (List β)) :=
  u.bind fun b => t.map (b :: ·)

theorem sequence_cons (n : ℕ) (x : σ) (xs : List σ) :
    sequence f n (x::xs) = cons (single f n x) (sequence f n xs) := by
  simp only [sequence,List.mapM_cons,cons]
  cases single f n x <;> cases xs.mapM (single f n) <;> rfl

theorem cons_same {xs ys : Option (List β)} (h : Same xs ys) (b : Option β) :
    Same (cons b xs) (cons b ys) := by
  cases b with
  | none => exact .none
  | some b =>
    cases h with
    | none => exact .none
    | some h => exact .some (.cons b h)

theorem trans {l₁ l₂ l₃ : Option (List β)} (a : Same l₁ l₂) (b : Same l₂ l₃) : Same l₁ l₃ := by
  cases a with
  | none => exact b
  | some h => cases b with | some g => exact .some (h.trans g)

theorem one (n : ℕ) (x : σ) (s : Option (List σ × List β)) :
    Same (cons (single f (n+1) x) (collect (sequence f n) s))
      (collect (sequence f n) (push (f x) s)) := by
  cases s with
  | none =>
    cases h : f x <;> simp [cons,single,h,collect,push]
  | some p =>
    obtain ⟨xs,ys⟩ := p
    cases h : f x with
    | abort => simp [cons,single,h,collect,push]
    | done b =>
      cases he : sequence f n xs <;> simp [cons,single,h,collect,push,he]
    | again a =>
      cases hu : single f n a <;> cases he : sequence f n xs <;>
        simp [single,h,collect,push,sequence_cons,hu,he,cons]
      exact List.perm_middle.symm

theorem round (n : ℕ) (xs : List σ) :
    Same (sequence f (n+1) xs) (collect (sequence f n) (sweep f xs)) := by
  induction xs with
  | nil => exact .some (.refl _)
  | cons x xs ih =>
    rw [sequence_cons,sweep]
    exact trans (cons_same ih _) (one f n x _)

theorem prepend {l₁ l₂ : Option (List β)} (a : Same l₁ l₂) (t : List β) :
    Same (l₁.map (t ++ ·)) (l₂.map (t ++ ·)) := by
  cases a with
  | none => exact .none
  | some h => exact .some (h.append_left t)

theorem equivalent (n : ℕ) (xs : List σ) :
    Same (sequence f n xs) (parallel f n xs) := by
  induction n generalizing xs with
  | zero =>
    cases xs with
    | nil => exact .some (.refl _)
    | cons x xs => rw [sequence_cons]; exact .none
  | succ n ih =>
    rw [parallel]
    refine trans (round f n xs) ?_
    cases sweep f xs with
    | none => exact .none
    | some p =>
      simp only [collect,Option.bind_some]
      exact prepend (ih p.1) p.2

#print axioms equivalent
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
