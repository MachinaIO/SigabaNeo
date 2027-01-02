import SigabaNeoStd.GPU.Certificate
import SigabaNeoStd.GPU.PTX.Resident

/-! # Finite controllers for several PTX invocations

A batch contains independent calls indexed by a finite set. Bind joins all
results of its first argument before preparing its continuation. Host
computations, including serialization and reconstruction, are Lean functions.
Each device operation carries the proof for the concrete decoded artifact.
-/

namespace SigabaNeo.Hardware
open Fixed PTX

inductive LaunchPlan : Type → Type 1 where
  | pure {α : Type} (x : α) : LaunchPlan α
  | invoke {a o : ℕ} {Γ Δ : List Ty} (k : Kernel a Γ Δ o) (order : ExecutionOrder)
      (x : Env Γ) (b : ByteArray) (size : b.size = k.coinBytes)
      (cert : k.Realizes order) : LaunchPlan (Env Δ)
  | resident (image : Artifact) (ℓ : Lachesis.Front.KLaunch) (numOut : ℕ)
      (after : Contents ℓ.allocs) (cert : Resident image ℓ numOut after) :
      LaunchPlan (Contents ℓ.allocs)
  | batch {ι α : Type} [Fintype ι] (f : ι → LaunchPlan α) : LaunchPlan (ι → α)
  | bind {α β : Type} (p : LaunchPlan α) (f : α → LaunchPlan β) : LaunchPlan β

namespace LaunchPlan

variable {α β : Type}

def map (p : LaunchPlan α) (f : α → β) : LaunchPlan β := .bind p (fun a => .pure (f a))

def eval : {α : Type} → LaunchPlan α → α
  | _, .pure x => x
  | _, .invoke k _ x b _ _ => k.run x b
  | _, .resident _ _ _ after _ => after
  | _, @LaunchPlan.batch _ _ _ f => fun i => (f i).eval
  | _, .bind p f => (f p.eval).eval

@[simp] theorem eval_map (p : LaunchPlan α) (f : α → β) :
    (p.map f).eval = f p.eval := by rw [map,eval,eval]

/-- Each batch member has its own layout. A bind passes exactly the
observed result to the next stage, including all status fields. -/
def Executes : {α : Type} → LaunchPlan α → α → Prop
  | _, .pure x, z => x = z
  | _, .invoke k order x b _ _, z =>
    ∃ p, decodePtx k.image = some p ∧ (k.call x).Fits b.size ∧
      (k.call x).Executes p b (k.encode z) order
  | _, .resident image ℓ n _ _, z => Resident image ℓ n z
  | _, @LaunchPlan.batch _ _ _ f, z => ∀ i, (f i).Executes (z i)
  | _, .bind p f, z => ∃ y, p.Executes y ∧ (f y).Executes z

theorem executes (p : LaunchPlan α) : p.Executes p.eval := by
  induction p with
  | pure => rfl
  | invoke k order x b size cert =>
    obtain ⟨prog,hd,hr⟩ := cert
    exact ⟨prog,hd,size.symm ▸ (hr x).1,(hr x).2 b size⟩
  | resident _ _ _ _ cert => exact cert
  | batch f ih => exact ih
  | bind p f ih step => exact ⟨p.eval,ih,step _⟩

/-- Count just the selected launches along the actual control path. -/
def count (weight : Artifact → ℕ) : {α : Type} → LaunchPlan α → ℕ
  | _, .pure _ => 0
  | _, .invoke k _ _ _ _ _ => weight k.image
  | _, .resident image _ _ _ _ => weight image
  | _, @LaunchPlan.batch _ _ _ f => ∑ i, (f i).count weight
  | _, .bind p f => p.count weight + (f p.eval).count weight

@[simp] theorem count_map (w : Artifact → ℕ) (p : LaunchPlan α) (f : α → β) :
    (p.map f).count w = p.count w := by rw [map,count,count,Nat.add_zero]

end LaunchPlan

structure Controller (Γ Δ : List Ty) where
  coinBytes : ℕ
  program : Env Γ → ByteArray → LaunchPlan (Env Δ)

namespace Controller
variable {Γ Δ : List Ty} (p : Controller Γ Δ) (s : Subcircuit Γ Δ)

def run (x : Env Γ) (b : ByteArray) : Env Δ := (p.program x b).eval

abbrev Correct := Agreement s p.coinBytes p.run

variable {p s}

theorem Correct.execution (h : p.Correct s) (x : Env Γ) (r : BitVec s.circuit.coins) :
    (p.program x (tapeBytes (r.cast h.coins).toFin)).Executes (s.circuit.run x r) := by
  rw [← h.refines x r]
  exact LaunchPlan.executes _

theorem Correct.deterministic (h : p.Correct s) (det : p.coinBytes = 0) (x : Env Γ) :
    (p.program x ByteArray.empty).Executes (s.circuit.run x 0) := by
  rw [← h.noTape det x]
  exact LaunchPlan.executes _

end Controller
end SigabaNeo.Hardware
