import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Bank
import SigabaNeoStd.GPU.PTX.Block.Reported

/-! # Effects of word writes on all ordinary allocations -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


/-- Equality is required on every heap byte. Kernel-local state, parameter
records and shared memory are not carried to a later launch. -/
def Copies (M N : Mem) :=
  ∀ k < 9, ∀ j, ∃ b : Fin 256, M (.heap k j) = .num b.val ∧ N (.heap k j) = .num b.val

namespace Copies

variable {M N P Q : Mem} {k b w v n seed : ℕ} {f : ℕ → ℕ} {g : ℕ → List Word.Edit}

theorem of_eq (h : Copies M N) (l : ∀ k j, P (.heap k j) = M (.heap k j))
    (r : ∀ k j, Q (.heap k j) = N (.heap k j)) : Copies P Q := by
  intro k hk j
  rw [l,r]
  exact h k hk j

theorem left (h : Copies M N) (l : ∀ k j, P (.heap k j) = M (.heap k j)) :
    Copies P N := h.of_eq l (fun _ _ => rfl)

theorem put (h : Copies M N) : Copies (Word.put M k b w v) (Word.put N k b w v) := by
  intro a ha j
  simp only [Word.put]
  split
  · exact ⟨⟨_,Nat.mod_lt _ (by decide : 0 < 2^8)⟩,rfl,rfl⟩
  · exact h a ha j

theorem paint {select : ℕ → Bool} (h : Copies M N) :
    Copies (Word.paint M k b w select f) (Word.paint N k b w select f) := by
  intro a ha j
  simp only [Word.paint]
  split
  · exact ⟨⟨_,Nat.mod_lt _ (by decide : 0 < 2^8)⟩,rfl,rfl⟩
  · exact h a ha j

theorem patch {es : List Word.Edit} (h : Copies M N) :
    Copies (Word.patch M es) (Word.patch N es) := by
  induction es generalizing M N with
  | nil => exact h
  | cons _ _ ih => exact ih h.put

theorem scatter (h : Copies M N) :
    Copies (Word.scatter M n g) (Word.scatter N n g) := h.patch

theorem reported (h : Copies M N) :
    Copies (Word.reported M n g k b seed f) (Word.reported N n g k b seed f) :=
  h.scatter.put

end Copies

end SigabaNeo.Lattices.GPU.Trapdoor.Driver
