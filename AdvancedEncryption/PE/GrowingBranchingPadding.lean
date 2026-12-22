import PE.GrowingBranchingProgram

/-! Padding a program to more states.

A program with `S` states is one with any `T ≥ S` states: the extra states are never reached
from the start state, so they may stay put and output `false`. Hence the problem's programs of
width `width` (`GrowingBranchingPE`) include every program of a smaller positive width
(`exists_program_of_le_width`). -/

namespace AdvancedEncryption.PE.BranchingProgram

namespace LayeredProgram

variable {α : Type} {S T t : ℕ}

/-- The same program over `T ≥ S` states; the extra states are fixed and output `false`. -/
def pad (h : S ≤ T) (F : LayeredProgram α S t) : LayeredProgram α T t where
  step i z a := if hz : z.val < S then Fin.castLE h (F.step i ⟨z.val, hz⟩ a) else z
  out z a := if hz : z.val < S then F.out ⟨z.val, hz⟩ a else false

theorem run_pad (h : S ≤ T) (F : LayeredProgram α S t) (z : Fin S) (read : Fin t → α) :
    (F.pad h).run (Fin.castLE h z) read = Fin.castLE h (F.run z read) := by
  unfold run
  induction t with
  | zero => simp
  | succ t ih =>
    rw [Fin.foldl_succ_last, Fin.foldl_succ_last]
    have := ih (F := ⟨fun i => F.step i.castSucc, F.out⟩) (read := fun i => read i.castSucc)
    simp only [pad] at this ⊢
    rw [this]
    simp

theorem output_pad (h : S ≤ T) (F : LayeredProgram α S t) (z : Fin S) (read : Fin t → α) (a : α) :
    (F.pad h).output (Fin.castLE h z) read a = F.output z read a := by
  unfold output
  rw [run_pad]
  simp [pad]

end LayeredProgram

namespace Growing

/-- A program with `S` states as one with `T ≥ S` states. -/
def Program.pad {S T : ℕ} (h : S ≤ T) : (n : ℕ) → Program S n → Program T n
  | 0, b => b
  | _ + 1, F => LayeredProgram.pad h F

theorem output_pad {S T : ℕ} (hS : 0 < S) (h : S ≤ T) (n : ℕ) (F : Program S n) (x : Attribute n) :
    output (Nat.lt_of_lt_of_le hS h) n (Program.pad h n F) x = output hS n F x := by
  cases n with
  | zero => rfl
  | succ t => exact LayeredProgram.output_pad h F ⟨0, hS⟩ _ _

/-- Every program of a positive width at most `width` is one of the problem's programs at `n`. -/
theorem exists_program_of_le_width {S n : ℕ} (hS : 0 < S) (h : S ≤ width) (F : Program S n) :
    ∃ G : (programs n).Desc, ∀ x, (programs n).eval G x = !output hS n F x :=
  ⟨Program.pad h n F, fun x => by
    show (!output width_pos n (Program.pad h n F) x) = _
    rw [← output_pad hS h n F x]⟩

end Growing
end AdvancedEncryption.PE.BranchingProgram
