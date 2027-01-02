import SigabaNeoStd.Lattices.GPU.Runtime.Emitted

namespace SigabaNeo.Lattices.GPU.Runtime
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-! Consecutive instructions with a memory invariant at loop boundaries. -/
variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem} {i n : ℕ}

theorem loopMemory (head : ℕ → Thread) (valid : ℕ → Mem → Prop) (lo : i ≤ n)
    (start : valid i M)
    (step : ∀ j, i ≤ j → j < n → ∀ A, valid j A → ∃ B,
      Through P t R W A (head j) B (head (j+1)) ∧ valid (j+1) B) :
    ∃ B, Through P t R W M (head i) B (head n) ∧ valid n B := by
  suffices ∀ k, i ≤ k → k ≤ n → ∃ B, Through P t R W M (head i) B (head k) ∧ valid k B from
    this n lo le_rfl
  intro k
  induction k with
  | zero => intro h _;rw [show 0 = i by omega];exact ⟨M,fun s l => ⟨s,Segment.refl,l⟩,start⟩
  | succ k ih =>
    intro h b
    by_cases e : i = k+1
    · rw [← e];exact ⟨M,fun s l => ⟨s,Segment.refl,l⟩,start⟩
    obtain ⟨A,run,hA⟩ := ih (by omega) (by omega)
    obtain ⟨B,more,hB⟩ := step k (by omega) b A hA
    exact ⟨B,run.chain more,hB⟩

end SigabaNeo.Lattices.GPU.Runtime
