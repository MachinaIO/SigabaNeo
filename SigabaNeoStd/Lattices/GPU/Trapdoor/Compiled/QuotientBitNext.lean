import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.QuotientBitSet

/-!
# Decrementing the quotient bit index and closing the loop
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {i : ℕ}

/-- Only the next index and the branch flag change. -/
def Stepped (c : Site) (s z : Thread) : Prop :=
  ∀ r, r ≠ c.next → r ≠ c.flag → z.regs r = s.regs r

/-- Entered after the update and also when the update is skipped. The
loop continues while the current index is positive. At index zero the
decrement wraps and the loop is left. -/
theorem next (code : Code c C) (hc : (P.env t).code = C) (hi : i < 256)
    (safe : s.fault = false) (line : s.pc = c.join) (cur : s.regs c.cur = some i) :
    ∃ z, Prefix P t R M N C s (if 0 < i then c.back else c.exit) z ∧
      z.regs c.next = some ((i+4294967295)%2^32) ∧ Stepped c s z := by
  have ne := code.distinct
  have sn : c.next ≠ c.flag := by have := code.next;unfold Site.flag;omega
  have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe line
  have h₁ := h₀.alu code.dec [i,4294967295] ((i+4294967295)%2^32) rfl
    (by simp [TState.val,cur]) rfl rfl
  have h₂ := h₁.alu code.test [i,0] (if 0 < i then 1 else 0) rfl
    (by simp [TState.val,TState.adv,TState.set,ne,cur]) rfl (positive hi)
  by_cases h : 0 < i
  · rw [ite_eq_left h]
    refine ⟨_,h₂.jump code.branch (by simp [Guard.eval,TState.val,TState.set,TState.adv,h]),?_,?_⟩
    · simp [TState.set,TState.adv,sn]
    · intro r a b
      simp [TState.set,TState.adv,a,b]
  · rw [ite_eq_right h]
    refine ⟨_,h₂.skip code.branch (by simp [Guard.eval,TState.val,TState.set,TState.adv,h]),?_,?_⟩
    · simp [TState.set,TState.adv,sn]
    · intro r a b
      simp [TState.set,TState.adv,a,b]

/-- While the loop continues the next index is the predecessor. -/
theorem pred (h : 0 < i) (hi : i < 256) : (i+4294967295)%2^32 = i-1 := by omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient.Bit
