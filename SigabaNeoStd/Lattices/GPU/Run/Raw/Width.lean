import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.Lattices.GPU.Run.Raw.IO

namespace SigabaNeo.Lattices.GPU.Raw
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

/-! Both copy and gather compile the descriptor-width test to this
two-way branch. The caller proves only the two actual memory operations. -/

theorem eqWidth {w : ℕ} (hw : w = 4 ∨ w = 8) :
    (if (u w).toNat % 2^32 = (4:UInt64).toNat % 2^32 then (1:UInt64) else 0) =
      (if w = 4 then 1 else 0) := by rcases hw with rfl|rfl <;> rfl

theorem widthBranch {T : Type} {P : Machine T} {t : T} {s : Thread}
    {w pc flag : ℕ} {ρ σ : SymRegs} {C : List PInstr} {R W : Loc → Prop} {M N : Mem}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : w = 4 ∨ w = 8)
    (test : look ρ flag = some (if w = 4 then 1 else 0))
    (hi : C[pc]? = some (some (flag,true),.bra (pc+2)))
    (h₁ : C[pc+1]? = some (none,.bra (pc+4)))
    (h₂ : C[pc+3]? = some (none,.bra (pc+5)))
    (free : ∀ l, W l → ¬R l)
    (narrow : w = 4 → ∀ a, Abs a (pc+2) ρ →
      ∃ b, Lane P t R M N a b W ∧ Abs b (pc+3) σ)
    (wide : w = 8 → ∀ a, Abs a (pc+4) ρ →
      ∃ b, Lane P t R M N a b W ∧ Abs b (pc+5) σ) :
    ∃ z, Lane P t R M N s z W ∧ Abs z (pc+5) σ := by
  rcases hw with h4|h8
  · rw [ite_eq_left h4] at test
    obtain ⟨a,r,ha⟩ := taken (R := R) (M := M) (N := N) h hc hi test (by decide)
    obtain ⟨b,r',hb⟩ := narrow h4 a ha
    obtain ⟨z,r'',hz⟩ := branch (R := R) (M := M) (N := N) hb hc h₂ rfl
    exact ⟨z,r.before (r'.after r'' free),hz⟩
  · rw [ite_eq_right (by omega)] at test
    obtain ⟨a,r,ha⟩ := fall (R := R) (M := M) (N := N) h hc hi test
    obtain ⟨b,r',hb⟩ := branch (R := R) (M := M) (N := N) ha hc h₁ rfl
    obtain ⟨z,r'',hz⟩ := wide h8 b hb
    exact ⟨z,r.before (r'.before r''),hz⟩

end SigabaNeo.Lattices.GPU.Raw
