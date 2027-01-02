import SigabaNeoStd.GPU.PTX.Block.Warps
import SigabaNeoStd.GPU.PTX.Sym

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Register invariants on both sides of a CTA or full-warp barrier. -/

variable {n : ℕ} {P : Machine (Threads n)} {c : Fin n} {y : State (Threads n)}

def Ready (P : Machine (Threads n)) (c : Fin n) (y : State (Threads n)) (sc : Block.Scope) :=
  ∀ t, blockOf c t → (y.thread t).fault = false ∧ reached (P.env t) (y.thread t) sc

abbrev Regs (n : ℕ) := Threads n → SymRegs

def At (c : Fin n) (x : State (Threads n)) (pc : ℕ) (ρ : Regs n) :=
  ∀ t, blockOf c t → Abs (x.thread t) pc (ρ t)

variable {pc : ℕ} {ρ : Regs n}

theorem At.resume (h : At c y pc ρ) : At c (advance y) (pc+1) ρ := by
  intro t ht
  have hs := h t ht
  exact ⟨hs.1,congrArg (·+1) hs.2.1,hs.2.2⟩

theorem At.cta {C : List PInstr} (h : At c y pc ρ) (code : ∀ t, (P.env t).code = C)
    (inst : C[pc]? = some (none,.bar (.imm 0) (.imm 0) .sync)) : Ready P c y .cta := by
  intro t ht
  exact ⟨(h t ht).1,by rw [reached,code,(h t ht).2.1,inst]⟩

theorem At.warp {C : List PInstr} (h : At c y pc ρ) (code : ∀ t, (P.env t).code = C)
    (inst : C[pc]? = some (none,.barWarp (.imm 4294967295))) : Ready P c y .warp := by
  intro t ht
  exact ⟨(h t ht).1,by rw [reached,code,(h t ht).2.1,inst]⟩

end PtxSym.Block
