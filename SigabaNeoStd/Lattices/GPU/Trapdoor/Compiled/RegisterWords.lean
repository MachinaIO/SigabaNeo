import SigabaNeoStd.GPU.PTX.Block.Forward
import SigabaNeoStd.GPU.PTX.Block.Symbolic

/-!
# Reconnecting unbounded instruction results to the live 64-bit registers
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Straight

theorem knownAbs {s : Thread} {ρ : SymRegs} {pc : ℕ}
    (safe : s.fault = false) (loc : s.pc = pc)
    (h : Known s 0 (ρ.map fun p => (p.1,p.2.toNat))) : Abs s pc ρ := by
  refine ⟨safe,loc,?_⟩
  intro r v eq
  induction ρ with
  | nil => cases eq
  | cons p ρ ih =>
    obtain ⟨d,z⟩ := p
    rw [List.map_cons,Known,Nat.zero_add] at h
    rw [look] at eq
    cases hd : Nat.beq d r <;> rw [hd] at eq
    · exact ih h.2 eq
    · have he : d = r := Nat.eq_of_beq_eq_true hd
      have hv : z = v := Option.some.inj eq
      exact he ▸ hv ▸ h.1

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
