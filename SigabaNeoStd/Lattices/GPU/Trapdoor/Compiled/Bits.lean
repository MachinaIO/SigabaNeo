import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeSubtract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Remainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Words

/-!
# The square-and-multiply loop in the public key kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

/-- The general subtract entry materializes the reduced base in register
11. The optimizer eliminates this load altogether for residues zero
and one, covered by their own entry shapes. -/
private def loadBase (a : ℕ) : PInstr → PInstr
  | (g,.alu .mov 11 [.imm 2]) => (g,.alu .mov 11 [.imm a])
  | i => i

def regular (a : ℕ) : KDecoded :=
  { subtract_kernel with body := subtract_kernel.body.map (loadBase a) }

variable {seed : ℕ}
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

theorem set_bit {b : UInt64} (h : Abs s 12 ρ) (hc : (P.env t).code = (regular seed).body)
    (hb : look ρ 12 = some b) (hlt : b = 0 ∨ b = 1) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 13 ((13,b)::ρ) := by
  exact bitTest (src := 12) h hc rfl hb hlt

theorem xor_bit {b : UInt64} (h : Abs s 14 ρ) (hc : (P.env t).code = (regular seed).body)
    (hb : look ρ 13 = some b) (hz : look ρ 14 = some 0) (hlt : b = 0 ∨ b = 1) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 15 ((15,b)::ρ) := by
  apply aluStep (o := .xor 1) (args := [.reg 13,.reg 14]) h hc rfl rfl
    [b.toNat,0] _ rfl
  · rcases hlt with rfl|rfl <;> rfl
  · simp [TState.val,h.2.2 _ _ hb,h.2.2 _ _ hz]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
