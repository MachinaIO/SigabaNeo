import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetResidue

/-!
# The four digit reductions of the output loop of `gadget_kernel`

An iteration of the output loop at instructions 5092 to 5174 loads four digits and reduces
each modulo 2013265921 with the code of `Residue.segment`.

* Instructions 5093 to 5105 reduce register 4530 into register 4543.
* Instructions 5116 to 5128 reduce register 4547 into register 4560.
* Instructions 5135 to 5147 reduce register 4564 into register 4577.
* Instructions 5154 to 5166 reduce register 4581 into register 4594.

Each site takes a lane that holds the word of a digit of magnitude at most 1024 in its
source register to the next store, with the digit modulo 2013265921 in its result register
and every register outside the thirteen it writes kept.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {d : ℤ} {ρ : SymRegs}

theorem code₀ : Code gadget_kernel.body 5093 4530 := rfl

theorem code₁ : Code gadget_kernel.body 5116 4547 := rfl

theorem code₂ : Code gadget_kernel.body 5135 4564 := rfl

theorem code₃ : Code gadget_kernel.body 5154 4581 := rfl

theorem runs₀ : Runs 4530 := fun _ => ⟨_,rfl,rfl⟩

theorem runs₁ : Runs 4547 := fun _ => ⟨_,rfl,rfl⟩

theorem runs₂ : Runs 4564 := fun _ => ⟨_,rfl,rfl⟩

theorem runs₃ : Runs 4581 := fun _ => ⟨_,rfl,rfl⟩

/-- Instructions 5093 to 5105 on a thread. -/
theorem reduce₀ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (fault : s.fault = false) (at_pc : s.pc = 5093) (ha : s.regs 4530 = some (ofInt 64 d)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = 5106 ∧
      z.regs 4543 = some (d % 2013265921).toNat ∧
      ∀ r, r ≤ 4530 ∨ 4543 < r → z.regs r = s.regs r :=
  run runs₀ hc code₀.read hd fault at_pc ha

/-- Instructions 5116 to 5128 on a thread. -/
theorem reduce₁ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (fault : s.fault = false) (at_pc : s.pc = 5116) (ha : s.regs 4547 = some (ofInt 64 d)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = 5129 ∧
      z.regs 4560 = some (d % 2013265921).toNat ∧
      ∀ r, r ≤ 4547 ∨ 4560 < r → z.regs r = s.regs r :=
  run runs₁ hc code₁.read hd fault at_pc ha

/-- Instructions 5135 to 5147 on a thread. -/
theorem reduce₂ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (fault : s.fault = false) (at_pc : s.pc = 5135) (ha : s.regs 4564 = some (ofInt 64 d)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = 5148 ∧
      z.regs 4577 = some (d % 2013265921).toNat ∧
      ∀ r, r ≤ 4564 ∨ 4577 < r → z.regs r = s.regs r :=
  run runs₂ hc code₂.read hd fault at_pc ha

/-- Instructions 5154 to 5166 on a thread. -/
theorem reduce₃ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (fault : s.fault = false) (at_pc : s.pc = 5154) (ha : s.regs 4581 = some (ofInt 64 d)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = 5167 ∧
      z.regs 4594 = some (d % 2013265921).toNat ∧
      ∀ r, r ≤ 4581 ∨ 4594 < r → z.regs r = s.regs r :=
  run runs₃ hc code₃.read hd fault at_pc ha

/-- Instructions 5093 to 5105 on a list of 64-bit registers. -/
theorem abs₀ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (hρ : ∀ e ∈ ρ, e.1 ≤ 4530 ∨ 4543 < e.1)
    (ha : look ρ 4530 = some (UInt64.ofNat (ofInt 64 d))) (hs : Abs s 5093 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 5106 ((4543,UInt64.ofNat (d % 2013265921).toNat)::ρ) :=
  abs runs₀ hc code₀.read hd hρ ha hs

/-- Instructions 5116 to 5128 on a list of 64-bit registers. -/
theorem abs₁ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (hρ : ∀ e ∈ ρ, e.1 ≤ 4547 ∨ 4560 < e.1)
    (ha : look ρ 4547 = some (UInt64.ofNat (ofInt 64 d))) (hs : Abs s 5116 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 5129 ((4560,UInt64.ofNat (d % 2013265921).toNat)::ρ) :=
  abs runs₁ hc code₁.read hd hρ ha hs

/-- Instructions 5135 to 5147 on a list of 64-bit registers. -/
theorem abs₂ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (hρ : ∀ e ∈ ρ, e.1 ≤ 4564 ∨ 4577 < e.1)
    (ha : look ρ 4564 = some (UInt64.ofNat (ofInt 64 d))) (hs : Abs s 5135 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 5148 ((4577,UInt64.ofNat (d % 2013265921).toNat)::ρ) :=
  abs runs₂ hc code₂.read hd hρ ha hs

/-- Instructions 5154 to 5166 on a list of 64-bit registers. -/
theorem abs₃ (hc : (P.env t).code = gadget_kernel.body) (hd : -1024 ≤ d ∧ d ≤ 1024)
    (hρ : ∀ e ∈ ρ, e.1 ≤ 4581 ∨ 4594 < e.1)
    (ha : look ρ 4581 = some (UInt64.ofNat (ofInt 64 d))) (hs : Abs s 5154 ρ) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z 5167 ((4594,UInt64.ofNat (d % 2013265921).toNat)::ρ) :=
  abs runs₃ hc code₃.read hd hρ ha hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue
