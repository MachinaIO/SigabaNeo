import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootPowerAux
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootPowerMain

/-!
# The table entry computed by the roots kernel

Thread `i` of `roots_kernel` reaches line 14 for the auxiliary prime and line
45 for the main prime with the exponent `i` of the forward table or `2048 - i`
of the inverse table in register 15. Both power loops join at line 75 with the
table entry in register 19 and the header registers unchanged.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

theorem powers {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem} {i : ℕ}
    (hc : (P.env t).code = roots_kernel.body) (hw : (P.env t).window = 0) (hi : i < 1024)
    (aux inv : Bool) (ptr : UInt64) :
    let exp := if inv then 2048-i else i
    let ρ : SymRegs := [(6,ptr),(10,u i),(11,if inv then 1 else 0),(16,if aux then 1 else 0),
      (17,if aux then 0 else 1)]
    let w := if aux then Transform.auxTable.entry (!inv) i else Transform.mainTable.entry (!inv) i
    ∀ a, Abs a (if aux then 14 else 45) ((15,u exp)::ρ) →
      ∃ z, Lane P t R M N a z blank ∧ Abs z 75 ((19,u w)::ρ) := by
  intro exp ρ w a ha
  have hk : exp < 2^32 := by
    unfold exp
    split <;> omega
  have he : (if (!inv) = true then i else 2048-i) = exp := by
    unfold exp
    cases inv <;> rfl
  cases aux
  · have hv : w = Transform.power 2013265921 1340477990 exp := by
      unfold w
      rw [← he]
      rfl
    rw [hv]
    exact Main.power (R := R) (M := M) (N := N) ha hc hw hk
  · have hv : w = Transform.power 1811939329 1154101769 exp := by
      unfold w
      rw [← he]
      rfl
    rw [hv]
    exact Aux.power (R := R) (M := M) (N := N) ha hc hw hk

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
