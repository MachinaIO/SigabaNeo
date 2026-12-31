import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootHeaderLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reciprocal
import SigabaNeoStd.GPU.PTX.Block.Choice

/-!
# Every valid reciprocal of the two normalized moduli
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 900000

theorem reciprocal_exists (a : Bool) :
    ∃ r, Lachesis.Float.Holds .rcp false [(divisor a).toNat] r := by
  cases a
  · exact ⟨_,Reciprocal.main_exists⟩
  · exact ⟨_,Reciprocal.aux_exists⟩

theorem reciprocal_near {a : Bool} {r : ℕ}
    (h : Lachesis.Float.Holds .rcp false [(divisor a).toNat] r) :
    r = mid a - 1 ∨ r = mid a ∨ r = mid a + 1 := by
  cases a
  · exact Reciprocal.main_only h
  · exact Reciprocal.aux_only h

/-- The two kernels use the same input bits for the seed. A continuation
must handle all the rounded values permitted by PTX. -/
theorem reciprocal {T : Type} {P : Machine T} {t : T} {R W : WriteSet} {M N : Mem}
    {H : Thread → Prop} {z : Thread} {ρ : SymRegs} {C : List PInstr} {pc d i : ℕ}
    (a : Bool) (h : Abs z pc ρ) (code : (P.env t).code = C)
    (atRcp : C[pc]? = some (none,.approx .rcp false d [.reg i]))
    (value : look ρ i = some (divisor a))
    (next : ∀ r, (r = mid a - 1 ∨ r = mid a ∨ r = mid a + 1) →
      ∀ y, Abs y (pc+1) ((d,u r) :: ρ) → Choice.Path P t R M N H y W) :
    Choice.Path P t R M N H z W := by
  refine .rcp h.1 (by rw [code,h.2.1]; exact atRcp)
    (by exact h.2.2 i _ value) (reciprocal_exists a) ?_
  intro r hr
  have small : (u r).toNat = r := toNat_ofNat_lt (hr.1.trans (by decide))
  have step := h.set d (u r)
  rw [small] at step
  exact next r (reciprocal_near hr) _ step

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots
