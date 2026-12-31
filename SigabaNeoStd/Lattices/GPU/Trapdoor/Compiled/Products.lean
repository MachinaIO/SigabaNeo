import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Lift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Combine

/-!
# Device words before and after the public product

The one-component path uses the two lifted residues of a proposal.
The two-component path merges the primary products in the transform
domain before the single inverse transform.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform Lifting
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {w : ℕ} {src dst : Buffer} {heap : List Alloc} {v : Generated.Coordinates w}

namespace Lift

variable {p : ℕ → ℤ}

private theorem small {x : ℤ} {m : ℕ} : Recovery.residue x m < 2^32 := by
  unfold Recovery.residue Recovery.u32
  split <;> omega

theorem components (hw : w = 31) (h : Input src dst heap p)
    (hv : ∀ i, p i.val = v (outputOrder w i)) :
    ∃ d, decodeEntry liftArt = some d ∧ ∃ z,
      Result ((launch src dst heap).prog d) z ∧ ∀ i : Fin ((136+w)*1024),
        dst.initialized z.mem 4 i.val ((storedLow 2 2013265921 v (outputOrder w i)).toNat) ∧
        dst.initialized z.mem 4 (i.val+349184)
          ((storedLow 2 1811939329 v (outputOrder w i)).toNat) := by
  obtain ⟨z,ho⟩ := execute h
  refine ⟨_,lift_ptx_decoded,z,ho.finished,?_⟩
  intro i
  have hi : i.val < 171008 := by have := i.isLt;omega
  obtain ⟨t,ht⟩ := covers (x := 668) hi
  have h₀ : values p i.val < 2^32 := by
    rw [values,ite_eq_left (by omega : i.val < 349184)]
    exact small
  have h₁ : values p (i.val+349184) < 2^32 := by
    rw [values,ite_eq_right (by omega : ¬i.val+349184 < 349184)]
    exact small
  have hx := ho.read h₀ ⟨t,by intro l; rw [writes, ht];exact Or.inl⟩
  have hy := ho.read h₁ ⟨t,by intro l; rw [writes, ht];exact Or.inr⟩
  rw [values,ite_eq_left (by omega : i.val < 349184),hv i] at hx
  rw [values,ite_eq_right (by omega : ¬i.val+349184 < 349184),Nat.add_sub_cancel,hv i] at hy
  simp only [storedLow,show Lifting.components 2 = 1 by decide,↓reduceIte,Int.toNat_natCast]
  exact ⟨hx,hy⟩

end Lift

namespace Combine

variable {pub : Public w} {lo hi : Values}

theorem cached (h : Input src dst heap lo hi)
    (hl : ∀ i : Fin 1024, lo i.val = publicProduct pub (storedLow 256 2013265921 v) i)
    (hh : ∀ i : Fin 1024, hi i.val = publicProduct pub (storedHigh 256 2013265921 v) i) :
    ∃ d, decodeEntry combineArt = some d ∧ ∃ z,
      Result ((launch src dst heap).prog d) z ∧
      ∃ slots : Fin 1024 → ZMod 2013265921, mainTable.restore slots = ap 256 pub v ∧
        ∀ i, dst.initialized z.mem 4 i.val (slots i).val := by
  obtain ⟨z,ho⟩ := execute h
  refine ⟨_,combine_ptx_decoded,z,ho.finished,
    (fun i ↦ Transform.merge 256 (lo i.val) (hi i.val)),?_,?_⟩
  · rw [ap,ite_eq_right (by decide : ¬Lifting.components 256 = 1)]
    exact congrArg mainTable.restore (funext fun i => by rw [hl,hh])
  · intro i
    obtain ⟨t,he⟩ := covers (x := 4) i.isLt
    exact ho.read (i := i.val) (show values lo hi i.val < 2^32 from
      (Transform.merge _ _ _).val_lt.trans (by decide)) ⟨t,by rw [writes,he];exact fun _ => id⟩

end Combine
end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
