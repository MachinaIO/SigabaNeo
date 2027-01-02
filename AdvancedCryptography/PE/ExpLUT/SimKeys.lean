import PE.ExpLUT.HybView
import PE.ExpLUT.SimTrap
import PE.ExpLUT.Laws
import SigabaNeoStd.Lattices.BinarySampler

/-! Binary programming in the simulated view has entry norm at most one. -/

namespace AdvancedCryptography.ExpLUT

open SigabaNeo.Lattices Matrix

variable {R : Type} [CommRing R] {S : Setting R} {Wb J Pos : Type}

/-- The programming matrices of `zr` are binary: entries of norm at most `‖1‖`, so
`matBnd_simKey` bounds `R̂_F` by `(stepBound S 1 1 1)^[T] 1` when `‖1‖ ≤ 1`. -/
theorem progBnd_progOf (N : NormSpec S) (h1 : N.nrm 1 ≤ 1) (zr : PrI S Pos → Wb → Bool) :
    ProgBnd (N := N) (progOf (J := J) zr) 1 1 := by
  have hb : ∀ b : Bool, N.nrm (bitVal b : R) ≤ 1 := by
    intro b; cases b
    · simp [bitVal, N.nrm_zero]
    · simpa [bitVal] using h1
  exact ⟨fun t i j => hb _, fun i j => hb _, fun t d i j => hb _, fun t d i j => hb _⟩

end AdvancedCryptography.ExpLUT
