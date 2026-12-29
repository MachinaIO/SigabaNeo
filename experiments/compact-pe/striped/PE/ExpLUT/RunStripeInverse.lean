import PE.ExpLUT.RunStripeTransfers

/-! # Inverse transform after the striped pointwise products -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit

/-- The outer inverse schedule works for any grid exported at offset `24N`. -/
theorem inverse_stripe : InverseSpec := by
  intro D κ p e u f v ready grid zero
  obtain ⟨inv, passStep, invGrid, _⟩ :=
    altPass (κ := κ) (u := u) ready true (src := 24) (dst := 8)
      (by decide) (by decide) rfl rfl (by decide) f v grid zero
  have reserve := ready.reserve
  have wipeStep := altWipe (κ := κ) (u := u) (b := 52) (sz := .mul 3 "N")
    (n := 3 * D.N) ready.k ready.n (by simp [Size.eval, ready.n])
    (by omega) inv
  let cleared := altWiped inv (52 * D.N) (3 * D.N)
  -- The inverse grid ends at 16N, before the area cleared for the scatter.
  have kept : GridHas p cleared (8 * D.N) (trans p true v) := by
    intro k hk t ht
    have slot := altSlot_bound ready hk ht
    unfold cleared
    rw [altWiped, ite_eq_right (by omega)]
    exact invGrid k hk t ht
  have zeroed : Has cleared (52 * D.N) (3 * D.N) (fun _ => 0) := by
    intro i hi
    unfold cleared
    rw [altWiped, ite_eq_left (by omega)]
  obtain ⟨scattered, scatterStep, spreadData, _⟩ :=
    altScatter (κ := κ) (u := u) ready cleared _ kept zeroed
  obtain ⟨folded, reduceStep, foldedData, _⟩ :=
    altReduce3 (κ := κ) (u := u) ready scattered _ spreadData
  obtain ⟨g, normalizeStep, output, _⟩ :=
    altNormalizeSteps (κ := κ) (u := u) ready folded _ foldedData
  exact ⟨g, passStep.cons (wipeStep.cons (scatterStep.cons (reduceStep.cons normalizeStep))), output⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
