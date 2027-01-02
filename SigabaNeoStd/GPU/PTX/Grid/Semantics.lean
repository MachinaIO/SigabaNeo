import SigabaNeoStd.GPU.PTX.Grid.Order

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

/-- The ABI and decoder are identical to ptxSemantics. Grounded restricts
the admitted executions quantified over by safety and readback. -/
def semantics : RelationalSemantics PtxProgram where
  decode := decodePtx
  Terminates := fun prog launch params numIn numOut inViews inAligns coins
                    outSizes outAligns scratchBytes allowedAliases status outViews =>
    ∃ cfg : PtxLaunchConfig,
      launch = some cfg ∧
      cfg.gridX.toNat > 0 ∧ cfg.gridY.toNat > 0 ∧ cfg.gridZ.toNat > 0 ∧
      cfg.blockX.toNat > 0 ∧ cfg.blockY.toNat > 0 ∧ cfg.blockZ.toNat > 0 ∧
      ∀ (L : PtxHeapLayout numIn numOut),
        AdmissiblePtxLayout params.length (fun i => (inViews i).size) inAligns
          outSizes outAligns scratchBytes coins.size allowedAliases L →
        ∀ (initScratch : ℕ → Option (Fin 256)) (initOut : Fin numOut → ℕ → Option (Fin 256)),
          let ℓ := abiLaunch cfg params inViews coins outSizes scratchBytes L initScratch initOut
          ℓ.Admits prog.decoded ∧ Executes (ℓ.prog prog.decoded) outSizes status outViews

end PtxSym.Grid
