import PE.ExpLUT.RunStripeFeed
import PE.ExpLUT.RunStripeRotate
import PE.ExpLUT.RunStripeDeposit
import PE.ExpLUT.RunStripeStage
import PE.ExpLUT.RunStripeEmit
import PE.ExpLUT.RunStripeGrid
import PE.ExpLUT.RunStripeTransform

/-! # The streamed transform on the scratch bank -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

theorem run_transform : TransformSpec :=
  transform_runs (rotate_grid feed_grid) save_grid stage_grid

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
