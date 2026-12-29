import PE.ExpLUT.RunStripeLanes
import PE.ExpLUT.RunStripeStart
import PE.ExpLUT.RunStripeLoad
import PE.ExpLUT.RunStripeFold
import PE.ExpLUT.RunStripeSlide
import PE.ExpLUT.RunStripeSetup

/-! # Verified execution of the interleaved convolution and setup -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

theorem run_grid : GridSpec := grid_of_ticks init_grid load_grid fold_grid

theorem run_config : ConfigSpec := configure_grid slide_grid

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
