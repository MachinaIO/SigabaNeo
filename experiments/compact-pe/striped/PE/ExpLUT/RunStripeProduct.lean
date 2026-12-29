import PE.ExpLUT.RunStripePack
import PE.ExpLUT.RunStripeImport
import PE.ExpLUT.RunStripeExport
import PE.ExpLUT.RunStripeUnit
import PE.ExpLUT.RunStripeInverse
import PE.ExpLUT.RunStripeSchedule

/-! # Transfer all slots of a column in and out of the product loop -/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

theorem move_stripe : TransferSpec :=
  transfers (import_stripe pack_stripe) unit_stripe (export_stripe pack_stripe)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
