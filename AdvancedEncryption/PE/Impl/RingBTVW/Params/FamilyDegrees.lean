import PE.Impl.RingBTVW.Params.Family
import SigabaNeoStd.Machines.Prog.FamilyCost

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo

theorem scaleUpper : PolyCost scale 1 :=
  ⟨2, fun n => by simpa only [pow_one] using scale_le n⟩

theorem ringUpper : PolyCost degree 4 := by
  rw [show degree = (fun n => 2^36*(scale n)^4) from funext degree_eq]
  exact (PolyCost.const _).mul (scaleUpper.pow 4)

theorem widthUpper : PolyCost modulusBits 2 := by
  rw [show modulusBits = (fun n => 2^27*(scale n)^2) from funext modulusBits_eq]
  exact (PolyCost.const _).mul (scaleUpper.pow 2)

theorem columnsUpper : PolyCost columns 6 := by
  rw [show columns = (fun n => 2^65*(scale n)^6) from funext columns_eq]
  exact (PolyCost.const _).mul (scaleUpper.pow 6)

theorem digitsUpper : PolyCost digits 2 := widthUpper.add (PolyCost.const 1)

end AdvancedEncryption.RingBTVW.Family
