import PE.ExpLUT.Practical.Proofs
import PE.ExpLUT.Practical.Width

namespace AdvancedEncryption.ExpLUT.Practical

def smallInstance : Instance :=
  ⟨small, small_algOK, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, small_width⟩

def smallNoisyInstance : Instance :=
  ⟨smallNoisy, smallNoisy_algOK, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, smallNoisy_width⟩

def calendarInstance : Instance :=
  ⟨calendar, calendar_algOK, by decide +kernel, by decide +kernel,
    by decide +kernel, rfl, calendar_width⟩

end AdvancedEncryption.ExpLUT.Practical
