import PE.ExpLUT.Practical.Correctness.FourPrograms
import PE.ExpLUT.Practical.Reliability.Closed

/-! Executable gate file generators and exact joint laws for the eight public finite configurations. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

def smallPEFiles := emit small_fits smallInitialized Tables.small_ok Cached.classical
def smallPERequest : Files := supply small_fits smallInitialized Tables.small_ok Cached.classical

theorem smallPE_generated (u : Builder) :
    Generated u small_fits smallPERequest smallPEFiles smallPE :=
  sourced_original small_fits smallInitialized Tables.small_ok u small_safe

def noisyPEFiles := emit noisy_fits noisyInitialized Tables.noisy_ok Cached.classical
def noisyPERequest : Files := supply noisy_fits noisyInitialized Tables.noisy_ok Cached.classical

theorem noisyPE_generated (u : Builder) :
    Generated u noisy_fits noisyPERequest noisyPEFiles noisyPE :=
  sourced_original noisy_fits noisyInitialized Tables.noisy_ok u noisy_safe

def calendarPEFiles := emit calendar_fits calendarInitialized Tables.calendar_ok Cached.classical
def calendarPERequest : Files := supply calendar_fits calendarInitialized Tables.calendar_ok Cached.classical

theorem calendarPE_generated (u : Builder) :
    Generated u calendar_fits calendarPERequest calendarPEFiles calendarPE :=
  sourced_original calendar_fits calendarInitialized Tables.calendar_ok u calendar_safe

def small23Files := emit small_fits smallInitialized Tables.small_ok (.retry Extension.short 23)
def small23Request : Files := supply small_fits smallInitialized Tables.small_ok (.retry Extension.short 23)

theorem small23_generated (u : Builder) :
    Generated u small_fits small23Request small23Files ColumnRetry.small23 :=
  sourced small_fits smallInitialized Tables.small_ok (.retry Extension.short 23) u small_safe

def noisy23Files := emit noisy_fits noisyInitialized Tables.noisy_ok (.retry Extension.short 23)
def noisy23Request : Files := supply noisy_fits noisyInitialized Tables.noisy_ok (.retry Extension.short 23)

theorem noisy23_generated (u : Builder) :
    Generated u noisy_fits noisy23Request noisy23Files ColumnRetry.noisy23 :=
  sourced noisy_fits noisyInitialized Tables.noisy_ok (.retry Extension.short 23) u noisy_safe

def calendarFivePEFiles := emit calendar_fits calendarInitialized Tables.calendar_ok (.indexed Extension.long 4)
def calendarFivePERequest : Files := supply calendar_fits calendarInitialized Tables.calendar_ok (.indexed Extension.long 4)

theorem calendarFivePE_generated (u : Builder) :
    Generated u calendar_fits calendarFivePERequest calendarFivePEFiles Extension.calendarFivePE :=
  sourced calendar_fits calendarInitialized Tables.calendar_ok (.indexed Extension.long 4) u calendar_safe

def calendar23Files := emit calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 23)
def calendar23Request : Files := supply calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 23)

theorem calendar23_generated (u : Builder) :
    Generated u calendar_fits calendar23Request calendar23Files ColumnRetry.calendar23 :=
  sourced calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 23) u calendar_safe

def calendar64Files := emit calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 64)
def calendar64Request : Files := supply calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 64)

theorem calendar64_generated (u : Builder) :
    Generated u calendar_fits calendar64Request calendar64Files ColumnRetry.calendar64 :=
  sourced calendar_fits calendarInitialized Tables.calendar_ok (.retry Extension.long 64) u calendar_safe

#print axioms smallPE_generated
#print axioms noisyPE_generated
#print axioms calendarPE_generated
#print axioms small23_generated
#print axioms noisy23_generated
#print axioms calendarFivePE_generated
#print axioms calendar23_generated
#print axioms calendar64_generated

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
