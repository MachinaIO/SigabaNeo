import PE.ExpLUT.Practical.Params
import PE.ExpLUT.Practical.Assumptions
import PE.ExpLUT.Practical.CompactSecurity
import PE.ExpLUT.Practical.SamplerError
import PE.ExpLUT.Practical.FixedPoint
import PE.ExpLUT.Practical.LDL
import PE.ExpLUT.Practical.IntegerLDL
import PE.ExpLUT.Practical.CDT
import PE.ExpLUT.Practical.PreimageSampling
import PE.ExpLUT.Practical.SpectralSampler
import PE.ExpLUT.Practical.BlockCDT
import PE.ExpLUT.Practical.BlockSampler
import PE.ExpLUT.Practical.Butterfly
import PE.ExpLUT.Practical.SchurRange
import PE.ExpLUT.Practical.ConcreteRange
import PE.ExpLUT.Practical.ConcreteSpectral
import PE.ExpLUT.Practical.ConcreteTV
import PE.ExpLUT.Practical.Reference
import PE.ExpLUT.Practical.LimbMass
import PE.ExpLUT.Practical.GeneratedAbort
import PE.ExpLUT.Practical.Comparison
import PE.ExpLUT.Practical.ScalarChecks
import PE.ExpLUT.Practical.GadgetChecks
import PE.ExpLUT.Practical.IndexedCore
import PE.ExpLUT.Practical.AnchorCutoff
import PE.ExpLUT.Practical.CosetTransfer
import PE.ExpLUT.Practical.GateProgram
import PE.ExpLUT.Practical.CircuitRecipe
import PE.ExpLUT.Practical.SlotsNTT
import PE.ExpLUT.Practical.RnsGadget
import PE.ExpLUT.Practical.Decompress
import PE.ExpLUT.Practical.Encoding
import PE.ExpLUT.Practical.Radix
import PE.ExpLUT.Practical.CompactCorrectness

/-! Practical parameters and conditional games for ExpLUT PE, independent of the
registry used by the asymptotic submission. -/
