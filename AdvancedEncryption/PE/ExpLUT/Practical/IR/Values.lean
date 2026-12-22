import PE.ExpLUT.Practical.IR.Semantics
import PE.ExpLUT.Practical.IR.Protocol
import PE.ExpLUT.Practical.FiniteInstances
import PE.ExpLUT.Practical.ColumnRetry
import PE.ExpLUT.Practical.Reliability.FastKey

/-! Shape-indexed values and the interpretation of parameter expressions. Width, attempt counts and matrix dimensions are fixed before the bit tapes are read. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

/-- Shape specialization retains the two ordered CRT bases, even if
two concrete parameters happen to have equal lengths. -/
def extent (p : Params) : Dim → ℕ
  | .one => 1
  | .two => 2
  | .bar => p.mBar
  | .anchor => p.mB
  | .gadget => p.tau
  | .row => m p
  | .helpers => helpers p
  | .inputs => p.ell*m p
  | .companions => companions p
  | .key => p.keyLength

def primes (p : Params) : Basis → List ℕ
  | .narrow => p.qPrimes
  | .wide => p.qPrimes ++ p.pPrimes

def polynomial (p : Params) : Basis → Type
  | .narrow => R p
  | .wide => Big p

def concrete (p : Params) : Model where
  leaf
    | .bit => Bool
    | .pk => PK p
    | .key => Key p
    | .ct => CT p
    | .attr => Attr p
    | .predicate => FinitePE.BP p
    | .targets => Fin p.W → Input p
    | .columns => Fin p.W → Column p
    | .phase => RingOf p
    | .poly q => polynomial p q
    | .vec q d => Fin (extent p d) → polynomial p q
    | .mat q d e => Fin (extent p d) → Fin (extent p e) → polynomial p q
    | .publicRows => Mat p
    | .cipherRow => ℕ → R p
    | .unit | .pair .. => Empty

/-- The graph is fixed. These compile-time policies fix the number
of reserved attempts and the transform used inside SamplePre. -/
inductive Sampling where
  | plain
  | indexed (profile : Extension.Profile) (extra : ℕ)
  | retry (profile : Extension.Profile) (attempts : ℕ)
  | radix (profile : Extension.Profile) (logHalf attempts extra : ℕ)

def Sampling.bits (p : Params) : Sampling → ℕ
  | .plain => keyBits p
  | .indexed _ e => Extension.allocated p e
  | .retry _ r => ColumnRetry.allocation p r
  | .radix _ _ r e => Extension.tapeBits (Extension.slots p) (ColumnRetry.region p r) e

structure Config (p : Params) where
  fit : Fits p
  profile : SpectralSampler.Profile p
  tables : Tables p
  sampling : Sampling
  allow : Trap p → Bool := fun _ => true

def Config.bits (c : Config p) : ExpLUTIR.Stage → ℕ
  | .setup => setupBits p
  | .keyGen => c.sampling.bits p
  | .enc => encBits p
  | .dec => 0

abbrev Value (p : Params) := (concrete p).Value

theorem master_type : Value p .master = (PK p × Trap p) := rfl
theorem public_type : Value p .publicFields = PK p := rfl
theorem errors_type : Value p .errors = CT p := rfl
theorem dec_type : Value p .decIn = ((PK p × Key p × CT p) × FinitePE.BP p) := rfl

end
end AdvancedEncryption.ExpLUT.Practical.IR
