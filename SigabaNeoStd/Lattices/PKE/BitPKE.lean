import SigabaNeoStd.Primitives.PublicKeyEncryption
import SigabaNeoStd.Lattices.PKE.BitPKE.Parameters
import SigabaNeoStd.Lattices.Schedules
import SigabaNeoStd.Oracles.RandomOracle

/-!
# A one-bit problem with exponential IND-CPA security

An implementation may use the listed random oracle. Both its public queries and
those of the adversary share the same history. The primitive itself makes no
choice of oracle, parameter schedule or assumption; `BitPKE` names the frozen
`LWE` assumption family over `LWESchedule` without fixing a problem-local
`strength` bound, delegating premise eligibility to `AssumptionLedger`.
-/

namespace SigabaNeo.Lattices.PKE

open SigabaNeo.Primitives
open SigabaNeo.DSL SigabaNeo.Oracles BitPKE
open SigabaNeo.Lattices.Schedules (LWESchedule)

/-- Exact decryption at every index and a squared-advantage target of `2^κ`. -/
sigaba problem BitPKE : PublicKeyEncryption where
  Msg := Bool
  PK SK CT := ?
  implementation := ?
  Correct.δ := 0
  INDCPA.t := growth(2 ^ κ)
  assumptions
    DLWE (θ : LWESchedule) := Lattices.LWE
      p := θ.params κ
  oracles
    RO := RandomOracle
      ℓ := matrixBits

example (θ : LWESchedule) (n : ℕ) :
    (BitPKE.assumptions 0).problem θ n = (Lattices.LWE (θ.params n)).problem :=
  rfl

end SigabaNeo.Lattices.PKE
