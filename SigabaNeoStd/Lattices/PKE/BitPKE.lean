import SigabaNeoStd.Primitives.PublicKeyEncryption
import SigabaNeoStd.Lattices.PKE.BitPKE.Parameters
import SigabaNeoStd.Oracles.RandomOracle

/-!
# A one-bit problem with exponential IND-CPA security

An implementation may use the listed random oracle. Both its public queries and
those of the adversary share the same history. The primitive itself makes no
choice of oracle, parameter schedule or assumption.
-/

namespace SigabaNeo.Lattices.PKE

open SigabaNeo.Primitives
open SigabaNeo.DSL SigabaNeo.Oracles BitPKE

/-- Exact decryption at every index and a squared-advantage target of `2^κ`. -/
sigaba problem BitPKE : PublicKeyEncryption where
  Msg := Bool
  PK SK CT := ?
  implementation := ?
  Correct.δ := 0
  INDCPA.t := growth(2 ^ κ)
  assumptions
    DLWE := Lattices.LWE
      p := parameters κ
      strength growth(2 ^ (32 * κ))
  oracles
    RO := RandomOracle
      ℓ := matrixBits

namespace BitPKE

noncomputable def dlwePremise : Premise BitPKE.registry :=
  BitPKE.premise.DLWE () Subst.identity (BitPKE.strength.DLWE ())

theorem premise_iff :
    dlwePremise.Holds ↔ Hard (fun κ ↦ (Lattices.LWE (parameters κ)).problem)
      growth(2 ^ (32 * κ)) := by
  change Hard (fun i ↦ (Lattices.LWE (parameters (Subst.identity.eval i))).problem) (growth(2 ^ (32 * κ))) ↔ _
  simp

end BitPKE
end SigabaNeo.Lattices.PKE
