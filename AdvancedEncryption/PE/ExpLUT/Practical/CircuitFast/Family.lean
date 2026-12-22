import PE.ExpLUT.Practical.CircuitFast.KeyCost

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
open CoinLoader.Gates Reliability BlockSampler
variable {A : ℕ → Params} {P : ∀ i, Profile (A i)} {f : ℕ → BlockSampler.Factors}
  {B : ℕ → Extension.Profile} {R E D : ℕ → ℕ}
  (H : ∀ i, FinitePE.Fits (A i))
  (w : PolyCost D 0)
  (width : PolyCost (fun i => profileBits (P i)) d)
  (depth : PolyCost (fun i => (A i).tMax) d)
  (z : ∀ i, Initialized (P i) (f i)) (rt : ∀ i, Roots (P i))
  (step : PolyCost (fun i => (B i).step.size) d)
  (cut : PolyCost (fun i => (B i).cutoff.size) d)
  (retry : PolyCost R d) (extra : PolyCost E d)
include width depth rt step cut retry extra

include w in
theorem publicFamily :
    Bounds.Family H (fun i => bitsNeeded (A i) (R i) (E i))
      (fun i => keyCost (A i) (publicWidth (P i)) (D i) (B i) (R i) (E i))
      (fun i => runKey (D i) (z i) (B i) (R i) (E i)) (4*d) := by
  exact Growth.keyFamily H w (Bounds.publicPoly H width) depth (Bounds.spanPoly step cut) retry extra
    (fun i => (publicWidths (H i) (z i) (rt i)).1)
    (fun i => (publicWidths (H i) (z i) (rt i)).2) z

open Correctness
/-- Use the public radix-two geometry. Fits bounds n independently of the
family index, so even the unshared butterfly cones have bounded depth. -/
theorem coreFamily (init : ∀ i, Initialized (P i) factors)
    (len : ∀ i, (A i).n = 2^(D i+1))
    (safe : ∀ i, Safe (A i))
    (trap : ∀ i, (A i).sigmaT = trapdoorStdDev)
    (err : ∀ i, (A i).sigmaChi = 0 ∨ (A i).sigmaChi = 319/100) :
    Correctness.Family H (fun i => RadixTwo.core (D i) (P i) (generated (P i) factors (init i))
      (R i) (H i) (B i) (E i)) d :=
  assemble_family H safe trap err depth
    (fun i => RadixTwo.body (D i) (P i) (generated (P i) factors (init i))
      (R i) (H i) (B i) (E i)) (e := 4*d) le_rfl
    (publicFamily H (Growth.schedule H len) width depth init rt step cut retry extra)

end
end ExpLUTSaved.KeyNet.Fast
