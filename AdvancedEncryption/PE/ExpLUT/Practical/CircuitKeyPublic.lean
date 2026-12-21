import PE.ExpLUT.Practical.CircuitKeyInstances

/-! All three family bounds from public dimensions only. The exponential
factor in the conservative pivot estimate is constant across Fits layouts.
These bounds concern circuit and machine size, not generator running time. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet
open EncNet Net RingNet SigabaNeo SigabaNeo.Encode CoinLoader.Gates FinitePE
open CDT.Moving SpectralSampler PreimageSampling
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

namespace Bounds
variable {d : ℕ} {K M F : ℕ → ℕ}
local notation "cn" => PolyCost.const

variable {A : ℕ → Params} (H : ∀ i, FinitePE.Fits (A i))
    {P : ∀ i, Profile (A i)} {f : ℕ → BlockSampler.Factors}
    (w : PolyCost (fun i => profileBits (P i)) d)
    (t : PolyCost (fun i => (A i).tMax) d)
    (z : ∀ i, BlockSampler.Initialized (P i) (f i)) (roots : ∀ i, Roots (P i))

include H w
theorem publicPoly : PolyCost (fun i => publicWidth (P i)) d := by
  have h := dimensions H
  have pow : PolyCost (fun i => 3^(A i).mBar) 0 := by
    obtain ⟨b,e⟩ := h.left
    apply (cn (3^b)).mono
    intro i
    exact Nat.pow_le_pow_right (by decide) (by simpa only [pow_zero,mul_one] using e i)
  have c := cn 65
  have one := cn 1
  have v := (cn 64).add (w.add one)
  have e := (w.add v).add h.n
  have r := ((e.add e).add one).add h.tau
  have m := (w.max (r.add w)).add one
  exact (w.add (pow.mul (m.add c))).weaken (by simp)

include t z roots
theorem publicClassical (g : ℕ → BlockSampler.Factors) :
    Family H (fun i => keyBits (A i)) (fun i => bodyCost (A i) (publicWidth (P i)) (g i))
      (fun i => classicalRun (H i) (z i) (g i)) (3*d) :=
  classicalFamily H (publicPoly H w) t
    (fun i => (publicWidths (H i) (z i) (roots i)).1)
    (fun i => (publicWidths (H i) (z i) (roots i)).2) z g

variable {B : ℕ → Extension.Profile} {R : ℕ → ℕ}
  (s : PolyCost (fun i => (B i).step.size) d)
  (c : PolyCost (fun i => (B i).cutoff.size) d) (r : PolyCost R d)
include s c r
theorem publicIndexed :
    Family H (fun i => Extension.allocated (A i) (R i))
      (fun i => Indexed.work (A i) (publicWidth (P i)) (B i) (R i))
      (fun i => Indexed.run (H i) (z i) (B i) (R i)) (3*d) :=
  indexedFamily H (publicPoly H w) t (spanPoly s c) r
    (fun i => (publicWidths (H i) (z i) (roots i)).1)
    (fun i => (publicWidths (H i) (z i) (roots i)).2) z

theorem publicRetry :
    Family H (fun i => ColumnRetry.allocation (A i) (R i))
      (fun i => Indexed.retryWork (A i) (publicWidth (P i)) (B i) (R i))
      (fun i => Indexed.retryRun (H i) (z i) (B i) (R i)) (4*d) :=
  retryFamily H (publicPoly H w) t (spanPoly s c) r
    (fun i => (publicWidths (H i) (z i) (roots i)).1)
    (fun i => (publicWidths (H i) (z i) (roots i)).2) z

end Bounds

end
end ExpLUTSaved.KeyNet
