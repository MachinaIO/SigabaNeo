import PE.ExpLUT.Practical.CircuitFast.Guard
import PE.ExpLUT.Practical.CircuitFast.Outcomes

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
namespace Guard
open Bounds
theorem guardedFamily {D R E : ℕ → ℕ} {B : ℕ → Extension.Profile}
    {A : ℕ → Params} {P : ∀ i, Profile (A i)} {f : ℕ → BlockSampler.Factors}
    (H : ∀ i, FinitePE.Fits (A i))
    (w : PolyCost D 0)
    (width : PolyCost (fun i => profileBits (P i)) d)
    (t : PolyCost (fun i => (A i).tMax) d)
    (z : ∀ i, Initialized (P i) (f i)) (rt : ∀ i, Roots (P i))
    (step : PolyCost (fun i => (B i).step.size) d)
    (cut : PolyCost (fun i => (B i).cutoff.size) d)
    (r : PolyCost R d) (extra : PolyCost E d)
    {g : ∀ i, Trap (A i) → Bool} {v : ℕ}
    (plan : ∀ i, BitPlan (g i) v) :
    Family H (fun i => bitsNeeded (A i) (R i) (E i))
      (fun i => v+keyCost (A i) (publicWidth (P i)) (D i) (B i) (R i) (E i)+1)
      (fun i => guarded (g i) (runKey (D i) (z i) (B i) (R i) (E i))) (4*d) := by
  have k := publicPoly H width
  have a := tape H (((dimensions H).W.mul (r.mul (lengths H).2.1)).weaken (b:=d) (by simp)) extra
  have b := ((Growth.retryRows H w k t r).add (checked H)).add (PolyCost.const 1)
  have u := ((extensionWork H (spanPoly step cut) extra).add b).add (PolyCost.const 1)
  have v' := ((PolyCost.const v).add u).add (PolyCost.const 1)
  apply family H t (by omega) (a.weaken (by omega)) (v'.weaken (by simp;omega))
  intro i
  obtain ⟨l,o⟩ := publicWidths (H i) (z i) (rt i)
  exact beforeBody (H i) (plan i) (fastBody (H i) l o (z i) (D i) (B i) (R i) (E i))

theorem calendarFamily {R E : ℕ → ℕ} {B : ℕ → Extension.Profile}
    (step : PolyCost (fun i => (B i).step.size) d)
    (cut : PolyCost (fun i => (B i).cutoff.size) d)
    (r : PolyCost R d) (extra : PolyCost E d) :
    ∃ v, Family (fun _ => calendar_fits) (fun i => bitsNeeded calendar (R i) (E i))
      (fun i => v+keyCost calendar (publicWidth calendarProfile) 14 (B i) (R i) (E i)+1)
      (fun i => guarded allow (runKey 14 calendarInitialized (B i) (R i) (E i))) (4*d) := by
  obtain ⟨v,l⟩ := calendarNet
  exact ⟨v,guardedFamily (A:=fun _ => calendar) (P:=fun _ => calendarProfile) (g:=fun _ => allow)
    (fun _ => calendar_fits) (PolyCost.const 14) ((PolyCost.const _).weaken (Nat.zero_le d))
    ((PolyCost.const _).weaken (Nat.zero_le d)) (fun _ => calendarInitialized)
    (fun _ => calendarRoots) step cut r extra (fun _ => l)⟩
end Guard

end
end ExpLUTSaved.KeyNet.Fast
