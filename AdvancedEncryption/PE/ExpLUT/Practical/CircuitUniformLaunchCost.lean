import PE.ExpLUT.Practical.CircuitUniformLaunch

/-! One polynomial resource theorem for the project table convention.
Only raw public size hypotheses occur. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open RationalTape.Auto (Driver)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)
  (D : Driver)

structure RawGrowth (p : ℕ → Params) (turns depth : ℕ → ℕ)
    (s : ℕ → Schedule) (g : ℕ) : Prop where
  trap : PolyCost (fun i => Job.ratioBits (p i).sigmaT) g
  err : PolyCost (fun i => Job.ratioBits (p i).sigmaChi) g
  sigma : PolyCost (fun i => Job.ratioBits (p i).sigma) g
  roots : PolyCost turns g
  layers : PolyCost depth g
  rawBits : PolyCost (fun i => (s i).indexedParams.raw.size) g
  step : PolyCost (fun i => (s i).indexedParams.step.size) g
  cutoff : PolyCost (fun i => (s i).indexedParams.cutoff.size) g
  count : PolyCost (fun i => (s i).extra + (s i).retries) g

local notation "cn" => PolyCost.const
variable {p' : ℕ → Params} {P' : ∀ i, Profile (p' i)} {d' t' : ℕ → ℕ}
  (H : ∀ i, Fits (p' i)) (Z : ∀ i, Initialized (P' i) factors)
  (A : ∀ i, Matches (profileData (p' i) (d' i)) (P' i))
  (T : ∀ i, 0 < t' i) {s : ℕ → Schedule} (J : ℕ → StageId) {g : ℕ}

theorem auto_family (b : RawGrowth p' d' t' s g) :
    let M := fun i => maker (H i) (Z i) (A i) D (s i)
    let X := fun i => tape (p' i) (d' i) (t' i) (s i) (J i)
    let B := fun i => code (H i) (Z i) (A i) (t' i) (s i) (J i)
    PolyCost (fun i => (X i).length) g ∧
    Virtual.Charges (fun i => M i (X i).length) (6*g) D.degree ∧
    Assembler.Budget B (6*g*D.exponent) ∧
    ∀ i, Result (M i) (X i) (B i) (select (protocol (H i) (Z i) (T i) (s i)) (J i)) := by
  have q := Portable.Size.bounded H
    (fun p _ => Job.ratioBits ((p.betaG+1 : ℚ)*trapdoorStdDev))
  have w := D.resources H (fun i => ready (Z i) (A i)) (g := g)
    (X := fun i => job (Z i) (A i) (T i) (s i) (J i))
    ⟨b.trap,b.err,b.sigma,(cn (24*2^48).size).weaken (Nat.zero_le _),
      b.roots,b.layers,b.rawBits,b.step,b.cutoff,b.count,q.weaken (Nat.zero_le _),
      (cn (Job.ratioBits trapdoorStdDev)).weaken (Nat.zero_le _)⟩
    (fun i => sized _ _ _ _ _)
  exact ⟨w.1,w.2.1,w.2.2.1,fun i => auto _ _ _ D (T i) (s i) (J i)⟩

end Tables
end ExpLUTSaved.Uniform
