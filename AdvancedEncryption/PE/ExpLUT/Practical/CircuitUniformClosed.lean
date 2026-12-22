import PE.ExpLUT.Practical.CircuitUniformConcrete

/-! The resource bounds and actual stage results do not take
a controller builder, rational front end or clock witness as input. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Tables
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 600000
set_option maxRecDepth 6000

open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open Switch (Builder Front)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

local notation "cn" => PolyCost.const
variable {p' : ℕ → Params} {P' : ∀ i, Profile (p' i)} {d' t' : ℕ → ℕ}
  (H : ∀ i, Fits (p' i)) (Z : ∀ i, Initialized (P' i) factors)
  (A : ∀ i, Matches (profileData (p' i) (d' i)) (P' i))
  (T : ∀ i, 0 < t' i) {s : ℕ → Schedule} (J : ℕ → StageId) {g : ℕ}

theorem closed (b : RawGrowth p' d' t' s g) :
    let N := fun i => capacity (t' i) (s i)
    let L := fun i => panel (H i) (Z i) (A i) (s i)
    let E := fun i => image (H i) (Z i) (A i) (t' i) (s i)
    let M := fun i => loaded (H i) (Z i) (A i) (t' i) (s i)
    let X := fun i => publicBits (p' i) (d' i) (t' i) (s i) (J i)
    let R := fun i => RationalTape.Auto.encInput (numeric (p' i) (d' i) (t' i) (s i) (J i))
    let Y := fun i => run (H i) (Z i) (A i) (t' i) (s i) (J i)
    PolyCost (fun i => (Switch.source L N i).length) (6*g) ∧
    PolyCost (fun i => (E i).length) (17*g) ∧
    PolyCost (fun i => (R i).length) g ∧ PolyCost (fun i => (X i).length) g ∧
    Virtual.Charges M (17*g) 1 ∧ Assembler.Budget Y (14*g) ∧
    ∀ i, let y := Switch.play (Switch.scan (E i).length (E i)) (X i)
         y.state = none ∧ y.output = Y i ∧
         Result (fun _ => M i) (X i) (Y i) (select (protocol (H i) (Z i) (T i) (s i)) (J i)) := by
  obtain ⟨B⟩ := Switch.available
  obtain ⟨D⟩ := Switch.arithmetic
  have v := deployment H Z A T J B D b
  unfold Deployment at v
  dsimp only at v ⊢
  refine ⟨v.1,v.2.2.1,?_,?_,?_,?_,fun i => ?_⟩
  · simp only [numeric,Cached.payload_eq]
    exact v.2.2.2.1
  · have e := fun i => numeric_eq (H i) (Z i) (A i) (T i) (s i) (J i)
    simp only [e]
    exact v.2.2.2.2.2.1
  · simp only [loaded_eq]
    exact v.2.2.2.2.2.2.1
  · have e := fun i => run_eq (H i) (Z i) (A i) (T i) (s i) (J i)
    simp only [e]
    exact v.2.2.2.2.2.2.2.1
  · have a := halted (H i) (Z i) (A i) (T i) (s i) (J i)
    exact ⟨a.1,a.2,concrete (H i) (Z i) (A i) (T i) (s i) (J i)⟩

end ExpLUTSaved.Uniform.Tables
