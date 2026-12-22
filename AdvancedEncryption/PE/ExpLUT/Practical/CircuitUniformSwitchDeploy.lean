import PE.ExpLUT.Practical.CircuitUniformSwitchTables

/-! Two fixed transducers produce the full finite control and the
numeric input word. Their composition with the generated machine uses
only the PMF semantics of Machine.run and a proved decoder. -/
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

open RationalTape.Auto (input_size field_size width_size scale_size)

def Deployment (B : Builder) (D : Front) (s : ℕ → Schedule) (N : ℕ → ℕ) (g : ℕ) :=
  let L := fun i => panel (H i) (Z i) (A i) (s i)
  let M := fun i => controller (H i) (Z i) (A i) (s i) (N i)
  let R := fun i => tape (p' i) (d' i) (t' i) (s i) (J i)
  let X := fun i => instructions (Z i) (A i) (t' i) (s i) (J i)
  let G := fun i => Switch.builderAt (L i) (N i) B
  let F := fun i => D.machine (R i).length
  let Y := fun i => code (H i) (Z i) (A i) (t' i) (s i) (J i)
  PolyCost (fun i => (Switch.source L N i).length) (6*g) ∧
  PolyCost (fun i => (G i).cost) (6*g*B.e) ∧
  PolyCost (fun i => (Switch.output L N i).length) (17*g) ∧
  PolyCost (fun i => (R i).length) g ∧ PolyCost (fun i => (F i).cost) (g*D.e) ∧
  PolyCost (fun i => (X i).length) g ∧ Virtual.Charges M (17*g) 1 ∧
  Assembler.Budget Y (14*g) ∧
  ∀ i, let f := (F i).run (R i)
       let w := (G i).run (Switch.source L N i)
       PMF.map Switch.load w = PMF.pure (M i) ∧ f = PMF.pure (X i) ∧
       f.bind (fun x => w.bind (fun u => (Switch.load u).run x)) = PMF.pure (Y i) ∧
       Result (fun _ => M i) (X i) (Y i) (select (protocol (H i) (Z i) (T i) (s i)) (J i))

theorem deploy (B : Builder) (D : Front) (b : RawGrowth p' d' t' s g) {N : ℕ → ℕ}
    (c : PolyCost N g) (ht : ∀ i, t' i ≤ N i) (hr : ∀ i, (s i).extra+(s i).retries ≤ N i) :
    Deployment H Z A T J B D s N g := by
  let Y := fun i => job (Z i) (A i) (T i) (s i) (J i)
  let W := fun i => ready (Z i) (A i)
  have q := Portable.Size.bounded H
    (fun p _ => Job.ratioBits ((p.betaG+1 : ℚ)*trapdoorStdDev))
  have l := input_size H (X := Y) (d := g)
    ⟨b.trap,b.err,b.sigma,(cn (24*2^48).size).weaken (Nat.zero_le _),
      b.roots,b.layers,b.rawBits,b.step,b.cutoff,b.count,q.weaken (Nat.zero_le _),
      (cn (Job.ratioBits trapdoorStdDev)).weaken (Nat.zero_le _)⟩
  have u : ∀ i, RationalTape.Auto.Sized (Y i) := fun i => sized _ _ _ _ _
  have v := Switch.cost_sheet H W (fun i => (Y i).d) B (fun i => Depth.resize (H i) (T i))
    (Q := fun i => (Y i).query) (g := g)
    ⟨field_size u l,width_size H u l,scale_size b.trap,scale_size b.err,b.layers,b.count⟩ c ht hr
  have y := register_family H Z A T J b
  exact ⟨v.1,v.2.1,v.2.2.1,l,D.cost l,v.2.2.2.1,v.2.2.2.2.1,y.2.2.1,
    fun i => generated_run (H i) (Z i) (A i) B D (T i) (s i) (ht i) (hr i) (J i)⟩

theorem deployment (B : Builder) (D : Front) (b : RawGrowth p' d' t' s g) :
    Deployment H Z A T J B D s (fun i => max (t' i) ((s i).extra+(s i).retries)) g :=
  deploy H Z A T J B D b ((b.layers.max b.count).weaken (by simp))
    (fun _ => le_max_left _ _) (fun _ => le_max_right _ _)

end ExpLUTSaved.Uniform.Tables
