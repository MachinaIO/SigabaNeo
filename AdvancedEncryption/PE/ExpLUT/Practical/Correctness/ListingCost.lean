import PE.ExpLUT.Practical.Correctness.FourPrograms

/-! Clock and description costs for four calls to the same layout-packet generator and execution of those four exact decoded programs. -/
namespace AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
open SigabaNeo Cslib Cslib.Probability SigabaNeo.Lattices Compact PreimageSampling
open FinitePE BlockSampler CoinLoader ExpLUTSaved.Uniform
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option maxRecDepth 3600
variable {p : Params}

def four (f : StageId → ℕ) : ℕ := f .setup + f .keyGen + f .enc + f .dec
noncomputable def preparation (u : Builder) (args : Files) :=
  four (fun j => (u.machine (args j).length).cost)
noncomputable def execution (file : Files) := four (fun j => (machine file j).cost)
def gates (file : Files) := four (fun j => (Assembler.decode (file j)).gates.length)
def cells (file : Files) := four (fun j => (Assembler.decode (file j)).radius+1)

/-- The stage is public. Reusing the description charges even its length
four times, once for each generated file. -/
theorem total {a : ℕ → StageId → ℕ} {d : ℕ}
    (h : ∀ j, PolyCost (fun i => a i j) d) : PolyCost (fun i => four (a i)) d :=
  ((((h .setup).add (h .keyGen)).add (h .enc)).add (h .dec)).weaken (by simp)

variable {A : ℕ → Params} {P : ∀ i, SpectralSampler.Profile (A i)} {D : ℕ → ℕ}
    (H : ∀ i, Fits (A i)) (Z : ∀ i, Initialized (P i) factors)
    (B : ∀ i, ExpLUTSaved.Uniform.KeyNet.Matches (Tables.profileData (A i) (D i)) (P i))
    {s : ℕ → Mode} {g : ℕ} (u : Builder)

theorem family (v : Tables.RawGrowth A D (fun i => (A i).tMax) s g)
    (safe : ∀ i, Safe (A i)) :
    let X := fun i => request (H i) (Z i) (B i) (s i)
    let Y := fun i => emit (H i) (Z i) (B i) (s i)
    (∀ i, Generated u (H i) (X i) (Y i) (Tables.wanted (H i) (Z i) (s i))) ∧
    PolyCost (fun i => four (fun j => (X i j).length)) (6*g) ∧
    PolyCost (fun i => gates (Y i)) (14*g) ∧
    PolyCost (fun i => cells (Y i)) (14*g) ∧
    PolyCost (fun i => preparation u (X i) + execution (Y i))
      (max (6*g*u.e) (4*(14*g))) := by
  let T : ∀ i, 0 < (A i).tMax := fun i => (H i).alg.2.2.2.2.2.2.2.1
  have p := fun j : StageId => u.packed H Z B T (fun _ => j) v
  refine ⟨fun i => produces (H i) (Z i) (B i) (s i) u (safe i),?_,?_,?_,?_⟩
  · exact total (fun j => (p j).1)
  · exact total (fun j => (p j).2.2.1.gates)
  · exact total (fun j => (p j).2.2.1.cells)
  · apply PolyCost.add
    · exact total (fun j => (p j).2.1)
    · exact total (fun j => (p j).2.2.1.cost)

#print axioms family

end AdvancedEncryption.ExpLUT.Practical.Correctness.Listing
