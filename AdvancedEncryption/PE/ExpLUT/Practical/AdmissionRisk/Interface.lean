import PE.ExpLUT.Practical.SourceTVChecks

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

/-- The finite law uses indices 0 through 120 for signed coefficients −60 through 60. -/
structure Marginal (μ : PMF (Fin 121)) : Prop where
  symm : ∀ i, μ i.rev = μ i
  moment : ∀ k : ℕ, k ≤ 200 →
    ∑ i, (μ i).toReal * ((i.val : ℝ) - 60)^(2*k) ≤
      ((Nat.factorial (2*k) : ℝ) / (2^k * (Nat.factorial k : ℝ))) * (4.58:ℝ)^(2*k)

abbrev Index (p : Params) := Fin p.mBar × Fin p.tau × Fin p.n

def assemble (p : Params) (z : Index p → Fin 121) : Trap p :=
  fun a b i => (((z (a,b,i)).val : ℤ) - 60 : ℤ)

def law (p : Params) (μ : PMF (Fin 121)) : PMF (Trap p) :=
  (PMF.pi (fun _ : Index p => μ)).map (assemble p)

def risk (P : Profile p) (μ : PMF (Fin 121)) (s : ℝ) :=
  (law p μ).toOuterMeasure {T | ¬ Admitted P T s}

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
