import PE.ExpLUT.Practical.AdmissionRisk.Interface

namespace AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE
open Source Matrix Cslib.Probability
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ α β : Type} [Fintype ι] [Fintype κ] [Fintype α] [Fintype β]
variable {p : Params} {n k : ℕ}

/-- Natural-number form of the probability calculation, with a threshold
given in tenths, variance proxy (229/50)^2 and auxiliary walk length L. -/
def ArithmeticAt (n a b k L l q R : ℕ) : Prop :=
  R * n * a.ascFactorial k * b.ascFactorial k * (n*229^2*L^2)^k ≤
    k.factorial * (25*q^2*l^2)^k

def Arithmetic (n a b k L l q r : ℕ) : Prop :=
  ArithmeticAt n a b k L l q (2^r)

set_option maxRecDepth 20000
theorem small_number : Arithmetic 16 126 21 185 10000000 (10000000-185) 3399 35 := by
  unfold Arithmetic ArithmeticAt
  decide +kernel

theorem calendar_number : Arithmetic 32768 265 30 325 10000000 (10000000-325) 209999 46 := by
  unfold Arithmetic ArithmeticAt
  decide +kernel

end
end AdvancedEncryption.ExpLUT.Practical.AdmissionRisk
