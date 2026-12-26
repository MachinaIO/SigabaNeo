import SigabaNeoStd.Lattices.ModuleLWE

namespace SigabaNeo.Lattices

namespace RingLWE

/-- Concrete Ring-LWE parameters. -/
structure Params where
  /-- Ring degree: `R = Z[X]/(X^N + 1)`. -/
  N : ℕ
  /-- Number of samples. -/
  m : ℕ
  /-- Modulus. -/
  q : ℕ
  /-- Law of the error's coefficients. -/
  error : SecretDist
  /-- Law of the secret's coefficients. -/
  secret : SecretDist
  /-- The modulus is positive. -/
  q_pos : 0 < q := by decide

/-- Ring-LWE as Module-LWE of rank `1`. -/
def Params.toModule (p : Params) : ModuleLWE.Params :=
  { N := p.N, rank := 1, m := p.m, q := p.q, error := p.error, secret := p.secret, q_pos := p.q_pos }

/-- The security function: Module-LWE's at rank `1`. -/
def H (p : Params) : ℕ := ModuleLWE.H p.toModule

end RingLWE

end SigabaNeo.Lattices
