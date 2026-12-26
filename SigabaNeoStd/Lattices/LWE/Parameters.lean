import SigabaNeoStd.Lattices.ModuleLWE
import SigabaNeoStd.Lattices.Encoding

namespace SigabaNeo.Lattices

open Cslib Cslib.Crypto Cslib.Probability

namespace LWE

/-- Concrete LWE parameters. -/
structure Params where
  /-- Secret dimension. -/
  n : ℕ
  /-- Number of samples. -/
  m : ℕ
  /-- Modulus. -/
  q : ℕ
  /-- Law of the error's coefficients. -/
  error : SecretDist
  /-- Law of the secret's entries. -/
  secret : SecretDist
  /-- The modulus is positive. -/
  q_pos : 0 < q := by decide

/-- LWE as Module-LWE at ring degree `1`. -/
def Params.toModule (p : Params) : ModuleLWE.Params :=
  { N := 1, rank := p.n, m := p.m, q := p.q, error := p.error, secret := p.secret, q_pos := p.q_pos }

/-- The security function: Module-LWE's at ring degree `1`. -/
def H (p : Params) : ℕ := ModuleLWE.H p.toModule

end LWE

end SigabaNeo.Lattices
