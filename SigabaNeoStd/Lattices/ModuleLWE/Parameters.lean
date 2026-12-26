import SigabaNeoStd.Lattices.Gaussian
import SigabaNeoStd.Lattices.Hardness
import SigabaNeoStd.Lattices.Estimator.Model
import SigabaNeo.Trusted.Assumption
import CslibFrontier.Crypto.Computational.LWE.Module
import SigabaNeoDSL

namespace SigabaNeo.Lattices

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

namespace ModuleLWE

/-- `d` ring elements with coefficients drawn independently from `D_{Z,s}`, reduced mod `q`. -/
noncomputable def gaussVec (d n q : ℕ) (s : ℝ) (hs : 0 < s) : PMF (Fin d → Fin n → ZMod q) :=
  (sampleMat (gaussZ s hs) d n).map fun M i j => (M i j : ZMod q)

/-! ### Concrete parameters and assumptions -/

/-- Concrete Module-LWE parameters. -/
structure Params where
  /-- Ring degree: `R = Z[X]/(X^N + 1)`. -/
  N : ℕ
  /-- Module rank (secret length). -/
  rank : ℕ
  /-- Number of samples (rows of `A`). -/
  m : ℕ
  /-- Modulus. -/
  q : ℕ
  /-- Law of the error's coefficients. -/
  error : SecretDist
  /-- Law of the secret's coefficients. -/
  secret : SecretDist
  /-- The modulus is positive. -/
  q_pos : 0 < q := by decide

instance (p : Params) : NeZero p.q := ⟨p.q_pos.ne'⟩

/-- The law of one coefficient. A non-positive width gives `0` (and the claim `0`). -/
noncomputable def coeffLaw (q : ℕ) [NeZero q] : SecretDist → PMF (ZMod q)
  | .uniform => PMF.uniformOfFintype _
  | .gauss s => if h : 0 < s then (gaussZ s (by exact_mod_cast h)).map fun z => (z : ZMod q)
      else PMF.pure 0
  | .bounded B => (PMF.uniformOfFintype (Fin (2 * B + 1))).map fun i => ((i : ℤ) - B : ZMod q)
  | .cbd η => (PMF.uniformOfFintype ((Fin η → Bool) × (Fin η → Bool))).map fun ab =>
      (((Finset.univ.filter fun i => ab.1 i).card : ℤ) -
        ((Finset.univ.filter fun i => ab.2 i).card : ℤ) : ZMod q)

/-- The secret law: `rank` ring elements with independent coefficients. -/
noncomputable def secretLaw (p : Params) : PMF (Fin p.rank → Fin p.N → ZMod p.q) :=
  sampleMat (coeffLaw p.q p.secret) p.rank p.N

/-- The error law: `m` ring elements with independent coefficients. -/
noncomputable def errorLaw (p : Params) : PMF (Fin p.m → Fin p.N → ZMod p.q) :=
  sampleMat (coeffLaw p.q p.error) p.m p.N

/-- A Module-LWE pair `(A, b)`. -/
abbrev Pair (p : Params) : Type :=
  Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q) × (Fin p.m → Fin p.N → ZMod p.q)

/-- The encoding of a secret: its coefficients as natural numbers. -/
def encodeSecret {d n q : ℕ} (s : Fin d → Fin n → ZMod q) : List Bool :=
  encList encNat (List.ofFn fun c : Fin (d * n) => (flattenPolyVec s c).val)

end ModuleLWE

end SigabaNeo.Lattices
