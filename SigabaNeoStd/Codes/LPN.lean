import CslibFrontier.Probability.BitString
import SigabaNeoStd.Codes.LPN.Parameters

/-!
# Decision learning parity with noise

See the Lattice Assumption Zoo, *Decision LPN* (https://latticeassumptionzoo.org/lpn/),
and *Obfuscation from LPN Alone*, Theorem 1.1. A single uniform
secret is shared across all samples. Only the rows and their labels are public.

`decision` registers the game with Sigaba's cost per squared advantage, and
`subexponential` gives the strength `2^(D^ε)`. No hardness result is asserted.
-/

namespace SigabaNeo.Codes

open Cslib Cslib.Probability

open SigabaNeo.Codes.LPN in
/-- Distinguish `(A, A·s + e)` from `(A, u)` over the binary field. -/
sigaba assumption LPN where
  slots
    p : Params
  decision (real : Bool) :=
    s ← $ BitString p.n
    A ← $ (Fin p.m → BitString p.n)
    e ← errorLaw p
    u ← $ BitString p.m
    send (encode A (if real then labels A s e else u))

namespace LPN

noncomputable def realLaw (p : Params) : PMF (List Bool) := (LPN p).law true

noncomputable def idealLaw (p : Params) : PMF (List Bool) := (LPN p).law false

/-- The DSL samples one secret before forming all the noisy inner products. -/
theorem realLaw_eq (p : Params) : realLaw p = do
    let s ← PMF.uniformOfFintype (BitString p.n)
    let A ← PMF.uniformOfFintype (Fin p.m → BitString p.n)
    let e ← errorLaw p
    return encode A (labels A s e) := by
  simp [realLaw, DSL.AssumptionGame.law, LPN, DSL.Prog.instanceLaw, PMF.map_bind,
    PMF.bind_const, PMF.pure_map, DSL.uniform]

/-- The ideal transcript is uniform on all words of the same fixed length. -/
theorem idealLaw_eq (p : Params) :
    idealLaw p = BitString.uniformList (p.m * (p.n + 1)) := by
  simp [idealLaw, DSL.AssumptionGame.law, LPN, DSL.Prog.instanceLaw, PMF.map_bind,
    PMF.bind_const, PMF.pure_map, DSL.uniform]
  rw [BitString.uniformList, ← PMF.uniformOfFintype_map_equiv (pack p.m p.n),
    ← PMF.uniformOfFintype_prod, PMF.map_bind, PMF.map_bind]
  congr 1
  funext A
  rw [PMF.map_comp, PMF.map_comp]
  rfl

/-- Register any parameter schedules and their claimed strengths at the intrinsic index. -/
noncomputable def decision {Shape : Type} (params : Shape → ℕ → Params)
    (strength : Shape → Size .bound) : Assumption :=
  DSL.register Shape (fun θ D ↦ LPN (params θ D)) strength

/-- Sigaba strength `2^(D^ε)`. The core charges the squared advantage against program cost. -/
def subexponential (ε : Set.Ioo (0 : ℚ) 1) : Size .bound :=
  .exponential 1 ε.val 0 (by decide) (Or.inl ε.property.1)

end LPN

end SigabaNeo.Codes
