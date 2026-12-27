import CslibFrontier.Probability.BitString
import SigabaNeoStd.Crypto.BooleanCircuit
import SigabaNeoStd.Lattices.LPN.Parameters

/-!
# Decision learning parity with noise

See the Lattice Assumption Zoo, *Decision LPN* (https://latticeassumptionzoo.org/lpn/),
and *Obfuscation from LPN Alone*, Theorem 1.1 and Definition 7.2. A single uniform
secret is shared across all samples. Only the rows and their labels are public.

`decision` registers the game with Sigaba's cost per squared advantage. `CircuitHard`
and `SubexponentialHard` state the paper's separate size and absolute advantage bounds
on the very same two laws. Neither definition asserts a hardness result.
-/

namespace SigabaNeo.Lattices

open Cslib Cslib.Probability SigabaNeo.Crypto Filter

open SigabaNeo.Lattices.LPN in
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

/-- Both branches furnish exactly the input width of the distinguishing circuit. -/
theorem law_length (p : Params) (real : Bool) {w : List Bool}
    (hw : w ∈ ((LPN p).law real).support) : w.length = p.m * (p.n + 1) := by
  cases real
  · change w ∈ (idealLaw p).support at hw
    rw [idealLaw_eq] at hw
    exact BitString.length_of_mem_support_uniformList hw
  · change w ∈ (realLaw p).support at hw
    rw [realLaw_eq] at hw
    obtain ⟨s, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨A, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain ⟨e, _, hw⟩ := (PMF.mem_support_bind_iff _ _ _).mp hw
    obtain rfl := (PMF.mem_support_pure_iff _ _).mp hw
    exact encode_length _ _

/-- Register any parameter schedules and their claimed strengths at the intrinsic index. -/
noncomputable def decision {Shape : Type} (params : Shape → ℕ → Params)
    (strength : Shape → Growth) : Assumption :=
  DSL.register Shape (fun θ D ↦ LPN (params θ D)) strength

theorem decision_problem {Shape : Type} (params : Shape → ℕ → Params)
    (strength : Shape → Growth) (θ : Shape) (D : ℕ) :
    (decision params strength).problem θ D =
      .decision (realLaw (params θ D)) (idealLaw (params θ D)) := rfl

/-- Sigaba strength `2^(D^ε)`. The core charges the squared advantage against program cost. -/
def subexponential (ε : Set.Ioo (0 : ℚ) 1) : Growth :=
  ⟨1, ε.val, 0, by decide, Or.inl ε.property.1⟩

theorem subexponential_bound (ε : Set.Ioo (0 : ℚ) 1) (D : ℕ) :
    (subexponential ε).bound 0 D = (2 : ℝ) ^ ((D : ℝ) ^ (ε.val : ℝ)) := by
  simp [Growth.bound, Growth.scale, subexponential]

/-- The classical circuit formulation of Definition 7.2, with separate budgets.
It suffices to quantify over deterministic circuits since a randomized one averages
their acceptance probabilities over its coins. -/
def CircuitHard (p : Params) (size advantage : ℝ) : Prop :=
  ∀ D : BooleanCircuit (p.m * (p.n + 1)) 1, (D.size : ℝ) ≤ size →
    |circuitAcceptProb D (realLaw p) - circuitAcceptProb D (idealLaw p)| ≤ advantage

/-- The hypothesis before Theorem 1.1, indexed by dimension. A single exponent governs
both the circuit size bound and its reciprocal advantage bound for all large dimensions. -/
def SubexponentialHard (params : ℕ → Params) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ D : ℕ in atTop,
    let S := (2 : ℝ) ^ ((D : ℝ) ^ ε)
    (params D).n = D ∧ CircuitHard (params D) S S⁻¹

end LPN

end SigabaNeo.Lattices
