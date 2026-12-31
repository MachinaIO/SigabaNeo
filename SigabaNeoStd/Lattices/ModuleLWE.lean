import SigabaNeoStd.Lattices.SearchModuleLWE

/-!
# Module-LWE

Module-LWE over `R_q = Z_q[X]/(X^N + 1)` with an `m × rank` module matrix. The real sample is
`(A, A·s + e)` for a uniform `A`, a secret `s` and an error `e`; the random sample is a uniform
pair. Pairs are encoded with cslib-frontier's `ModuleLWE.encodeSample`.

## Registered problem families

`ModuleLWE.decision` and `ModuleLWE.search` take a shape-indexed parameter schedule and
a claimed growth in the intrinsic size index. Each index selects a concrete instance
distribution. The numerical estimator for one parameter set is available independently
in the standard library.

## Asymptotic form (cslib-frontier)

* `ModuleLWE.gaussVec d n q s`: `d` ring elements whose `n` coefficients are independent draws from
  `D_{Z,s}` (`gaussZ`), reduced mod `q`.
* `ModuleLWE.Decision m d n q secret error`: cslib-frontier's `DecisionModuleLWEWith`: every uniform
  strict PPT distinguisher has negligible advantage.
* `ModuleLWE.DecisionGauss`, `ModuleLWE.DecisionGaussSecret`: a uniform secret, or the normal form.

`LWE` (ring degree `1`) and `RingLWE` (rank `1`) are the special cases
(`SigabaNeoStd.Lattices.LWE`, `SigabaNeoStd.Lattices.RingLWE`).
-/

namespace SigabaNeo.Lattices

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

open SigabaNeo.Lattices.ModuleLWE in
open SigabaNeo.DSL in
/-- **Decision Module-LWE**: tell `(A, A·s + e)` from a uniform pair `(A, u)`. The pair is sent
encoded by cslib-frontier's `ModuleLWE.encodeSample`. -/
sigaba assumption ModuleLWE where
  slots
    p : Params
  decision (real : Bool) :=
    s ← secretLaw p
    A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
    e ← errorLaw p
    u ← $ (Fin p.m → Fin p.N → ZMod p.q)
    send (Cslib.Crypto.ModuleLWE.encodeSample
      (A, if real then Cslib.Crypto.ModuleLWE.sample A s e else u))

namespace ModuleLWE

/-- The encoded real pairs: the instances of the real world of `ModuleLWE`. -/
noncomputable def realLaw (p : Params) : PMF (List Bool) := (ModuleLWE p).law true

/-- The encoded uniform pairs: the instances of the ideal world of `ModuleLWE`. -/
noncomputable def idealLaw (p : Params) : PMF (List Bool) := (ModuleLWE p).law false

/-- The search instances with their solutions: those of `SearchModuleLWE`. -/
noncomputable def searchLaw (p : Params) : PMF (List Bool × Set (List Bool)) :=
  (SearchModuleLWE p).searchLaw

/-- The estimator's distribution for a coefficient law (`D_{Z,s}` has standard deviation
`s/√(2π)` in the estimator's convention). -/
def toND (q : ℕ) : SecretDist → Estimator.ND
  | .uniform => Estimator.ND.uniformMod q
  | .gauss s => Estimator.ND.gauss (Estimator.Fx.div (Estimator.Fx.ofRat s.num s.den)
      Estimator.Fx.SQRT2PI)
  | .bounded B => Estimator.ND.uniform (-(B : ℤ)) B
  | .cbd η => Estimator.ND.cbd η

/-- The LWE view: dimension `N·rank`, `N·m` samples. -/
def toEstimator (p : Params) : Estimator.LWEParams :=
  Estimator.LWEParams.mk' (p.N * p.rank) p.q (toND p.q p.secret) (toND p.q p.error)
    (some (p.N * p.m))

/-- The parameters on which a claim is made: a power-of-two ring degree, at least one sample, a
non-trivial modulus and non-degenerate laws. -/
def Params.inDomain (p : Params) : Bool :=
  Hardness.isPow2 p.N && 1 ≤ p.rank && 1 ≤ p.m && 2 ≤ p.q && p.error.valid && p.secret.valid

/-- The finite estimator output for a single parameter set. -/
def H (p : Params) : ℕ := if p.inDomain then Estimator.estimatorBits (toEstimator p) else 0

/-- No attack of the estimator, as formalized, costs less than `2^{H p}`. -/
theorem H_le (p : Params) {a : Estimator.AttackModel} (ha : a ∈ Estimator.attacks) {x : Estimator.Fx}
    (hx : a.cost (toEstimator p) = some x) : (H p : ℤ) ≤ max 0 (Estimator.Fx.floor x) := by
  unfold H
  split
  · exact Estimator.estimatorBits_le ha hx
  · simp

/-- On the domain, when some attack is finite, one costs less than `2^{H p + 1}`. -/
theorem H_tight (p : Params) (hp : p.inDomain) (h : (Estimator.minCost Estimator.attacks
    (toEstimator p)).isSome) : ∃ a ∈ Estimator.attacks, ∃ x, a.cost (toEstimator p) = some x ∧
      x < ((H p : ℤ) + 1) * Estimator.Fx.ONE := by
  simp only [H, hp, if_true]
  exact Estimator.estimatorBits_tight h

/-- Register `ModuleLWE` along a shape-indexed parameter schedule, with the strength chosen by the
registry. -/
noncomputable def decision {Shape : Type} (params : Shape → ℕ → Params)
    (strength : Shape → Size .bound) : Assumption :=
  DSL.register Shape (fun θ n => ModuleLWE (params θ n)) strength

/-- Register `SearchModuleLWE` for the same parameterization. -/
noncomputable def search {Shape : Type} (params : Shape → ℕ → Params)
    (strength : Shape → Size .bound) : Assumption :=
  DSL.register Shape (fun θ n => SearchModuleLWE (params θ n)) strength

/-- The registered decision problem: the encoded real pairs against the encoded uniform ones. -/
theorem decision_problem {Shape : Type} (params : Shape → ℕ → Params) (strength : Shape → Size .bound)
    (θ : Shape) (n : ℕ) : (decision params strength).problem θ n =
      .decision (realLaw (params θ n)) (idealLaw (params θ n)) := rfl

/-- The registered search problem. -/
theorem search_problem {Shape : Type} (params : Shape → ℕ → Params) (strength : Shape → Size .bound)
    (θ : Shape) (n : ℕ) : (search params strength).problem θ n =
      .search (searchLaw (params θ n)) := rfl

/-! ### The laws of the games -/

/-- The real pairs are cslib-frontier's Module-LWE samples, encoded. -/
theorem realLaw_eq (p : Params) : realLaw p =
    (Cslib.Crypto.ModuleLWE.sampleLaw (secretLaw p) (errorLaw p)).map
      Cslib.Crypto.ModuleLWE.encodeSample := by
  simp [realLaw, DSL.AssumptionGame.law, ModuleLWE, DSL.Prog.instanceLaw,
    Cslib.Crypto.ModuleLWE.sampleLaw, PMF.map_bind, PMF.bind_const, PMF.pure_map, DSL.uniform]

/-- The ideal pairs are uniform, encoded. -/
theorem idealLaw_eq (p : Params) : idealLaw p =
    (PMF.uniformOfFintype (Pair p)).map Cslib.Crypto.ModuleLWE.encodeSample := by
  simp [idealLaw, DSL.AssumptionGame.law, ModuleLWE, DSL.Prog.instanceLaw, PMF.map_bind,
    PMF.bind_const, PMF.pure_map, DSL.uniform]
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod, PMF.map_bind]
  congr 1
  funext A
  rw [PMF.map_comp]
  rfl

/-- The search instances: an encoded real pair and the encoding of its secret. -/
theorem searchLaw_eq (p : Params) : searchLaw p = do
    let secret ← secretLaw p
    let A ← PMF.uniformOfFintype (Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q))
    let error ← errorLaw p
    return (Cslib.Crypto.ModuleLWE.encodeSample (A, Cslib.Crypto.ModuleLWE.sample A secret error),
      {encodeSecret secret}) := by
  simp only [searchLaw, DSL.AssumptionGame.searchLaw, SearchModuleLWE, DSL.Prog.searchLaw,
    DSL.Prog.advance_drawable, DSL.Prog.advance_give, PMF.map_bind, DSL.uniform, PMF.pure_map,
    DSL.Prog.recv, DSL.HasBits.bits_bits, DSL.Prog.advance_receive,
    DSL.Prog.instanceWord_singleton]
  refine congrArg _ (funext fun s => congrArg _ (funext fun A => congrArg _ (funext fun e => ?_)))
  refine congrArg PMF.pure (Prod.ext rfl ?_)
  ext w
  simp [DSL.Prog.recvK, DSL.Prog.ret, DSL.Prog.SurelyTrue]

/-! ### Asymptotic form -/

/-- Decision Module-LWE for a secret law and an error law (cslib-frontier's encoding). -/
def Decision (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)]
    (secret : (κ : ℕ) → PMF (Fin (d κ) → Fin (n κ) → ZMod (q κ)))
    (error : (κ : ℕ) → PMF (Fin (m κ) → Fin (n κ) → ZMod (q κ))) : Prop :=
  DecisionModuleLWEWith m d n q secret error

/-- Decision Module-LWE with a uniform secret and errors from `D_{Z,σ}`. -/
def DecisionGauss (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (σ : ℕ → ℝ) (hσ : ∀ κ, 0 < σ κ) :
    Prop :=
  Decision m d n q (fun _ => PMF.uniformOfFintype _) fun κ => gaussVec (m κ) (n κ) (q κ) (σ κ) (hσ κ)

/-- Decision Module-LWE in normal form: secret and errors from `D_{Z,σ}`. -/
def DecisionGaussSecret (m d n q : ℕ → ℕ) [∀ κ, NeZero (q κ)] (σ : ℕ → ℝ)
    (hσ : ∀ κ, 0 < σ κ) : Prop :=
  Decision m d n q (fun κ => gaussVec (d κ) (n κ) (q κ) (σ κ) (hσ κ))
    fun κ => gaussVec (m κ) (n κ) (q κ) (σ κ) (hσ κ)

end ModuleLWE

end SigabaNeo.Lattices
