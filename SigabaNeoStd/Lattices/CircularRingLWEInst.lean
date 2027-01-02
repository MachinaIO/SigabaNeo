import SigabaNeoStd.Lattices.CircularRingLWE
import SigabaNeoStd.Lattices.RingLWEInst

/-!
# Circular Ring-LWE instances over `ℤ_q[X]/(X^N + 1)`

The registry's circular Ring-LWE laws (`CircularRingLWE.realLaw`, `idealLaw`: Module-LWE pairs of
rank `1` with `p.rows` rows, encoded by `encodeSample`) as laws on ring elements:

* `CircularRingLWE.circRing p`: `σ ← polyOf χ_s`, uniform `aᵣ`, errors `eᵣ ← polyOf χ_e`, and the
  pairs `(aᵣ, aᵣ σ + eᵣ − keyShiftRing p σ r)` (the key shift of row `r`: `0` on the plain rows,
  `2^i σ_k(σ)` on row `i` of the key of index `k`);
* `realLaw_eq_circRing`: `realLaw p = (circRing p).map encodeRing`;
  `idealLaw_eq_uniform`: `idealLaw p` is the encoding of uniform ring-level pairs.

Independent products split along sums, units and products of index types (`pi_sum_bind`,
`pi_unit_bind`, `pi_prod_bind`), for the reindexing of instances by applications.
-/

open SigabaNeo.Probability

namespace SigabaNeo.Lattices

open Cslib Cslib.Probability

namespace CircularRingLWE

variable (p : Params)

/-- The ring of the parameters. -/
abbrev Ring := Negacyclic (ZMod p.base.q) p.base.N

/-- **The key shift of row `r` as a ring element**: `0` on the plain rows, `2^i σ_k(σ)` on row `i`
of the key of the `j`-th index `k = J[j]`. -/
def keyShiftRing (σ : Ring p) (r : Fin p.rows) : Ring p :=
  Negacyclic.ofCoeffs (keyShift p σ.coeffs r)

/-- **Real circular pairs over the ring.** -/
noncomputable def circRing : PMF ((Fin p.rows → Ring p) × (Fin p.rows → Ring p)) :=
  (polyOf (N := p.base.N) (ModuleLWE.coeffLaw p.base.q p.base.secret)).bind fun σ =>
  (PMF.uniformOfFintype (Fin p.rows → Ring p)).bind fun A =>
  (PMF.pi fun _ : Fin p.rows => polyOf (N := p.base.N) (ModuleLWE.coeffLaw p.base.q p.base.error)).map
    fun e => (A, fun r => A r * σ + e r - keyShiftRing p σ r)

/-- Real pairs with a shift, generic in the sizes: the Module-LWE form is the ring-level form. -/
theorem sampleShift_eq {N q m : ℕ} [NeZero q] (χs χe : PMF (ZMod q))
    (sh : (Fin N → ZMod q) → Fin m → Fin N → ZMod q) :
    ((sampleMat χs 1 N).bind fun s =>
      (PMF.uniformOfFintype (Matrix (Fin m) (Fin 1) (Fin N → ZMod q))).bind fun A =>
      (sampleMat χe m N).bind fun e => PMF.pure (A, Cslib.Crypto.ModuleLWE.sample A s e - sh (s 0))) =
    ((polyOf (N := N) χs).bind fun σ =>
      (PMF.uniformOfFintype (Fin m → Negacyclic (ZMod q) N)).bind fun A =>
      (PMF.pi fun _ : Fin m => polyOf (N := N) χe).map fun e =>
        (A, fun r => A r * σ + e r - Negacyclic.ofCoeffs (sh σ.coeffs r))).map coeffPair := by
  have h1 : sampleMat χs 1 N = (polyOf (N := N) χs).map fun σ =>
      (Matrix.of fun _ j => σ.coeffs j : Matrix (Fin 1) (Fin N) (ZMod q)) := sampleMat_one_eq χs
  have h2 : sampleMat χe m N = (PMF.pi fun _ : Fin m => polyOf (N := N) χe).map fun e =>
      (Matrix.of fun i j => (e i).coeffs j : Matrix (Fin m) (Fin N) (ZMod q)) :=
    sampleMat_eq_polyOf χe m
  rw [h1, h2, uniform_coeffs]
  simp only [PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine congrArg _ (funext fun σ => ?_)
  refine congrArg _ (funext fun A => ?_)
  rw [← PMF.bind_pure_comp]
  refine congrArg _ (funext fun e => ?_)
  simp only [coeffPair, Function.comp_apply]
  congr 2
  funext i
  simp only [Cslib.Crypto.ModuleLWE.sample, Negacyclic.coeffs_sub, Negacyclic.coeffs_add,
    Negacyclic.coeffs_mul, Pi.sub_apply]
  show (Cslib.Crypto.moduleSISMap (Matrix.of fun i _ => (A i).coeffs)
    (Matrix.of fun _ j => σ.coeffs j) i + (e i).coeffs) - sh σ.coeffs i = _
  rw [show Cslib.Crypto.moduleSISMap (Matrix.of fun i _ => (A i).coeffs)
    (Matrix.of fun _ j => σ.coeffs j) i = negacyclicMul (A i).coeffs σ.coeffs from
      Fin.sum_univ_one _]

/-- **The registry's real circular pairs are the ring-level pairs.** -/
theorem sampleLaw_eq_circRing : sampleLaw p = (circRing p).map coeffPair :=
  sampleShift_eq _ _ (keyShift p)

/-- **The registry's real law** is that of the encoded ring-level pairs. -/
theorem realLaw_eq_circRing : realLaw p = (circRing p).map encodeRing :=
  (realLaw_eq p).trans <| (congrArg (PMF.map Cslib.Crypto.ModuleLWE.encodeSample) (sampleLaw_eq_circRing p)).trans
    (PMF.map_comp _ _ _)

/-- **The registry's uniform law** is that of encoded uniform ring-level pairs. -/
theorem idealLaw_eq_uniform :
    idealLaw p =
      (PMF.uniformOfFintype ((Fin p.rows → Ring p) × (Fin p.rows → Ring p))).map encodeRing :=
  (idealLaw_eq p).trans <| (ModuleLWE.idealLaw_eq _).trans <| (congrArg (PMF.map _) (uniform_pair_eq (N := p.base.N) (q := p.base.q) p.rows)).trans
    (PMF.map_comp _ _ _)

end CircularRingLWE

end SigabaNeo.Lattices
