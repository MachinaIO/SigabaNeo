import SigabaNeoStd.Lattices.LeftoverHash
import SigabaNeoStd.Probability.Product

/-! # Binary ring samples and independent auxiliary coins -/

namespace SigabaNeo.Lattices

open Cslib.Probability SigabaNeo.Probability
open scoped ENNReal

/-- **The leftover hash lemma with independent coins in between**: drawing the seed `A`, coins
`c ← μ`, then the hashes `A · xᵢ`, is within `|I| · √(|R|^r 2^{−m}) / 2` of the same experiment with
uniform values. -/
theorem closeTo_binaryHash_bind_mid {R : Type} [CommRing R] [Fintype R] [DecidableEq R]
    {rr mm I C V : Type} [Fintype rr] [Fintype mm] [Fintype I] [DecidableEq rr] [DecidableEq mm]
    [DecidableEq I] [Nonempty mm] (μ : Matrix rr mm R → PMF C)
    (F : Matrix rr mm R → C → (I → rr → R) → PMF V) :
    CloseTo ((PMF.uniformOfFintype (Matrix rr mm R)).bind fun A => (μ A).bind fun c =>
        (Cslib.Probability.PMF.pi fun _ : I =>
          (PMF.uniformOfFintype (mm → Bool)).map (binaryHash A)).bind (F A c))
      ((PMF.uniformOfFintype (Matrix rr mm R)).bind fun A => (μ A).bind fun c =>
        (Cslib.Probability.PMF.pi fun _ : I => PMF.uniformOfFintype (rr → R)).bind (F A c))
      (ENNReal.ofReal
        (Fintype.card I * (Real.sqrt (Fintype.card (rr → R) * (2 ^ Fintype.card mm : ℝ)⁻¹) / 2))) := by
  have h := closeTo_binaryHash_bind (R := R) (rr := rr) (mm := mm) (I := I)
    (fun A hs => (μ A).bind fun c => F A c hs)
  convert h using 2 <;> funext A <;> exact PMF.bind_comm _ _ _

variable {R : Type} [CommRing R]

/-- The binary law: `0` or `1` with probability `1/2`. -/
noncomputable def bitLaw : PMF R := (PMF.uniformOfFintype Bool).map bitVal

/-- Uniform binary vectors, as ring elements. -/
theorem pi_bitLaw {ι : Type} [Fintype ι] [DecidableEq ι] [Finite R] :
    Cslib.Probability.PMF.pi (fun _ : ι => (bitLaw : PMF R)) =
      (PMF.uniformOfFintype (ι → Bool)).map fun x i => bitVal (x i) := by
  rw [bitLaw, Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype]

/-- **The binary trapdoor as columns**: `T ∈ {0,1}^{m̄ × τ}` with independent binary entries is
`τ` independent uniform binary columns. -/
theorem iidFam_bitLaw [Fintype R] {Wb : Type} [Fintype Wb] [DecidableEq Wb] (τ : ℕ) :
    iidFam (bitLaw : PMF R) Wb (Fin τ) =
      (Cslib.Probability.PMF.pi fun _ : Fin τ => PMF.uniformOfFintype (Wb → Bool)).map
        fun xs w c => bitVal (xs c w) := by
  unfold iidFam iidLaw
  simp only [pi_bitLaw]
  rw [Cslib.Probability.PMF.pi_map, Cslib.Probability.PMF.pi_uniformOfFintype,
    Cslib.Probability.PMF.pi_uniformOfFintype]
  conv_rhs => rw [← PMF.uniformOfFintype_map_equiv (Equiv.piComm fun (_ : Wb) (_ : Fin τ) => Bool), PMF.map_comp]
  rfl

end SigabaNeo.Lattices
