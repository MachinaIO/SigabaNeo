import SigabaNeoStd.Lattices.Trapdoor.MP12.WideRing
import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic
import SigabaNeoStd.Lattices.Trapdoor.MP12.TapeLaw

/-!
# Finite Gaussian perturbations and a bounded ring correction

The coefficients consume disjoint fixed-length tapes in any enumeration.
The final correction only needs a right inverse to the public matrix and a
bound on its coefficients. Neither the matrix shape nor its gadget is fixed.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open Cslib Cslib.Probability SigabaNeo.CoinBlocks SigabaNeo.Probability
open scoped Matrix ENNReal
noncomputable section

def scalarLaw (X : ℕ) := (coins (tapeBits X)).map (readTape X)

theorem scalarLaw_eq (X : ℕ) :
    scalarLaw X = draw X (testLaw X) (retries X) :=
  readTape_law X

theorem scalarLaw_bound {X : ℕ} (z : ℤ) (hz : z ∈ (scalarLaw X).support) : z.natAbs ≤ W X := by
  rw [scalarLaw_eq] at hz
  have h := draw_abs _ hz
  rw [← Int.natCast_natAbs] at h
  exact Int.ofNat_le.mp h

theorem scalarLaw_close {X : ℕ} (hX : 224 ≤ X) :
    CloseTo (scalarLaw X) (scalar (width_ge X hX) 0) (ENNReal.ofReal (1/2^X)) := by
  rw [scalarLaw_eq]
  exact draw_close hX (testLaw_accurate X hX)

variable (ι : Type) [Fintype ι] (N q : ℕ)

def perturb (X : ℕ) : PMF (ι → Negacyclic (ZMod q) N) :=
  Wide.perturbation ι N q (scalarLaw X)

variable [NeZero q]

/-- The coefficient law is independent of the enumeration used by the circuit. -/
theorem perturb_pi (X : ℕ) :
    perturb ι N q X =
      (PMF.pi fun _ : ι × Fin N ↦ (coins (tapeBits X)).map (coeff q X)).map
        famCoeffs.symm := by
  let e := Fintype.equivFin (ι × Fin N)
  let cast := fun z : ℤ ↦ (z : ZMod q)
  let p := vector fun _ : Fin (flatRows ι N) ↦ scalarLaw X
  have he : p.map (fun z i ↦ cast (z i)) =
      PMF.pi fun _ : Fin (flatRows ι N) ↦ (coins (tapeBits X)).map (coeff q X) := by
    unfold p
    rw [vector_map, vector_pi, scalarLaw, PMF.map_comp]
    rfl
  rw [← pi_comp_equiv _ e, ← he, PMF.map_comp, PMF.map_comp]
  rfl

theorem perturb_coins (X : ℕ) {n : ℕ} (e : ι × Fin N ≃ Fin n) :
    perturb ι N q X = (coins (n * tapeBits X)).map fun cs ↦
      famCoeffs.symm fun i ↦ coeff q X (block (tapeBits X) cs (e i)) := by
  rw [perturb_pi, ← coins_map_blocksE e, PMF.map_comp]
  rfl

variable {ι N q} {ρ : Type} [Fintype ρ]
  (A : Matrix ρ ι (Negacyclic (ZMod q) N))
  (T : (ρ → Negacyclic (ZMod q) N) → ι → Negacyclic (ZMod q) N)
  (u : ρ → Negacyclic (ZMod q) N)

def finiteLaw (X : ℕ) := (perturb ι N q X).map (Wide.ringProject A T u)

/-- A correction that fits in the quadratic part of the precision budget
satisfies the width condition of the finite sampler. -/
theorem shift_width {X b : ℕ} (hX : 1 ≤ X) (hb : 8 * b ≤ 2^(X * X)) :
    8 * (b : ℝ) ≤ 1 / 2^X * width X := by
  rw [one_div, inv_mul_eq_div, le_div_iff₀ (by positivity)]
  refine le_trans ?_ (pow_le_width hX)
  rw [pow_add]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hb) (by positivity)

theorem finiteLaw_spec {X B : ℕ} (he : ∀ v, A *ᵥ T v = v)
    (hs : ∀ v i, cnorm (T v i) ≤ B) (hX : 224 ≤ X)
    (hB : 8 * (B : ℝ) ≤ 1/2^X * width X) :
    (∀ z ∈ (finiteLaw A T u X).support, A *ᵥ z = u ∧ ∀ i, cnorm (z i) ≤ W X + B) ∧
    CloseTo (finiteLaw A T u X)
      (ringIdeal A (width X) (by linarith [width_ge X hX]) u)
      (ENNReal.ofReal (3 * flatRows ι N * (1/2^X))) := by
  constructor
  · intro z hz
    obtain ⟨p,hp,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hz
    exact Wide.ringProject_spec _ _ u he hs (Wide.perturbation_short scalarLaw_bound hp)
  · apply (Wide.ringProject_close _ _ u he hs (width_ge X hX)
      (by positivity : (0:ℝ) ≤ 1/2^X)
      ((div_le_one (by positivity)).2 (one_le_pow₀ (by norm_num))) hB (scalarLaw_close hX)).mono
    suffices ∀ m : ℕ, m * ENNReal.ofReal (1 / 2 ^ X) + (ENNReal.ofReal (m * (1 / 2 ^ X)) +
        ENNReal.ofReal (m * (1 / 2 ^ X))) ≤ ENNReal.ofReal (3 * m * (1 / 2 ^ X)) from
      this (flatRows ι N)
    intro m
    rw [show (3:ℝ)*m*(1/2^X) = m*(1/2^X) + (m*(1/2^X)+m*(1/2^X)) by ring,
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]

end
end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic
