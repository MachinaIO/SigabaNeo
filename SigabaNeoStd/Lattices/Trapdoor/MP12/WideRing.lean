import SigabaNeoStd.Lattices.Homomorphic.GadgetVec
import SigabaNeoStd.Lattices.Trapdoor.MP12.Wide
import SigabaNeoStd.Lattices.Trapdoor.MP12.Ring
import SigabaNeoStd.Lattices.Trapdoor.MP12.Product

/-!
# Polynomial keys with a short correction

All columns carry noise. The correction can be evaluated in the residue
ring: only its centered lift is needed for the distribution estimate.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open SigabaNeo.Lattices.RingMatrix

open scoped ENNReal
noncomputable section

open Matrix Cslib Cslib.Probability
namespace Wide

variable {N q B C : ℕ} [NeZero q] {s δ : ℝ}
variable {ρ ι κ : Type} [Fintype ρ] [Fintype ι] [Fintype κ]

omit [Fintype ι] in
theorem mul_bound (X : Matrix ι κ (Negacyclic (ZMod q) N)) (z : κ → (Negacyclic (ZMod q) N))
    (hX : ∀ i j, cnorm (X i j) ≤ B) (hz : ∀ j, cnorm (z j) ≤ C) (i : ι) :
    cnorm ((X *ᵥ z) i) ≤ flatRows κ N * B * C := by
  refine (cnorm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _j : κ, N * B * C := Finset.sum_le_sum fun j _ ↦
      (cnorm_mul_le _ _).trans (Nat.mul_le_mul (Nat.mul_le_mul_left _ (hX i j)) (hz j))
    _ = _ := by simp [flatRows, Nat.mul_assoc]

omit [Fintype ι] in
/-- For binary digits the correction has one bounded term per scalar coordinate. -/
theorem correction_bound {k : ℕ} (D : GadgetDigits (Negacyclic (ZMod q) N) k)
    {X : Matrix ι (ρ × Fin k) (Negacyclic (ZMod q) N)}
    (hx : ∀ i j, cnorm (X i j) ≤ B) (hd : ∀ x j, cnorm (D.d x j) ≤ 1)
    (v : ρ → Negacyclic (ZMod q) N) (i : ι) :
    cnorm (D.correction X v i) ≤ flatRows (ρ × Fin k) N * B := by
  simpa only [GadgetDigits.correction, Nat.mul_one] using
    mul_bound X (D.decomposeVec v) hx (fun j => hd (v j.1) j.2) i

variable (A : Matrix ρ ι (Negacyclic (ZMod q) N)) (T : (ρ → (Negacyclic (ZMod q) N)) → ι → (Negacyclic (ZMod q) N)) (u : ρ → (Negacyclic (ZMod q) N))

def ringProject (p : ι → (Negacyclic (ZMod q) N)) := p + T (u - A *ᵥ p)

def sectionLift (v : Fin (flatRows ρ N) → ZMod q) : ZV (flatRows ι N) :=
  coeffOrder (fun i ↦ centerLift (T (asPolys v) i))

theorem read_section (v : Fin (flatRows ρ N) → ZMod q) :
    readMod q (sectionLift T v) = T (asPolys v) := by
  funext i
  simp [readMod, sectionLift, reduce_centerLift]

theorem section_syn (hT : ∀ v, A *ᵥ T v = v) (v : Fin (flatRows ρ N) → ZMod q) :
    syn (flatFin A) (sectionLift T v) = v := by
  rw [ringSyn, read_section, hT, coeffOrder_asPolys]

omit [NeZero q] in
theorem section_bound (hb : ∀ v i, cnorm (T v i) ≤ B)
    (v : Fin (flatRows ρ N) → ZMod q) (k : Fin (flatRows ι N)) :
    (sectionLift T v k).natAbs ≤ B := by
  exact (zabs_coeffs_le_cnorm _ _).trans (hb _ _)

theorem read_project (p : ZV (flatRows ι N)) :
    readMod q (project (flatFin A) (sectionLift T) (coeffOrder u) p) =
      ringProject A T u (readMod q p) := by
  have ha (a b : ZV (flatRows ι N)) : readMod (ι := ι) (N := N) q (a + b) =
      readMod q a + readMod q b := by
    funext i
    rw [readMod, show asPolys (ι := ι) (N := N) (a+b) i = asPolys a i + asPolys b i from
      Negacyclic.coeffs_injective rfl, map_add]
    rfl
  have hu (a b : ρ → (Negacyclic (ZMod q) N)) : coeffOrder a - coeffOrder b = coeffOrder (a - b) := rfl
  rw [project, ha, read_section, ringSyn, hu, asPolys_coeffOrder]
  rfl

def perturbation (ι : Type) [Fintype ι] (N q : ℕ) (draw : PMF ℤ) : PMF (ι → Negacyclic (ZMod q) N) :=
  (vector fun _ ↦ draw).map (readMod q)

theorem perturbation_short {draw : PMF ℤ} (hd : ∀ z ∈ draw.support, z.natAbs ≤ C)
    {p : ι → (Negacyclic (ZMod q) N)} (hp : p ∈ (perturbation ι N q draw).support) (i : ι) :
    cnorm (p i) ≤ C := by
  obtain ⟨v,hv,rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  apply (cnorm_le_iff _ _).mpr
  intro j
  exact (zabs_intCast_le (q := q) (v (Fintype.equivFin _ (i,j)))).trans
    (hd _ (vector_support hv _))

omit [Fintype ρ] [NeZero q] in
theorem ringProject_spec (hT : ∀ v, A *ᵥ T v = v) (hb : ∀ v i, cnorm (T v i) ≤ B)
    {p : ι → (Negacyclic (ZMod q) N)} (hp : ∀ i, cnorm (p i) ≤ C) :
    A *ᵥ ringProject A T u p = u ∧ ∀ i, cnorm (ringProject A T u p i) ≤ C + B := by
  constructor
  · rw [ringProject, mulVec_add, hT, add_sub_cancel]
  · intro i
    exact (cnorm_add_le _ _).trans (Nat.add_le_add (hp i) (hb _ i))

theorem ringProject_close (hT : ∀ v, A *ᵥ T v = v) (hb : ∀ v i, cnorm (T v i) ≤ B)
    (hs : 7 ≤ s) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hB : 8 * (B:ℝ) ≤ δ*s)
    {draw : PMF ℤ} {e : ℝ≥0∞} (hc : CloseTo draw (scalar hs 0) e) :
    CloseTo ((perturbation ι N q draw).map (ringProject A T u))
      (ringIdeal A s (by linarith) u) (flatRows ι N * e +
        (ENNReal.ofReal (flatRows ι N * δ) + ENNReal.ofReal (flatRows ι N * δ))) := by
  obtain ⟨d,hg,he⟩ := project_close (section_syn A T hT) (section_bound T hb)
    hs hd hd' hB (coeffOrder u)
  have hv := vector_close (n := flatRows ι N) (p := fun _ ↦ draw)
    (q := fun _ ↦ scalar hs 0) (fun _ ↦ hc)
  have h := ((hv.map _).trans he).map (readMod (ι := ι) (N := N) q)
  rw [PMF.map_comp, show readMod q ∘ project (flatFin A) (sectionLift T) (coeffOrder u) =
      ringProject A T u ∘ readMod q from funext (read_project A T u)] at h
  rw [perturbation, PMF.map_comp, ringIdeal, hg, Option.getD_some]
  exact h

end Wide

end
end SigabaNeo.Lattices.Trapdoor.MP12
