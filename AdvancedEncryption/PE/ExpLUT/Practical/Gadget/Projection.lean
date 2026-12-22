import PE.ExpLUT.Practical.Gadget.Weights

/-! Project independent integer Gaussians to the digit array. All integer
representatives are summed, including arbitrarily large wraps modulo q. -/
namespace AdvancedEncryption.ExpLUT.Practical.Gadget
open Cslib.Probability PreimageSampling GPV Compact SpectralSampler LimbMass
open SigabaNeo.Lattices
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1500000
variable {p : Params}

private theorem prod_tsum_fin (n : ℕ) (f : Fin n → ℤ → ℝ≥0∞) :
    (∏ i, ∑' z, f i z) = ∑' x : Fin n → ℤ, ∏ i, f i (x i) := by
  induction n with
  | zero =>
    rw [tsum_eq_single (fun _ => 0)]
    · simp
    · intro x hx; exact (hx (Subsingleton.elim _ _)).elim
  | succ n ih =>
    rw [Fin.prod_univ_succ, ih (fun i => f i.succ),
      ← (Fin.consEquiv (fun _ : Fin (n+1) => ℤ)).tsum_eq, tsum_prod',
      ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro z
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro x
    rw [Fin.prod_univ_succ]
    simp [Fin.consEquiv]

private theorem prod_tsum {α : Type} [Fintype α] (f : α → ℤ → ℝ≥0∞) :
    (∏ i, ∑' z, f i z) = ∑' x : α → ℤ, ∏ i, f i (x i) := by
  let e := (Fintype.equivFin α).symm
  rw [← e.prod_comp (fun i => ∑' z, f i z), prod_tsum_fin,
    ← (Equiv.arrowCongr e (Equiv.refl ℤ)).tsum_eq]
  apply tsum_congr
  intro x
  rw [← e.prod_comp]
  simp [Equiv.arrowCongr]

def single (P : Profile p) (a : ℤ) := rho P.gadget.s a / ENNReal.ofReal (Mz P.gadget.s)

/-- Reference common mass, normalized by the independent Gaussian partition functions. -/
def unitMass (P : Profile p) :=
  scale P * (ENNReal.ofReal (Mz P.gadget.s))⁻¹ ^ (p.n*p.tau)

private theorem noise_sum (P : Profile p) (u : ZMod p.q) :
    noise p.q P.gadgetStd u = ∑' a : ℤ, if u = (a : ZMod p.q) then single P a else 0 := by
  have hs := width_pos P
  rw [P.widthEq] at hs
  simp only [noise, hs, ↓reduceDIte]
  change (((gaussZ _ hs).map fun z : ℤ => (z : ZMod p.q)).map id) u = _
  rw [PMF.map_id, PMF.map_apply]
  apply tsum_congr
  intro a
  simp only [gaussZ_apply, single, P.widthEq, gw, rho]
  split <;> simp_all

private theorem base_event [NeZero p.q] (I : Input p) (P : Profile p) (z : Digits p) :
    gadgetBase (scheme I P) z = ∏ e : Event p,
      noise p.q P.gadgetStd (z (layout P.ok (e.1,e.2.2)) e.2.1) := by
  simp only [gadgetBase, PMF.pi_apply, scheme]
  rw [← (layout P.ok).prod_comp, Fintype.prod_prod_type, Fintype.prod_prod_type]
  apply Finset.prod_congr rfl
  intro i _
  rw [Fintype.prod_prod_type, Finset.prod_comm]

theorem base_apply [NeZero p.q] (I : Input p) (P : Profile p) (z : Digits p) :
    gadgetBase (scheme I P) z =
      ∑' x : Path p, if z = reduce P.ok x then ∏ e, single P (x e) else 0 := by
  rw [base_event]
  simp_rw [noise_sum]
  rw [prod_tsum]
  apply tsum_congr
  intro x
  by_cases hz : z = reduce P.ok x
  · rw [ite_eq_left hz]
    apply Finset.prod_congr rfl
    intro e _
    exact ite_eq_left ((reduce_iff P.ok x z).mp hz e)
  · rw [ite_eq_right hz]
    obtain ⟨e,he⟩ := not_forall.mp (mt (reduce_iff P.ok x z).mpr hz)
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

/-- For a fixed projected array, the only integer preimages that matter are
those in its own syndrome. Completion enumerates them exactly once. -/
theorem base_paths [NeZero p.q] (I : Input p) (P : Profile p) (z : Digits p) :
    gadgetBase (scheme I P) z =
      ∑' y : Path p, if z = reduce P.ok (complete P.ok (G z) y)
        then ∏ e, single P (complete P.ok (G z) y e) else 0 := by
  rw [base_apply]
  symm
  refine (complete_injective P.ok (G z)).tsum_eq (f := fun x => if z = reduce P.ok x then
      ∏ e, single P (x e) else 0) ?_
  intro x hx
  have hz : z = reduce P.ok x := by
    by_contra hn
    apply hx
    exact ite_eq_right hn
  rw [hz]
  exact complete_range P.ok x

end
end AdvancedEncryption.ExpLUT.Practical.Gadget
