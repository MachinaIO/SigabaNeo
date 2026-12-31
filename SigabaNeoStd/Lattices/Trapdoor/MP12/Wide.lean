import SigabaNeoStd.Lattices.Trapdoor.MP12.Envelope

/-!
# SamplePre in the wide-perturbation regime

When the public width dominates the largest digit correction, sampling
a full spherical perturbation and applying a deterministic short section
already gives statistical closeness to the public coset Gaussian.
This is the finite-circuit regime. It requires a stronger width condition
than the covariance-corrected sampler used for short GPU outputs.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

open Matrix Cslib.Probability

namespace Wide

variable {m n a q B : ℕ} {s δ : ℝ}
variable {A : Matrix (Fin a) (Fin m) (ZMod q)} {u : Fin a → ZMod q}
variable {T : (Fin a → ZMod q) → ZV m}

def project (A : Matrix (Fin a) (Fin m) (ZMod q))
    (T : (Fin a → ZMod q) → ZV m) (u : Fin a → ZMod q) (p : ZV m) : ZV m :=
  p + T (u - syn A p)

theorem project_syn (hT : ∀ v, syn A (T v) = v) (u : Fin a → ZMod q) (p : ZV m) :
    syn A (project A T u p) = u := by
  rw [project, syn_add, hT, add_sub_cancel]

theorem project_sub (hT : ∀ v, syn A (T v) = v) {x : ZV m} (hx : syn A x = u)
    (v : Fin a → ZMod q) : project A T u (x - T v) = x := by
  have he : syn A (x - T v) + v = u := by
    exact (congrArg (syn A (x - T v) + ·) (hT v).symm).trans (by
      rw [← syn_add, sub_add_cancel, hx])
  rw [project, show u - syn A (x - T v) = v from sub_eq_iff_eq_add'.mpr he.symm, sub_add_cancel]

variable [NeZero q]

/-- A public Gaussian sample, translated back by the correction of an
independent uniform syndrome. Projection recovers the original sample. -/
def undo (T : (Fin a → ZMod q) → ZV m) (d : PMF (ZV m)) : PMF (ZV m) :=
  d.bind fun x ↦ (PMF.uniformOfFintype (Fin a → ZMod q)).map fun v ↦ x - T v

theorem undo_law (hT : ∀ v, syn A (T v) = v) {hs : 0 < s} {d : PMF (ZV m)}
    (hd : cosetGauss A u s hs = some d) :
    (undo T d).map (project A T u) = d ∧
      ∃ c : ℝ≥0∞, ∀ p, undo T d p * c = rho (sq (realV (project A T u p))/s^2) := by
  obtain ⟨C,hC,_,hc⟩ := fiber_apply hd
  have supp {x} (hx : d x ≠ 0) : syn A x = u := by
    by_contra he
    have h := hc x
    rw [fiberWeight, ite_eq_right he] at h
    exact (mul_ne_zero hx hC.ne') h.symm
  refine ⟨?_, ↑(Fintype.card (Fin a → ZMod q)) * C, fun p ↦ ?_⟩
  · rw [undo, PMF.map_bind]
    refine Eq.trans ?_ d.bind_pure
    refine PMF.bind_congr_on_support d _ _ fun x hx ↦ ?_
    rw [PMF.map_comp, show (project A T u ∘ fun v ↦ x - T v) = Function.const _ x from
      funext (project_sub hT (supp ((PMF.mem_support_iff _ _).mp hx))), PMF.map_const]
  · let x := project A T u p
    have hx : syn A x = u := project_syn hT _ _
    have h := hc x
    rw [fiberWeight, ite_eq_left hx] at h
    rw [h, undo, PMF.bind_apply, tsum_eq_single x]
    · have hi : Function.Injective (fun v ↦ x - T v) := by
        intro v w he
        have et : T v = T w := sub_right_inj.mp he
        exact (hT v).symm.trans ((congrArg (syn A) et).trans (hT w))
      have eq := PMF.map_apply_of_injective (PMF.uniformOfFintype (Fin a → ZMod q)) hi
        (u - syn A p)
      rw [show x - T (u - syn A p) = p from add_sub_cancel_right _ _] at eq
      rw [eq, PMF.uniformOfFintype_apply, mul_assoc, ← mul_assoc
          (↑(Fintype.card (Fin a → ZMod q)) : ℝ≥0∞)⁻¹,
        ENNReal.inv_mul_cancel (by exact_mod_cast Fintype.card_pos.ne')
          (ENNReal.natCast_ne_top _), one_mul]
    · intro y hy
      by_cases hdy : d y = 0
      · rw [hdy, zero_mul]
      rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
      intro v
      rw [ite_eq_right]
      intro he
      apply hy
      exact (project_sub hT (supp hdy) v).symm.trans (congrArg (project A T u) he.symm)

theorem project_close (hT : ∀ v, syn A (T v) = v) (hb : ∀ v i, (T v i).natAbs ≤ B)
    (hs : 7 ≤ s) (hd : 0 ≤ δ) (hd' : δ ≤ 1) (hB : 8 * (B:ℝ) ≤ δ*s)
    (u : Fin a → ZMod q) :
    ∃ d, cosetGauss A u s (by linarith) = some d ∧
      CloseTo ((vector fun _ ↦ scalar hs 0).map (project A T u)) d
        (ENNReal.ofReal (m*δ) + ENNReal.ofReal (m*δ)) := by
  have he := (cosetGauss_isSome_iff A u s (by linarith)).mpr ⟨T u,hT u⟩
  obtain ⟨d,hg⟩ := Option.isSome_iff_exists.mp he
  obtain ⟨hu, c, hw⟩ := undo_law hT hg
  have h₁ := close_floor (m := m) hs hd hd' hB (vector fun _ ↦ scalar hs 0)
    id (scalarMass s 0 ^ m) (spherical_apply hs) (by intro z i; simp)
  have h₂ := close_floor hs hd hd' hB (undo T d) (project A T u) c hw
    (by intro p i; simpa [project] using hb (u - syn A p) i)
  have hm := (h₁.trans h₂.symm).map (project A T u)
  rw [hu] at hm
  exact ⟨d, hg, hm⟩

end Wide

end
end SigabaNeo.Lattices.Trapdoor.MP12
