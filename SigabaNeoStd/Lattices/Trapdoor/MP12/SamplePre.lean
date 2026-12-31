import SigabaNeoStd.Lattices.Trapdoor.MP12.Gadget
import SigabaNeoStd.Lattices.Trapdoor.MP12.Perturb
import SigabaNeoStd.Lattices.Trapdoor.MP12.Comparison
import SigabaNeoStd.Lattices.Trapdoor.Family.Law

/-!
# Statistical SamplePre for a public matrix

Fix the public matrix and the target. A short integer X with AX = G
suffices, including simulated trapdoors with a different matrix layout.
The reference law is the library's cosetGauss, with no trapdoor input.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

variable {ℓ : ℕ}

open Matrix Cslib.Probability

variable {a m k b n q : ℕ} {s g : ℝ}

abbrev Integral (m k : ℕ) := Matrix (Fin m) (Fin k) ℤ

def realM (X : Integral m k) := X.map (Int.castRingHom ℝ)

def syn (A : Matrix (Fin a) (Fin m) (ZMod q)) (x : ZV m) :=
  A *ᵥ fun j ↦ (x j : ZMod q)

variable {A : Matrix (Fin a) (Fin m) (ZMod q)} {X : Integral m k}
  {G : ZV k → Fin a → ZMod q} {draw : (Fin a → ZMod q) → PMF (ZV k)}

theorem real_sub_mulVec (x : ZV m) (X : Integral m k) (z : ZV k) :
    realV (x - X *ᵥ z) = realV x - realM X *ᵥ realV z := by
  funext i
  simp only [realV, Pi.sub_apply, Int.cast_sub]
  exact congrArg ((x i:ℝ) - ·) ((Int.castRingHom ℝ).map_mulVec X z i)

theorem syn_add (x y : ZV m) : syn A (x+y) = syn A x + syn A y := by
  have he : (fun i ↦ ((x+y) i : ZMod q)) =
      (fun i ↦ (x i : ZMod q)) + (fun i ↦ (y i : ZMod q)) := by funext i; simp
  rw [syn, he, mulVec_add]
  rfl

/-- The only algebraic property required of the trapdoor. -/
def Represents (A : Matrix (Fin a) (Fin m) (ZMod q)) (X : Integral m k)
    (G : ZV k → Fin a → ZMod q) : Prop := ∀ z, syn A (X *ᵥ z) = G z

def samplePre (A : Matrix (Fin a) (Fin m) (ZMod q)) (X : Integral m k)
    (h : Gap (realM X) s g) (draw : (Fin a → ZMod q) → PMF (ZV k))
    (u : Fin a → ZMod q) : PMF (ZV m) :=
  h.perturb.bind fun p ↦ (draw (u - syn A p)).map fun z ↦ p + X *ᵥ z

theorem samplePre_mem (hx : Represents A X G) (h : Gap (realM X) s g)
    (hl : Balanced ℓ k draw G (fun z ↦ rho (sq (realV z)/g^2))) (u : Fin a → ZMod q)
    {x : ZV m} (hm : x ∈ (samplePre A X h draw u).support) : syn A x = u := by
  obtain ⟨p, _, hp⟩ := (PMF.mem_support_bind_iff _ _ _).mp hm
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hp
  rw [syn_add, hx, hl.correct hz, add_sub_cancel]

theorem samplePre_apply (h : Gap (realM X) s g) (u : Fin a → ZMod q) (x : ZV m) :
    samplePre A X h draw u x =
      ∑' z, h.perturb (x - X *ᵥ z) * draw (u - syn A (x - X *ᵥ z)) z := by
  rw [samplePre, PMF.bind_apply]
  simp only [PMF.map_apply, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun z ↦ ?_
  rw [tsum_eq_single (x-X *ᵥ z)]
  · simp
  · intro p hp
    rw [ite_eq_right, mul_zero]
    exact fun he ↦ hp (eq_sub_iff_add_eq.mpr he.symm)

def fiberWeight (A : Matrix (Fin a) (Fin m) (ZMod q)) (s : ℝ) (u : Fin a → ZMod q) (x : ZV m) :=
  if syn A x = u then rho (sq (realV x)/s^2) else 0

/-- Sum over all ways of producing x. The gadget normalizer is uniform over
residual syndromes. The remaining normalizer can depend on x only by a shift. -/
theorem samplePre_band (hx : Represents A X G) (h : Gap (realM X) s g)
    (hl : Balanced ℓ k draw G (fun z ↦ rho (sq (realV z)/g^2))) (u : Fin a → ZMod q) :
    ∃ d : ℝ≥0∞, 0 < d ∧ d < ⊤ ∧ ∀ x, Band ℓ k (samplePre A X h draw u x * d)
      (fiberWeight A s u x * mass (precision (realM X) s g) (shift (realM X) s g (realV x))) := by
  obtain ⟨d, hd, ht, hl⟩ := hl
  refine ⟨perturbMass (realM X) s g * d, ENNReal.mul_pos h.mass_pos.ne' hd.ne',
    ENNReal.mul_lt_top h.mass_lt_top ht, fun x ↦ ?_⟩
  rw [samplePre_apply, ← ENNReal.tsum_mul_right, mass, ← ENNReal.tsum_mul_left]
  apply Band.sum
  intro z
  let p := x - X *ᵥ z
  have e : G z = u - syn A p ↔ syn A x = u := by
    rw [← hx, eq_sub_iff_add_eq, add_comm, ← syn_add, sub_add_cancel]
  have l := (hl (u - syn A p) z).scale (rho (cost (realM X) s g (realV p)))
  rw [mul_mul_mul_comm, h.perturb_apply]
  unfold fiberWeight
  split_ifs with hy
  · rw [ite_eq_left (e.mpr hy), ← rho_add, h.complete] at l
    have he : realV p + realM X *ᵥ realV z = realV x := by
      unfold p
      rw [real_sub_mulVec, sub_add_cancel]
    rw [he, rho_add] at l
    exact l
  · rw [ite_eq_right (mt e.mp hy), mul_zero] at l
    rw [zero_mul]
    exact l

theorem fiber_apply {u : Fin a → ZMod q} {hs : 0 < s} {d : PMF (ZV m)}
    (hd : cosetGauss A u s hs = some d) :
    ∃ c : ℝ≥0∞, 0 < c ∧ c < ⊤ ∧ ∀ x, fiberWeight A s u x = d x * c := by
  obtain ⟨M,hM,hp⟩ := Family.cosetGauss_apply A u hs hd
  refine ⟨ENNReal.ofReal M, ENNReal.ofReal_pos.mpr hM, ENNReal.ofReal_lt_top, fun x ↦ ?_⟩
  rw [hp, fiberWeight, syn]
  split_ifs
  · rw [ENNReal.div_mul_cancel (ENNReal.ofReal_pos.mpr hM).ne' ENNReal.ofReal_ne_top]
    unfold rho ProbabilityTheory.gaussianWeight
    rw [EuclideanSpace.norm_sq_eq]
    simp [embed, sq, realV]
    congr 2
    ring
  · rw [zero_mul]

/-- Uniform in the target and the choice of a valid, short trapdoor. -/
theorem samplePre_close (hw : 16 * amp ℓ ≤ g) (hx : Represents A X G) (h : Gap (realM X) s g)
    (hl : Balanced ℓ k draw G (fun z ↦ rho (sq (realV z)/g^2))) (u : Fin a → ZMod q)
    {d : PMF (ZV m)} (hd : cosetGauss A u s h.s_pos = some d) :
    CloseTo (samplePre A X h draw u) d (ENNReal.ofReal (preError ℓ k)) := by
  obtain ⟨a, _, _, hp⟩ := samplePre_band hx h hl u
  obtain ⟨c, hc, ht, hm⟩ := h.normalizer hw
  obtain ⟨b, hb, hb', hj⟩ := fiber_apply hd
  refine compare_bands (ENNReal.mul_pos hb.ne' hc.ne') (ENNReal.mul_lt_top hb' ht) hp ?_
  intro x
  rw [← mul_assoc, ← hj]
  exact (hm _).scale _

theorem samplePre_exists (hw : 16 * amp ℓ ≤ g) (hx : Represents A X G) (h : Gap (realM X) s g)
    (hl : Balanced ℓ k draw G (fun z ↦ rho (sq (realV z)/g^2))) (u : Fin a → ZMod q) :
    ∃ d, cosetGauss A u s h.s_pos = some d ∧
      CloseTo (samplePre A X h draw u) d (ENNReal.ofReal (preError ℓ k)) := by
  obtain ⟨x,hx'⟩ := (samplePre A X h draw u).support_nonempty
  have he : (cosetGauss A u s h.s_pos).isSome :=
    (cosetGauss_isSome_iff _ _ _ _).mpr ⟨x, samplePre_mem hx h hl u hx'⟩
  obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp he
  exact ⟨d, hd, samplePre_close hw hx h hl u hd⟩


/-- Even a differently shaped secret giving the same public matrix can be
substituted, at a cost of two comparisons with the same public law. -/
theorem samplePre_hides (hw : 16 * amp ℓ ≤ g) {Y : Integral m k}
    (hx : Represents A X G) (hy : Represents A Y G)
    (h : Gap (realM X) s g) (h' : Gap (realM Y) s g)
    (hl : Balanced ℓ k draw G (fun z ↦ rho (sq (realV z)/g^2))) (u : Fin a → ZMod q) :
    CloseTo (samplePre A X h draw u) (samplePre A Y h' draw u)
      (ENNReal.ofReal (preError ℓ k) + ENNReal.ofReal (preError ℓ k)) := by
  obtain ⟨d, hd, h₁⟩ := samplePre_exists hw hx h hl u
  exact h₁.trans (samplePre_close hw hy h' hl u hd).symm

/-- Instantiate SamplePre with the explicit positional sampler. -/
theorem radix_preimage [NeZero q] {w : ℕ} (hR : Profile q b w g ℓ)
    (e : Fin a × Fin w ≃ Fin k) (hx : Represents A X (gadget q b e))
    (h : Gap (realM X) s g) (u : Fin a → ZMod q) :
    let p := samplePre A X h (sampleG hR e) u
    (∀ x ∈ p.support, syn A x = u) ∧
      ∃ d, cosetGauss A u s h.s_pos = some d ∧
        CloseTo p d (ENNReal.ofReal (preError ℓ k)) :=
  ⟨fun _ he ↦ samplePre_mem hx h (sampleG_law hR e) u he,
    samplePre_exists hR.prefixRadix.width_ge hx h (sampleG_law hR e) u⟩

end
end SigabaNeo.Lattices.Trapdoor.MP12
