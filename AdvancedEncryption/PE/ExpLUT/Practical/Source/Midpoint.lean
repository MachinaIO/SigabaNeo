import PE.ExpLUT.Practical.Source.Hellinger

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}

variable [DecidableEq ι] {r : ℚ}

/-- The midpoint law is an affinity witness even at nonintegral centers. -/
theorem midpoint_tv (u : Accuracy) (ht : 0 < r) (hw : 20.9 ≤ variance r)
    (hn : Fintype.card ι ≤ 2^24) (a b : ι → ℝ) (he : (a-b) ⬝ᵥ (a-b) ≤ 2*u.c^2) :
    CloseTo (rounding ht a) (rounding ht b) (ENNReal.ofReal (0.155*u.c)) := by
  let c := (1/2:ℝ) • (a+b)
  have hu : 16 ≤ variance r := by linarith
  have cp := positive u
  apply event_hellinger _ _ (rounding ht c) (by positivity) (by linarith [u.hi])
  intro x
  let w (y : ι → ℝ) := Real.exp (-quad (iso ι r) (realVec x - y) / 2)
  let m := mass (iso ι r)
  have hm (u) : 0 < m u := mass_pos (iso_wide ht hu) ht (fun y => (iso_quad r y).ge) u
  have e (u) : (rounding ht u x).toReal = w u / m u := by
    rw [rounding_apply ht hu, ENNReal.toReal_mul, ENNReal.toReal_inv, kernel,
      ENNReal.toReal_ofReal (Real.exp_pos _).le, ← mass_eq, div_eq_mul_inv (w u)]
  let k := Real.exp (-quad (iso ι r) (a-b) / 8)
  let l := 1-u.c^2*2/167
  have hl : 0 ≤ l := by unfold l; nlinarith [u.hi]
  have hk : l * (1 + 1/2^133) ≤ k := by
    refine le_trans ?_ (Real.add_one_le_exp _)
    rw [iso_quad]
    have h : (a-b) ⬝ᵥ (a-b) / variance r ≤ u.c^2*20/209 := by
      rw [div_le_iff₀ (variance_pos ht)]; linarith [mul_le_mul_of_nonneg_right hw (sq_nonneg u.c)]
    unfold l
    linarith [pow_le_pow_left₀ (by norm_num) u.lo 2]
  have low (y) : l * (w c / m c) ≤ k * w c / m y := by
    have hr : m y ≤ (1+1/2^133) * m c :=
      (div_le_iff₀ (hm c)).mp (mass_ratio (iso_wide ht hu) ht (fun y => (iso_quad r y).ge) hn y c)
    have ha : 0 < w c := Real.exp_pos _
    rw [← mul_div_assoc, div_le_div_iff₀ (hm _) (hm _)]
    refine (mul_le_mul_of_nonneg_left hr (mul_nonneg hl ha.le)).trans ?_
    rw [← mul_assoc, mul_right_comm l]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk ha.le) (hm c).le
  have id : k * w c * (k * w c) = w a * w b := by
    unfold k w c
    simp only [← Real.exp_add, iso_quad, dotProduct_sub, sub_dotProduct, add_dotProduct,
      dotProduct_add, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    congr 1
    ring
  have hl' : 1-(0.155*u.c)^2 ≤ l^2 := by
    unfold l; linarith [sq_nonneg u.c, sq_nonneg (u.c^2)]
  simp only [e]
  refine (mul_le_mul_of_nonneg_right hl' (sq_nonneg _)).trans ?_
  rw [← mul_pow,sq]
  refine (mul_le_mul (low a) (low b) (by
    have := hm c; unfold w; positivity) (by
    have := hm a; unfold k w; positivity)).trans ?_
  rw [div_mul_div_comm, id, div_mul_div_comm]

variable [NeZero p.q]

theorem center_sharp (a : Accuracy) (I : Input p) (P : Profile p) (C : Transform p) (hg : P.grid = 48)
    (hu : 20.9 ≤ variance P.roundingStd) (hn : p.mB*p.n ≤ 2^24) (h : ErrorBound a I P C) :
    CloseTo (untruncated (scheme I P)) ((linearLaw grid_pos P.roundingPos C).map projectCol)
      (ENNReal.ofReal (0.155*a.c) + ENNReal.ofReal (1/2^96)) := by
  rw [seed_eq I P hg, linearLaw, PMF.map_bind]
  apply CloseTo.mono _ (add_le_add le_rfl (seed_tail (κ := Seed p) (by simpa [Seed] using hn)))
  refine bind_good _ fun z hz => ?_
  exact (midpoint_tv a P.roundingPos hu (by simpa [Coordinate, Params.mB] using hn)
    _ _ (h z hz)).map projectCol

end
end AdvancedEncryption.ExpLUT.Practical.Source
