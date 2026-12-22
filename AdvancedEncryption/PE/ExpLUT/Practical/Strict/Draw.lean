import PE.ExpLUT.Practical.SourceTVChecks

namespace AdvancedEncryption.ExpLUT.Practical.Source.Strict
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {ι κ : Type} [Fintype ι] [Fintype κ]
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m d : ℕ}
variable {s γ K L U e t h g b δ : ℝ}

open BlockSampler BlockSampler.IntegerTable
open SigabaNeo Cslib SigabaNeo.Lattices ZLattice

/- Retain the capped comparison against the ideal scalar through to
the actual draw, without converting back to a one-trial excess. -/
theorem scalar_distance {t : BlockSampler.Table} {s : ℝ} {hp : 0 < s} {a : ℤ}
    (h : ScalarComparison t hp a 64)
    (hn : gaussianUpper t s a 64 ≤ ENNReal.ofReal (1/2^50 - 1/2^72))
    (μ : PMF ℤ) (hm : CloseTo μ (CDT.roundIdeal hp a 64) (ENNReal.ofReal (1/2^72))) :
    discrepancy t μ ≤ ENNReal.ofReal (1/2^50) := by
  have ht := h.1.mono hn
  rw [FiniteSampler.sample_law] at ht
  apply (CDT.Block.tv_iff _ _ _ _ _).mp
  apply (ht.trans (hm.symm.map some)).mono
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), sub_add_cancel]

open SamplerError

theorem seed_scalar (S : Scheme p) (hg : S.seedStd = 2^48)
    (hc : S.seedCut = 24 * 2^48) (hk : S.bits = 128) :
    CloseTo (seedSpec S)
      (CDT.roundIdeal (show 0 < Real.sqrt (2 * Real.pi) * 2^48 by positivity) 0 64)
      (ENNReal.ofReal (1/2^72)) := by
  have hlo : 2 ≤ Real.sqrt (2 * Real.pi) :=
    Real.le_sqrt_of_sq_le (by linarith [Real.pi_gt_three])
  have hhi : Real.sqrt (2 * Real.pi) ≤ 3 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hw : 1 ≤ Real.sqrt (2 * Real.pi) * S.seedStd := by
    rw [hg]; push_cast; linarith
  have hcut : Real.sqrt (2 * Real.pi) * S.seedStd * Real.sqrt (64:ℕ) ≤ S.seedCut := by
    rw [hg, hc]; push_cast
    rw [show Real.sqrt 64 = 8 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]
    linarith
  have he : integerNoise S.seedStd =
      CDT.roundIdeal (show 0 < Real.sqrt (2 * Real.pi) * 2^48 by positivity) 0 64 := by
    unfold integerNoise
    dsimp only
    rw [dite_eq_left (by linarith)]
    have ez : CDT.center 0 64 = 0 := by ext; simp [CDT.center]
    unfold gaussZ CDT.roundIdeal
    rw [ez]
    have hb : (discreteGaussian (perp B0) _ (show 0 < Real.sqrt (2 * Real.pi) * S.seedStd
        by linarith) 0 >>= fun a => pure (a : EuclideanSpace ℝ (Fin 1))) =
        (discreteGaussian (perp B0) _ (show 0 < Real.sqrt (2 * Real.pi) * S.seedStd
        by linarith) 0).map Subtype.val := rfl
    rw [hb, PMF.map_comp]
    have hs : Real.sqrt (2 * Real.pi) * (S.seedStd : ℝ) = Real.sqrt (2 * Real.pi) * 2^48 := by
      rw [hg]; push_cast; rfl
    generalize_proofs h₁ h₂
    exact congrArg (PMF.map (fun z : perp B0 => toInt (z : EuclideanSpace ℝ (Fin 1)) 0))
      (by congr 1)
  rw [← he]
  unfold seedSpec
  apply ((CDT.compile_tv _ _ _).trans (rejection_tv _ _ _)).mono
  rw [← ENNReal.ofReal_toReal (PMF.toOuterMeasure_ne_top _ _),
    ← ENNReal.ofReal_add (CDT.quant_nonneg _ _) ENNReal.toReal_nonneg]
  apply ENNReal.ofReal_le_ofReal
  refine (add_le_add le_rfl (CDT.tail_le _ _ _ hw hcut)).trans ?_
  norm_num [CDT.quant, CDT.loss, hc, hk]

variable (I : Input p) (P : Profile p) (D : Tables p)

structure DrawBounds : Prop where
  grid : discrepancy D.seed (seedSpec (scheme I P)) ≤ ENNReal.ofReal (1/2^50)
  rounding : ∀ a, discrepancy (D.rounding a)
    (CDT.roundDraw (scheme I P).pos a P.gadget.f P.roundCut P.gadget.k) ≤ ENNReal.ofReal (1/2^50)
  digit : ∀ v e d, discrepancy (D.gadget v e d) (finiteDigit P v e d) ≤ ENNReal.ofReal (1/2^50)

theorem draw_bounds (h : Initialized P factors)
    (sur : Surrogate P) (tables : GaussianTables P (generated P factors h))
    (checks : GaussianChecks P (generated P factors h)) :
    DrawBounds I P (generated P factors h) := by
  refine ⟨scalar_distance tables.grid checks.grid _ (seed_scalar _ (by simp [scheme, h.grid])
      sur.seed sur.cdtBits), ?_, ?_⟩
  · intro a
    rw [h.precision]
    refine scalar_distance (tables.rounding a) (checks.rounding a) _ ?_
    have hb : Real.sqrt (2 * Real.pi) ≤ 3 :=
      Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
    apply (CDT.round_tv _ _ _ _ _ 64 ?_ ?_).mono
    · apply ENNReal.ofReal_le_ofReal
      norm_num [sur.roundRadius, sur.cdtBits, CDT.quant, CDT.loss]
    · simp only [scheme, sur.rounding]
      linarith [Smoothing.rounding_width]
    · simp only [scheme, sur.rounding, sur.roundRadius]
      norm_num at hb
      norm_num [trapdoorStdDev, show Real.sqrt 64 = 8 by norm_num [Real.sqrt_eq_iff_mul_self_eq]]
      linarith
  · intro v e d
    unfold finiteDigit
    rw [h.precision]
    refine scalar_distance (tables.digit v e d) (checks.digit v e d) _ ?_
    apply (CDT.round_tv _ _ _ _ _ _ (P.gadget.hw e) (P.gadget.hc e)).mono
    apply ENNReal.ofReal_le_ofReal
    norm_num [sur.digitRadius, sur.cdtBits, sur.digitPower, CDT.quant, CDT.loss]

variable [NeZero p.q]

theorem table_bound (h : DrawBounds I P D) :
    CloseTo (BlockSampler.output I P D) ((impl I (scheme I P)).map some)
      (ENNReal.ofReal (calls p * (1/2^50:ℝ))) := by
  apply (output_tv I P D h.rounding h.digit).mono
  rw [overhead, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, calls,
    Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  exact add_le_add (add_le_add (mul_le_mul_right h.grid _) le_rfl) le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
