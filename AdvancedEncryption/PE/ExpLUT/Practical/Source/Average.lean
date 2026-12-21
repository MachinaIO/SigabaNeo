import PE.ExpLUT.Practical.Source.Signs
import PE.ExpLUT.Practical.Source.Midpoint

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

variable {n : ℕ} {α : Type}

def randomSigns (n : ℕ) : PMF (Signs n) :=
  ⟨fun _ => (Fintype.card (Signs n):ℝ≥0∞)⁻¹,by
    have hx : (Fintype.card (Signs n):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos.ne')
    have h : ∑' _ : Signs n, (Fintype.card (Signs n):ℝ≥0∞)⁻¹ = 1 := by
      rw [tsum_fintype,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
        ENNReal.mul_inv_cancel hx (ENNReal.natCast_ne_top _)]
    exact h ▸ CompleteLattice.summable.hasSum⟩

theorem symmetrize (f : (Seed p → ℤ) → PMF α) :
    ((sphereLaw (Seed p) grid_pos).bind fun z =>
      (randomSigns p.n).bind fun u => f (signed (p := p) u z)) =
    (sphereLaw (Seed p) grid_pos).bind f := by
  rw [PMF.bind_comm]
  refine (show _ = (randomSigns p.n).bind (fun _ =>
    (sphereLaw (Seed p) grid_pos).bind f) from ?_).trans (PMF.bind_const _ _)
  apply congrArg
  funext u
  ext a
  rw [PMF.bind_apply,PMF.bind_apply]
  let E := Equiv.ofBijective _ (signed_twice (p := p) u).bijective
  conv_rhs => rw [← E.tsum_eq]
  refine tsum_congr fun z => ?_
  change _ = sphereLaw (Seed p) grid_pos (signed (p := p) u z) * _
  rw [signed_prob]
  rfl

theorem signs_bind {f g : Signs n → PMF α} {q : Signs n → ℝ} {c : ℝ}
    (hz : ∀ u, 0 ≤ q u) (h : ∀ u, CloseTo (f u) (g u) (ENNReal.ofReal (q u)))
    (hm : ∑ u, q u ≤ count n * c) :
    CloseTo ((randomSigns n).bind f) ((randomSigns n).bind g) (ENNReal.ofReal c) := by
  intro F
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply,tsum_fintype,tsum_fintype]
  refine (Finset.sum_le_sum fun u _ =>
    mul_le_mul_right (h u F) ((randomSigns n) u)).trans ?_
  simp only [mul_add,Finset.sum_add_distrib]
  refine add_le_add le_rfl ?_
  change (∑ u, (Fintype.card (Signs n):ℝ≥0∞)⁻¹*ENNReal.ofReal (q u)) ≤ _
  rw [← Finset.mul_sum,← ENNReal.ofReal_sum_of_nonneg (fun u _ => hz u)]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal hm) _).trans ?_
  have hx : (Fintype.card (Signs n):ℝ≥0∞) ≠ 0 := by exact_mod_cast (Fintype.card_pos.ne')
  unfold count
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _),ENNReal.ofReal_natCast,← mul_assoc,
    ENNReal.inv_mul_cancel hx (ENNReal.natCast_ne_top _),one_mul]

def MeanBound (I : Input p) (P : Profile p) (c : ℝ) :=
  ∀ z ∈ good (Seed p), (∑ u : Signs p.n,
    displacementSq I P (signed (p := p) u z)) ≤ count p.n*(2*c^2-2*ε^2)

theorem mean_bound {c : ℝ} (a : Scalars P s γ K L) (r : Check P I.T s U)
    (hupper : pre P + localCost s K L ≤ b) (hpos : 0 < b)
    (ht : Table P d e) (hs : p.n*e^2 ≤ t^2) (hp : 0 < t) (hu : t ≤ 1/1000)
    (hg : P.grid = 48) (hc : P.seedCut = radius)
    (hm : fixedLoss P + linearLoss b * (p.mB*(p.n*(1.415*LDL.ulp (bits P))^2)) ≤
      2*c^2-2*ε^2) : MeanBound I P c := by
  intro z hz
  have he := Finset.sum_le_sum (s := Finset.univ) fun u =>
    fun _ => point_bound a r hupper hpos ht hs hp hu (signed (p := p) u z)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] at he
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  apply (mul_le_mul_iff_right₀ hn).mp
  refine he.trans ?_
  have hw := signed_total P hg hc hz
  unfold count at hw ⊢
  linarith only [mul_le_mul_of_nonneg_left hw (by unfold linearLoss; positivity : 0 ≤ linearLoss b),
    mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ (p.n:ℝ)*(Fintype.card (Signs p.n):ℝ))]

variable [NeZero p.q]

theorem center_average (I : Input p) (P : Profile p) (hg : P.grid = 48)
    (hu : 20.9 ≤ variance P.roundingStd) (hn : p.mB*p.n ≤ 2^24)
    {v : Accuracy} (h : ErrorBound v I P (perUnit (matrix I P)))
    {c : ℝ} (hc : 0 < c) (hm : MeanBound I P c) :
    CloseTo (untruncated (scheme I P))
      ((linearLaw grid_pos P.roundingPos (perUnit (matrix I P))).map projectCol)
      (ENNReal.ofReal (0.155*c) + ENNReal.ofReal (1/2^96)) := by
  rw [seed_eq I P hg, linearLaw, PMF.map_bind,← symmetrize,← symmetrize
    (fun z => (rounding P.roundingPos (perUnit (matrix I P) *ᵥ realVec z)).map projectCol)]
  apply CloseTo.mono _ (add_le_add le_rfl (seed_tail (κ := Seed p) (by simpa [Seed] using hn)))
  refine bind_good _ fun z hz => ?_
  let d (u : Signs p.n) := displacementSq I P (signed (p := p) u z)
  let m (u) := max ε (Real.sqrt (d u/2))
  have pos (u) : 0 < m u := lt_of_lt_of_le (by norm_num [ε]) (le_max_left _ _)
  have hhi (u) : m u ≤ 1 := by
    have hk : d u ≤ 2*v.c^2 := h _ (signed_good (p := p) u hz)
    exact max_le (by norm_num [ε]) (Real.sqrt_le_iff.mpr ⟨by norm_num,
      by nlinarith [v.hi,positive v]⟩)
  let a u : Accuracy := ⟨m u,0,le_max_left _ _,hhi u,le_rfl,by norm_num⟩
  refine signs_bind (q := fun u => 0.155*m u) (fun u => mul_nonneg (by norm_num) (pos u).le)
    (fun u => ?_) ?_
  · have ht : d u ≤ 2*(a u).c^2 := by
      have he : Real.sqrt (d u/2) ≤ (a u).c := le_max_right _ _
      linarith [Real.sq_sqrt (show 0 ≤ d u/2 from div_nonneg (dot_nonneg _) (by norm_num)),pow_le_pow_left₀ (Real.sqrt_nonneg _) he 2]
    exact (midpoint_tv (a u) P.roundingPos hu (by simpa [Coordinate,Params.mB] using hn)
      _ _ ht).map projectCol
  · have he (u) : 4*c*m u ≤ d u + 2*ε^2 + 2*c^2 := by
      have hd : 0 ≤ d u := dot_nonneg _
      have hb : (m u)^2 ≤ ε^2 + d u/2 := by
        unfold m
        rcases le_total ε (Real.sqrt (d u/2)) with e|e
        · rw [max_eq_right e,Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ε]
        · rw [max_eq_left e]; linarith
      linarith [sq_nonneg (m u-c)]
    have hx := Finset.sum_le_sum (s := Finset.univ) fun i _ => he i
    rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_add_distrib,Finset.sum_const,
      Finset.sum_const,Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul] at hx
    have ht : ∑ u, d u ≤ count p.n*(2*c^2-2*ε^2) := hm _ hz
    rw [← Finset.mul_sum]
    apply (mul_le_mul_iff_right₀ hc).mp
    unfold count at *
    linarith only [hx,ht]

end
end AdvancedEncryption.ExpLUT.Practical.Source
