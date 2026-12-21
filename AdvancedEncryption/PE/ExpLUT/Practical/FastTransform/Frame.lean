import PE.ExpLUT.Practical.FastTransform.Spectral
import PE.ExpLUT.Practical.FastTransform.Covariance

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {s γ K L U e t h g b δ : ℝ}

theorem rows_errorQ (hs : Spectral (P.roots - idealRoots p d) t) (y : Coordinate p → ℝ) :
    es (ftRows P.roots y - ftRows (idealRoots p d) y) ≤ t^2*(p.n*(y ⬝ᵥ y)) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have he := hs (fun i => (y (a,i):ℂ))
  simp only [action,energy,Pi.sub_apply,sub_mul,Finset.sum_sub_distrib,Complex.norm_real,
    Real.norm_eq_abs,sq_abs] at he
  simpa only [Pi.sub_apply,energy,ftRows,ft,sq] using he

theorem adj_defectQ (hs : Spectral (P.roots - idealRoots p d) t) (w : CV p.n) :
    energy (adj (p := p) P.roots w - adj (p := p) (idealRoots p d) w) ≤ t^2*(p.n*energy w) := by
  simpa only [action,Source.dual,adj,Pi.sub_apply,map_sub,sub_mul,Finset.sum_sub_distrib,
    energy] using hs.dual w

theorem real_adjQ (ht : Table P d e) (hs : Spectral (P.roots - idealRoots p d) t) (hp : 0 < t)
    (w : CV p.n) :
    |(∑ i, (adj (p := p) P.roots w i).re^2) - p.n*energy w| ≤
    (2*t+3*t^2)*(p.n*energy w) + p.n*energy (w-reflect (p := p) w) := by
  let x := adj (p := p) P.roots w
  let y := adj (p := p) (idealRoots p d) w
  have h : energy (x-y) ≤ t^2*(p.n*energy w) := adj_defectQ hs w
  have hx := en_change hp (adj_exact ht.size w).le h
  change |energy x-energy y| ≤ _ at hx
  rw [show energy y = _ from adj_exact ht.size w] at hx
  have ha (i : Fin p.n) :
      ‖x i‖^2 - (x i).re^2 ≤ 2*‖(x-y) i‖^2 +
      ‖adj (p := p) (idealRoots p d) (w-reflect (p := p) w) i‖^2 := by
    rw [adj_reflect ht.size]
    change _ ≤ 2*‖x i-y i‖^2 + ‖y i - conj (y i)‖^2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    nlinarith [sq_nonneg ((x i).re-(y i).re),sq_nonneg ((x i).im-2*(y i).im),sq_nonneg (y i).im]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum] at hb
  change energy x - (∑ i, (x i).re^2) ≤ 2*energy (x-y) + energy _ at hb
  rw [adj_exact ht.size] at hb
  have he : (∑ i, (x i).re^2) ≤ energy x := Finset.sum_le_sum fun i _ => by
    rw [Complex.sq_norm,Complex.normSq_apply]; nlinarith [sq_nonneg (x i).im]
  change |(∑ i, (x i).re^2)-_| ≤ _
  rw [abs_le] at hx ⊢
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.n) (en_pos (w-reflect (p := p) w)),
    mul_nonneg (sq_nonneg t) (mul_nonneg (Nat.cast_nonneg (α := ℝ) p.n) (en_pos w))]

theorem frameQ (ht : Table P d e) (hs : Spectral (P.roots - idealRoots p d) t) (hp : 0 < t) (w : Spectrum p) :
    frameLoss P w ≤ (2*t+3*t^2)*(p.n*es w)+p.n*es (w-Source.flip w) := by
  unfold frameLoss
  rw [dotProduct,← Equiv.sum_comp (perm p),Fintype.sum_prod_type,Finset.sum_comm
    (f := fun j a => ‖w a j‖^2)]
  simp only [adj_entry,← sq]
  change |(∑ a, ∑ i, (adj (p := p) P.roots (w a) i).re^2) - p.n*es w| ≤ _
  unfold es
  rw [Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => real_adjQ ht hs hp (w a))

theorem frame_boundQ (ht : Table P d e) (hs : Spectral (P.roots - idealRoots p d) t) (hp : 0 < t)
    {x y : Spectrum p} {Y : ℝ}
    (hy : es y ≤ b*Y) (hxy : es (x-y) ≤ t^2*(b*Y))
    (ha : es (y-Source.flip y) ≤ flipCost P b h δ * Y) :
    frameLoss P x ≤ frameCost P b h δ t * (p.n*Y) := by
  have hx : es x ≤ (1+2*t+t^2)*b*Y := by linarith [(abs_le.mp (es_change hp hy hxy)).2]
  have hf : es (x-Source.flip x) ≤ (8*t^2*b + 2*flipCost P b h δ)*Y := by
    linarith [flip_err x y]
  refine (frameQ ht hs hp x).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by unfold frameCost;ring)

theorem spectral_residual {N : ℕ} {u : Accuracy}
    (ht : Table (pf P d) d e) (hs : Spectral ((pf P d).roots - idealRoots p d) t) (hi : Spectral ((ps P d).roots - idealRoots p d) t) (hp : 0 < t)
    (r : Cert d I s) (hr : Near d I h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    (hb : totalCost P s K L b h δ t ≤ (N:ℝ)^2*u.d) :
    Residual u I P (linearMapQ d I P) N := by
  intro z
  let x := slotAdj d I P (ftRows (S p d) z)
  let y := slotAdj d I P (ftRows (idealRoots p d) z)
  let Y := p.n * (z ⬝ᵥ z)
  let V := quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) z
  have hy : es y ≤ b*Y := (back_boundQ c r hc.full _).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hxy : es (x-y) ≤ t^2*(b*Y) := by
    unfold x y
    rw [← back_subQ]
    refine (back_boundQ c r hc.full _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rows_errorQ hi z) hc.bp
  have ha : es (y-Source.flip y) ≤ flipCost P b h δ * Y :=
    (pairedQ ht.size r hr c hc (exact_flip ht.size z)).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hf := frame_boundQ ht hs hp hy hxy ha
  rw [frame_convert, show frameCost (pf P d) b h δ t = frameCost P b h δ t from rfl] at hf
  have hv : |es y - p.n*V| ≤ modelCost P s K L h * Y :=
    ideal_backQ ht.size c r hr hc.sp hc.hp z
  have hm : |es x - p.n*V| ≤ ((2*t+t^2)*b + modelCost P s K L h)*Y := by
    refine (abs_sub_le _ _ _).trans ((add_le_add (es_change hp hy hxy) hv).trans ?_)
    exact le_of_eq (by ring)
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  rw [scaled_diffQ]
  change |whiteAdj (pf P d) x ⬝ᵥ whiteAdj (pf P d) x - p.n*(p.n*V)| ≤ _
  refine (abs_sub_le _ _ _).trans ((add_le_add hf ?_).trans
    (show _ + p.n*(((2*t+t^2)*b + modelCost P s K L h)*Y) ≤ _ from ?_))
  · rw [← mul_sub,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hm hn.le
  · have hi := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (sq_nonneg (p.n:ℝ)) (dot_nonneg z))
    unfold totalCost at hi
    unfold Y
    linarith

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
