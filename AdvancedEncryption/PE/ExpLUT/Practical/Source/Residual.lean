import PE.ExpLUT.Practical.Source.Pairing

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

def frameCost (P : Profile p) (b h δ t : ℝ) :=
  (2*t+3*t^2)*((1+2*t+t^2)*b) + (8*t^2*b + 2*flipCost P b h δ)

def totalCost (P : Profile p) (s K L b h δ t : ℝ) :=
  frameCost P b h δ t + ((2*t+t^2)*b + modelCost P s K L h)

theorem frame_bound (ht : Table P d e) (hs : RowError P d t) (hp : 0 < t)
    {x y : Spectrum p} {Y : ℝ}
    (hy : es y ≤ b*Y) (hxy : es (x-y) ≤ t^2*(b*Y))
    (ha : es (y-flip y) ≤ flipCost P b h δ * Y) :
    frameLoss P x ≤ frameCost P b h δ t * (p.n*Y) := by
  have hx : es x ≤ (1+2*t+t^2)*b*Y := by linarith [(abs_le.mp (es_change hp hy hxy)).2]
  have hf : es (x-flip x) ≤ (8*t^2*b + 2*flipCost P b h δ)*Y := by
    linarith [flip_err x y]
  refine (frame ht hs hp x).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by unfold frameCost;ring)

theorem frame_convert (P : Profile p) (x : Spectrum p) :
    frameLoss P x = |whiteAdj P x ⬝ᵥ whiteAdj P x - p.n*es x| := by
  unfold frameLoss es energy
  rw [Finset.sum_comm]

theorem scaled_diff (I : Input p) (P : Profile p) (y : Coordinate p → ℝ) (a : ℝ) :
    (p.n:ℝ)^2 * |((matrix I P)ᵀ *ᵥ y) ⬝ᵥ ((matrix I P)ᵀ *ᵥ y) - a| =
    |whiteAdj P (back I P (ftRows P.roots y)) ⬝ᵥ whiteAdj P (back I P (ftRows P.roots y)) -
      p.n*(p.n*a)| := by
  rw [transpose_raw,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_sub,← mul_sub,abs_mul,abs_mul,Nat.abs_cast,sq,mul_assoc]

theorem general_residual {N : ℕ} {u : Accuracy}
    (ht : Table P d e) (hs : RowError P d t) (hp : 0 < t)
    (r : Check P I.T s U) (hr : Embedded P I.T d h)
    (c : Scalars P s γ K L) (hc : Compare P s K L h g b δ)
    (hb : totalCost P s K L b h δ t ≤ (N:ℝ)^2*u.d) :
    Residual u I P (matrix I P) N := by
  intro z
  let x := back I P (ftRows P.roots z)
  let y := back I P (ftRows (idealRoots p d) z)
  let Y := p.n * (z ⬝ᵥ z)
  let V := quad (BoxGaussian.shape I.T (pre P) (variance P.gadgetStd)) z
  have hy : es y ≤ b*Y := (back_bound c r hc.full _).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hxy : es (x-y) ≤ t^2*(b*Y) := by
    unfold x y
    rw [← back_sub]
    refine (back_bound c r hc.full _).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (rows_error hs z) hc.bp
  have ha : es (y-flip y) ≤ flipCost P b h δ * Y :=
    (paired ht.size r hr c hc (exact_flip ht.size z)).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hf := frame_bound ht hs hp hy hxy ha
  rw [frame_convert] at hf
  have hv : |es y - p.n*V| ≤ modelCost P s K L h * Y :=
    ideal_back ht.size c r hr hc.sp hc.hp z
  have hm : |es x - p.n*V| ≤ ((2*t+t^2)*b + modelCost P s K L h)*Y := by
    refine (abs_sub_le _ _ _).trans ((add_le_add (es_change hp hy hxy) hv).trans ?_)
    exact le_of_eq (by ring)
  have hn : 0 < (p.n:ℝ) := by rw [ht.size]; positivity
  apply (mul_le_mul_iff_right₀ (pow_pos hn 2)).mp
  rw [scaled_diff]
  change |whiteAdj P x ⬝ᵥ whiteAdj P x - p.n*(p.n*V)| ≤ _
  refine (abs_sub_le _ _ _).trans ((add_le_add hf ?_).trans
    (show _ + p.n*(((2*t+t^2)*b + modelCost P s K L h)*Y) ≤ _ from ?_))
  · rw [← mul_sub,abs_mul,Nat.abs_cast]
    exact mul_le_mul_of_nonneg_left hm hn.le
  · have hi := mul_le_mul_of_nonneg_right hb
      (mul_nonneg (sq_nonneg (p.n:ℝ)) (dot_nonneg z))
    unfold totalCost at hi
    unfold Y
    linarith

structure Calibration (P : Profile p) (s U : ℝ) (u : Accuracy) (N : ℕ) : Prop where
  data : ∃ (d : ℕ) (e t γ K L R H M h g b δ : ℝ),
    Room P (s+h+1) u N ∧ Table P d e ∧ p.n*e^2 ≤ t^2 ∧ 0 < t ∧ t ≤ 1/1000 ∧
    Scalars P s γ K L ∧ Caps P s K R H M ∧
    1.01*(t^2*U^2)+p.tau*(p.mBar*(101*(whiteLoss P)^2)) ≤ h^2 ∧
    Compare P s K L h g b δ ∧
    totalCost P s K L b h δ t ≤ (N:ℝ)^2*u.d ∧
    1001*((p.mB*p.n:ℕ):ℝ)*(5*LDL.ulp (bits P))^2 +
      1.001*(1.004*p.mB*M^2) ≤ 2*u.c^2

theorem general_conditions {u : Accuracy} {N : ℕ} (p₀ : Calibration P s U u N)
    (r : Check P I.T s U) (hg : P.grid = 48) (hc : P.seedCut = radius) :
    (∃ z, Room P z u N ∧ Op I.T z) ∧ Domain I P ∧
    ErrorBound u I P (perUnit (matrix I P)) ∧ Residual u I P (matrix I P) N := by
  obtain ⟨d,e,t,γ,K,L,R,H,M,h,g,b,δ,room,ht,hs,hp,hu,c,v,he,cmp,hb,hm⟩ := p₀.data
  have hr := embed_error r ht hs he
  have ho := general_op ht.size r hr cmp.sp cmp.hp
  exact ⟨⟨_,room,ho⟩,op_domain I P ho room,
    joint ht hs hp hu hg hc (general_cap c r v) hm,
    general_residual ht (row_uniform ht hs) hp r hr c cmp hb⟩

end
end AdvancedEncryption.ExpLUT.Practical.Source
