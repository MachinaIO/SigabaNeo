import PE.ExpLUT.Practical.Strict.Apply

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

theorem Mix.real (ht : Table P d e) (hs : Mix P d t) (hp : 0 < t)
    (w : CV p.n) :
    |(∑ i, (adj (p := p) P.roots w i).re^2) - p.n*energy w| ≤
    (2*t+3*t^2)*(p.n*energy w) + p.n*energy (w-reflect (p := p) w) := by
  let x := adj (p := p) P.roots w
  let y := adj (p := p) (idealRoots p d) w
  have h : energy (x-y) ≤ t^2*(p.n*energy w) := hs.adj_bound ht.size w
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

theorem Mix.frame (ht : Table P d e) (hs : Mix P d t) (hp : 0 < t) (w : Spectrum p) :
    frameLoss P w ≤ (2*t+3*t^2)*(p.n*es w)+p.n*es (w-flip w) := by
  unfold frameLoss
  rw [dotProduct,← Equiv.sum_comp (Source.perm p),Fintype.sum_prod_type,Finset.sum_comm
    (f := fun j a => ‖w a j‖^2)]
  simp only [adj_entry,← sq]
  change |(∑ a, ∑ i, (adj (p := p) P.roots (w a) i).re^2) - p.n*es w| ≤ _
  unfold es
  rw [Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => hs.real ht hp (w a))

theorem Mix.frame_bound (ht : Table P d e) (hs : Mix P d t) (hp : 0 < t)
    {x y : Spectrum p} {Y : ℝ}
    (hy : es y ≤ b*Y) (hxy : es (x-y) ≤ t^2*(b*Y))
    (ha : es (y-flip y) ≤ flipCost P b h δ * Y) :
    frameLoss P x ≤ frameCost P b h δ t * (p.n*Y) := by
  have hx : es x ≤ (1+2*t+t^2)*b*Y := by linarith [(abs_le.mp (es_change hp hy hxy)).2]
  have hf : es (x-flip x) ≤ (8*t^2*b + 2*flipCost P b h δ)*Y := by
    linarith [flip_err x y]
  refine (hs.frame ht hp x).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (by positivity))
    (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _))).trans ?_
  exact le_of_eq (by unfold frameCost;ring)

theorem Mix.residual {N : ℕ} {u : Accuracy}
    (ht : Table P d e) (hs : Mix P d t) (hp : 0 < t)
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
    exact mul_le_mul_of_nonneg_left (hs.rows ht.size z) hc.bp
  have ha : es (y-flip y) ≤ flipCost P b h δ * Y :=
    (paired ht.size r hr c hc (exact_flip ht.size z)).trans (le_of_eq (by rw [exact_rows ht.size]))
  have hf := hs.frame_bound ht hp hy hxy ha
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

def accuracy : Accuracy :=
  ⟨(123/10^7),(205/10^12),by norm_num,by norm_num,by norm_num,by norm_num⟩

theorem estimates (I : Input p) (P : Profile p) (hf : bits P = 64) (hs : p.sigma = calendar.sigma)
    (hr : P.roundingStd = trapdoorStdDev) (hg : P.gadgetStd = (4096+1:ℚ)*trapdoorStdDev)
    (hn : p.n = 32768) (hm : p.mBar = 265) (hk : p.tau = 30)
    (ht : Table P 14 (16/10^14))
    (hmean : Mix P 14 (129/10^14))
    (r : Admitted P I.T 21000) (hsu : Surrogate P) :
    Sharp I P accuracy 78050000 := by
  have a := calendar_numbers P hf hs hr hg hn hm hk ht
  have rc := a.check I.T r
  obtain ⟨bb,_,x,l⟩ := calendar_raw P hf hs hr hg
  have c := (calendar_core P hf hs hr hg hn hm hk).1
  have h₀ := embed_error (t := (29/10^12)) (h := (34/10^7)) rc ht (by norm_num [hn])
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have h₁ := Mix.improve (h' := (272/10^10)) hmean rc h₀ (by norm_num) (by norm_num)
    (by norm_num [hk,hm,whiteLoss,hf,LDL.ulp,hn])
  have room : Room P (21000+(272/10^10)+1) accuracy 78050000 := by
    constructor <;> norm_num [variance,hs,hg,calendar,trapdoorStdDev,accuracy]
  have op := general_op ht.size rc h₁ (by norm_num) (by norm_num)
  have cmp : Compare P 21000 1240 (1/10^10) (272/10^10) 6100000000000000 161300000000000000 (134/10^12) := by
    constructor <;> norm_num [bb,l,pre,localCost,variance,hs,hr,calendar,trapdoorStdDev]
  refine ⟨⟨_,room,op⟩,op_domain I P op room,
    (calendar_power I P hf hs hr hg hn hm hk ht r hsu).2.2.1,?_⟩
  refine Mix.residual ht hmean (by norm_num) rc h₁ c cmp ?_
  norm_num [totalCost,frameCost,flipCost,modelCost,localCost,hm,x,variance,hg,
      trapdoorStdDev,accuracy]

end
end AdvancedEncryption.ExpLUT.Practical.Source.Strict
