import PE.ExpLUT.Practical.FastTransform.MSE
import PE.ExpLUT.Practical.FastTransform.Frame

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
theorem real_adjQR (ht : Table P d e) (hs : Spectral (P.roots - idealRoots p d) t) (hr : Radial P.roots)
    (w : CV p.n) :
    |(∑ i, (adj (p := p) P.roots w i).re^2) - p.n*energy w| ≤
    (radialError+1001*t^2)*(p.n*energy w) + 0.25025*(p.n*energy (w-reflect (p := p) w)) := by
  let x := adj (p := p) P.roots w
  let y := adj (p := p) (idealRoots p d) w
  have h : energy (x-y) ≤ t^2*(p.n*energy w) := adj_defectQ hs w
  have hx := hr.dual (by rw [ht.size];positivity) w
  change |energy x-p.n*energy w| ≤ _ at hx
  have ha (i : Fin p.n) :
      ‖x i‖^2 - (x i).re^2 ≤ 1001*‖(x-y) i‖^2 + 0.25025*
      ‖adj (p := p) (idealRoots p d) (w-reflect (p := p) w) i‖^2 := by
    rw [adj_reflect ht.size]
    change _ ≤ 1001*‖x i-y i‖^2 + 0.25025*‖y i - conj (y i)‖^2
    simp only [Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
      Complex.conj_re,Complex.conj_im]
    linarith only [sq_nonneg (1000*(x i).im-1001*(y i).im),sq_nonneg ((x i).re-(y i).re)]
  have hb := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum] at hb
  change energy x - (∑ i, (x i).re^2) ≤ 1001*energy (x-y) + 0.25025*energy _ at hb
  rw [adj_exact ht.size] at hb
  have he : (∑ i, (x i).re^2) ≤ energy x := Finset.sum_le_sum fun i _ => by
    rw [Complex.sq_norm,Complex.normSq_apply]; nlinarith [sq_nonneg (x i).im]
  change |(∑ i, (x i).re^2)-_| ≤ _
  rw [abs_le] at hx ⊢
  constructor <;> linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) p.n) (en_pos (w-reflect (p := p) w)),
    mul_nonneg (sq_nonneg t) (mul_nonneg (Nat.cast_nonneg (α := ℝ) p.n) (en_pos w))]

theorem frameQR (ht : Table P d e) (hs : Spectral (P.roots - idealRoots p d) t) (hr : Radial P.roots) (w : Spectrum p) :
    frameLoss P w ≤ (radialError+1001*t^2)*(p.n*es w)+0.25025*(p.n*es (w-Source.flip w)) := by
  unfold frameLoss
  rw [dotProduct,← Equiv.sum_comp (perm p),Fintype.sum_prod_type,Finset.sum_comm
    (f := fun j a => ‖w a j‖^2)]
  simp only [adj_entry,← sq]
  change |(∑ a, ∑ i, (adj (p := p) P.roots (w a) i).re^2) - p.n*es w| ≤ _
  unfold es
  rw [Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => real_adjQR ht hs hr (w a))

def radialCost (P : Profile p) (b h δ t : ℝ) :=
  (radialError+1001*t^2)*((1+2*t+t^2)*b) +
  0.25025*(4004*t^2*b+1.001*flipCost P b h δ)

theorem sharp_flip (x y : Spectrum p) :
    es (x-Source.flip x) ≤ 4004*es (x-y) + 1.001*es (y-Source.flip y) := by
  let a := x-y
  have he : x-Source.flip x = (y-Source.flip y) + (a-Source.flip a) := by
    unfold a;rw [flip_sub];abel
  have ht : es (x-Source.flip x) ≤ 1.001*es (y-Source.flip y) + 1001*es (a-Source.flip a) := by
    rw [he];unfold es
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Pi.add_apply]
    simpa only [show 1+(0.001:ℝ)=1.001 by norm_num,show 1+(0.001:ℝ)⁻¹=1001 by norm_num]
      using en_split ((y-Source.flip y) i) ((a-Source.flip a) i) 0.001 (by norm_num)
  have hh := es_sub a (Source.flip a)
  rw [es_flip] at hh
  change _ ≤ 4004*es a + _
  linarith

theorem frame_boundQR (hp : 0 < t) (ht : Table P d e) (hs : Spectral (P.roots - idealRoots p d) t) (hr : Radial P.roots)
    {x y : Spectrum p} {Y : ℝ}
    (hy : es y ≤ b*Y) (hxy : es (x-y) ≤ t^2*(b*Y))
    (ha : es (y-Source.flip y) ≤ flipCost P b h δ * Y) :
    frameLoss P x ≤ radialCost P b h δ t * (p.n*Y) := by
  have hx : es x ≤ (1+2*t+t^2)*b*Y := by linarith [(abs_le.mp (es_change hp hy hxy)).2]
  have hf : es (x-Source.flip x) ≤ (4004*t^2*b + 1.001*flipCost P b h δ)*Y := by
    linarith [sharp_flip x y]
  refine (frameQR ht hs hr x).trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg _)) (by unfold radialError;positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hf (Nat.cast_nonneg _)) (by norm_num : (0:ℝ) ≤ 0.25025))).trans ?_
  exact le_of_eq (by unfold radialCost;ring)


end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
