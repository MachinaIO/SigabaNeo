import PE.ExpLUT.Practical.Source.RMS
import PE.ExpLUT.Practical.Source.Triangular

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

variable {P : Profile p} {d : ℕ} {e t : ℝ}

def freq (d j : ℕ) := exactRoot d * (exactRoot d ^ 2)^j

theorem ordinal (hn : p.n = 2*2^d) (j i : Fin p.n) :
    idealRoots p d j i = freq d j.val ^ i.val := by
  rw [factor_root hn, freq,mul_pow,pow_right_comm _ j.val]

theorem freq_antiperiod (hn : p.n = 2*2^d) (j : ℕ) :
    freq d j ^ p.n = -1 := by
  rw [freq,mul_pow,pow_right_comm _ j,(primitive_sq hn).pow_eq_one,one_pow,mul_one,
    root_exp,← Complex.exp_nat_mul,← mul_assoc,← Complex.ofReal_natCast,← Complex.ofReal_mul,
    show (p.n:ℝ)*angle d = Real.pi by rw [angle,hn,inv_pow]; push_cast; field_simp]
  simp

theorem reverse_root (hn : p.n = 2*2^d) (j i : Fin p.n) :
    idealRoots p d j.rev i = conj (idealRoots p d j i) := by
  have h : freq d j.rev.val * freq d j.val = 1 := by
    rw [freq,freq,mul_mul_mul_comm, ← sq,← pow_add, ← pow_succ',
      show j.rev.val+j.val+1 = p.n by rw [Fin.val_rev]; omega]
    exact (primitive_sq hn).pow_eq_one
  have hx := unimodular (freq d j.val) (by simp [freq,norm_pow,unit_root])
  have hnz : freq d j.val ≠ 0 := by intro e; simp [e] at hx
  rw [ordinal hn, ordinal hn,mul_right_cancel₀ hnz (h.trans hx.symm),map_pow]

def adj (R : Fin p.n → Fin p.n → ℂ) (w : CV p.n) (k : Fin p.n) :=
  ∑ j, conj (R j k) * w j

theorem row_ortho (hn : p.n = 2*2^d) (i k : Fin p.n) :
    ∑ j, idealRoots p d i j * conj (idealRoots p d k j) = if i=k then (p.n:ℂ) else 0 := by
  let F : CM p.n := Matrix.of (idealRoots p d)
  have hp : (p.n:ℂ) ≠ 0 := by rw [hn]; norm_cast; positivity
  have hf : (p.n:ℂ)⁻¹ • Fᴴ * F = 1 := by
    rw [smul_mul_assoc]
    apply Matrix.ext; intro a b
    change (p.n:ℂ)⁻¹ * ((Fᴴ * F) a b) = _
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, F, Matrix.of_apply,
      ← starRingEnd_apply, orthogonal hn, Matrix.one_apply]
    split <;> simp [hp]
  have hg := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp hf
  rw [mul_smul_comm] at hg
  have he := congrArg (fun M : CM p.n => M i k) hg
  simp only [F, Matrix.one_apply] at he
  apply (mul_right_inj' (inv_ne_zero hp)).mp
  refine he.trans ?_
  split <;> simp [hp]

theorem adj_exact (hn : p.n = 2*2^d) (w : CV p.n) :
    energy (adj (p := p) (idealRoots p d) w) = p.n * energy w := by
  let R := idealRoots p d
  have h (j) : ‖adj (p := p) R w j‖^2 = (∑ i, ∑ k,
      R i j * conj (R k j) * (conj (w i) * w k)).re := by
    rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _),← Complex.mul_conj,
      mul_comm]
    congr 1
    simp only [adj,map_sum,Finset.sum_mul, Finset.mul_sum,map_mul,starRingEnd_self_apply]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  change (∑ j, ‖adj (p := p) R w j‖^2) = _
  simp_rw [h]
  rw [← Complex.re_sum, Finset.sum_comm]
  have hx (i : Fin p.n) : (∑ j, ∑ k,
      R i j * conj (R k j) * (conj (w i) * w k)) = p.n * (w i * conj (w i)) := by
    rw [Finset.sum_comm]
    simp only [← Finset.sum_mul, R, row_ortho hn, ite_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ,ite_true,mul_comm (conj (w i))]
  simp_rw [hx]
  simp only [energy,Complex.mul_conj,Complex.normSq_eq_norm_sq,Complex.re_sum,Complex.mul_re,Finset.mul_sum,Complex.ofReal_re,Complex.ofReal_im,Complex.natCast_re,Complex.natCast_im,zero_mul,sub_zero]

def reflect (w : CV p.n) (i : Fin p.n) := conj (w i.rev)

theorem adj_reflect (hn : p.n = 2*2^d) (w : CV p.n) (i : Fin p.n) :
    adj (p := p) (idealRoots p d) (w-reflect (p := p) w) i =
    adj (p := p) (idealRoots p d) w i - conj (adj (p := p) (idealRoots p d) w i) := by
  simp only [adj,Pi.sub_apply,mul_sub,Finset.sum_sub_distrib, reflect,map_sum,map_mul,
    starRingEnd_self_apply]
  congr 1
  rw [← Equiv.sum_comp Fin.revPerm]
  simp [reverse_root hn]

theorem adj_defect (hs : RowError P d t) (w : CV p.n) :
    energy (adj (p := p) P.roots w - adj (p := p) (idealRoots p d) w) ≤ t^2*(p.n*energy w) := by
  let D (i j) := P.roots j i - idealRoots p d j i
  have h (i : Fin p.n) :
      ‖adj (p := p) P.roots w i - adj (p := p) (idealRoots p d) w i‖^2 ≤
      energy (D i)*energy w := by
    unfold adj
    rw [← Finset.sum_sub_distrib]
    simp_rw [← sub_mul, ← map_sub]
    have hl := sum_norm_sq (fun j => conj (D i j)) w
    rw [en_conj] at hl
    exact hl
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => h i).trans ?_
  rw [← Finset.sum_mul,mul_left_comm (t^2),← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (en_pos _)
  unfold energy
  rw [Finset.sum_comm]
  exact (Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j).trans (by simp)

theorem real_adj (ht : Table P d e) (hs : RowError P d t) (hp : 0 < t)
    (w : CV p.n) :
    |(∑ i, (adj (p := p) P.roots w i).re^2) - p.n*energy w| ≤
    (2*t+3*t^2)*(p.n*energy w) + p.n*energy (w-reflect (p := p) w) := by
  let x := adj (p := p) P.roots w
  let y := adj (p := p) (idealRoots p d) w
  have h : energy (x-y) ≤ t^2*(p.n*energy w) := adj_defect hs w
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

end
end AdvancedEncryption.ExpLUT.Practical.Source
