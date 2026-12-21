import PE.ExpLUT.Practical.Source.Size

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

/-! For each fixed direction x, invert the exact Fourier response. This
avoids a Frobenius bound across all trapdoor rows in the final estimate. -/

variable {T : Trap p}

def acted (T : Trap p) (x : CV p.mBar) (k : Fin p.tau) (i : Fin p.n) :=
  ∑ a, (trapRow T a k i : ℂ) * x a

def exactResponse (T : Trap p) (d : ℕ) (x : CV p.mBar) (j : Fin p.n) :=
  resp (p := p) (exactBlock T d j) x

def rawBlock (T : Trap p) (P : Profile p) (j : Fin p.n) : Coefs p :=
  fun k a => ft (p := p) P.roots (trapRow T a k) j

theorem distribute (T : Trap p) (x : CV p.mBar) (k : Fin p.tau)
    (v : CV p.n) :
    (∑ a, conj (∑ i, v i * (trapRow T a k i:ℂ)) * x a) =
    ∑ i, conj (v i) * acted T x k i := by
  simp only [map_sum,map_mul,Complex.conj_ofReal,Finset.sum_mul,acted,Finset.mul_sum,mul_assoc]
  exact Finset.sum_comm

theorem invert_response (hn : p.n = 2*2^d) (x : CV p.mBar) (k : Fin p.tau) (i : Fin p.n) :
    adj (p := p) (idealRoots p d) (fun j => conj (exactResponse T d x j k)) i =
    (p.n:ℂ)*conj (acted T x k i) := by
  simp only [adj,exactResponse,resp,exactBlock,ft,distribute]
  simp only [map_sum,map_mul,
    starRingEnd_self_apply,Finset.mul_sum,← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul,orthogonal hn,ite_mul,zero_mul,Finset.sum_ite_eq,
    Finset.mem_univ,ite_true]

theorem acted_energy (hn : p.n = 2*2^d) (r : Check P T s U) (hr : Embedded P T d h)
    (hs : 0 < s) (hp : 0 < h) (x : CV p.mBar) :
    (∑ k, energy (acted T x k)) ≤ (s+h)^2 * energy x := by
  have hn' : 0 < (p.n:ℝ) := by rw [hn]; positivity
  have he (k : Fin p.tau) : (p.n:ℝ)*energy (acted T x k) =
      ∑ j, ‖exactResponse T d x j k‖^2 := by
    have hl := adj_exact hn (fun j => conj (exactResponse T d x j k))
    rw [en_conj] at hl
    simp only [energy,invert_response hn,norm_mul,Complex.norm_natCast,Complex.norm_conj,
      mul_pow,← Finset.mul_sum] at hl
    apply (mul_right_inj' hn'.ne').mp
    rw [← mul_assoc,← sq]
    exact hl
  apply (mul_le_mul_iff_right₀ hn').mp
  rw [Finset.mul_sum]
  simp_rw [he]
  rw [Finset.sum_comm]
  refine (Finset.sum_le_sum (s := Finset.univ) fun j _ => exact_bound r hr hs hp j x).trans ?_
  simp

theorem directional (ht : Table P d e) (hs : RowError P d t)
    (r : Check P T s U) (hr : Embedded P T d h) (sp : 0 < s) (hp : 0 < h)
    (j : Fin p.n) (x : CV p.mBar) :
    energy (resp (p := p) (rawBlock T P j) x - exactResponse T d x j) ≤
      t^2*((s+h)^2*energy x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (acted_energy ht.size r hr sp hp x) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let y := fun i => P.roots j i - idealRoots p d j i
  have hy : energy y ≤ t^2 := hs j
  simp only [Pi.sub_apply,resp,rawBlock,exactResponse,exactBlock,ft,distribute,
    ← Finset.sum_sub_distrib,← sub_mul,← map_sub]
  have he := sum_norm_sq (fun i => conj (y i)) (acted T x k)
  rw [en_conj] at he
  exact he.trans (mul_le_mul_of_nonneg_right hy (en_pos _))

theorem rounding_stage (P : Profile p) (j : Fin p.n) (T : Trap p) (x : CV p.mBar) :
    energy (resp (p := p) (viewed P T j) x - resp (p := p) (rawBlock T P j) x) ≤
      p.tau*(p.mBar*(whiteLoss P)^2)*energy x := by
  have ht (k a) : ‖(viewed P T j k-rawBlock T P j k) a‖ ≤ whiteLoss P := by
    simp only [Pi.sub_apply,viewed,rawBlock,embed,ft,← Finset.sum_sub_distrib]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => round_err _ _).trans ?_)
    simp [whiteLoss]
  have hr (k) : energy (viewed P T j k-rawBlock T P j k) ≤ p.mBar*(whiteLoss P)^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ht k a) 2).trans ?_
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (∑ k,energy (viewed P T j k-rawBlock T P j k)) ≤ p.tau*(p.mBar*(whiteLoss P)^2)
      from (Finset.sum_le_sum (fun k _ => hr k)).trans (by simp)) (en_pos _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.sub_apply,resp,← Finset.sum_sub_distrib,← sub_mul,← map_sub]
  have hy := sum_norm_sq (fun i => conj ((viewed P T j k-rawBlock T P j k) i)) x
  rw [en_conj] at hy
  exact hy

theorem improve {h' : ℝ} (ht : Table P d e) (hs : RowError P d t)
    (r : Check P T s U) (hr : Embedded P T d h) (sp : 0 < s) (hp : 0 < h)
    (hc : 1.001*(t^2*(s+h)^2)+1001*(p.tau*(p.mBar*(whiteLoss P)^2)) ≤ h'^2) :
    Embedded P T d h' := by
  intro j x
  let v := resp (p := p) (viewed P T j) x
  let q := resp (p := p) (rawBlock T P j) x
  let y := exactResponse T d x j
  have h₁ : energy (q-y) ≤ t^2*((s+h)^2*energy x) := directional ht hs r hr sp hp j x
  have h₂ : energy (v-q) ≤ p.tau*(p.mBar*(whiteLoss P)^2)*energy x := rounding_stage P j T x
  have h₃ := en_split (q-y) (v-q) 0.001 (by norm_num)
  rw [show q-y+(v-q) = v-y by abel] at h₃
  norm_num at h₃
  change energy (v-y) ≤ _
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hc (en_pos x)]

end
end AdvancedEncryption.ExpLUT.Practical.Source
