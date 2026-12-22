import PE.ExpLUT.Practical.FastTransform.Bridge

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

structure Cert (d : ℕ) (I : Input p) (s : ℝ) : Prop where
  spectrum : ∀ j, LDL.SpectralBound (slots d I.T j) s

def Near (d : ℕ) (I : Input p) (h : ℝ) := ∀ j x,
  energy (resp (p := p) (slots d I.T j) x - resp (p := p) (exactBlock I.T d j) x) ≤ h^2 * energy x

variable {T : Trap p}
theorem linear_response (ht : Plan p d e) (hs : RowError (pf P d) d t)
    (r : Check P T s U) (hr : Embedded P T d h) (sp : 0 < s) (hp : 0 < h)
    (j : Fin p.n) (x : CV p.mBar) :
    energy (resp (p := p) (rawBlock T (pf P d) j) x - exactResponse T d x j) ≤
      t^2*((s+h)^2*energy x) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (acted_energy ht.size r hr sp hp x) (sq_nonneg _))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  let y := fun i => F p d j i - idealRoots p d j i
  have hy : energy y ≤ t^2 := hs j
  simp only [Pi.sub_apply,resp,rawBlock,exactResponse,exactBlock,ft,distribute,
    ← Finset.sum_sub_distrib,← sub_mul,← map_sub]
  have he := sum_norm_sq (fun i => conj (y i)) (acted T x k)
  rw [en_conj] at he
  exact he.trans (mul_le_mul_of_nonneg_right hy (en_pos _))

theorem slot_round (P : Profile p) (a₀ : Plan p d e) (j : Fin p.n) (T : Trap p) (x : CV p.mBar) :
    energy (resp (p := p) (slots d T j) x - resp (p := p) (rawBlock T (pf P d) j) x) ≤
      p.tau*(p.mBar*(forwardLoss d)^2)*energy x := by
  have ht (k a) : ‖(slots d T j k-rawBlock T (pf P d) j k) a‖ ≤ forwardLoss d := by
    exact embed_round a₀ (trapRow T a k) j
  have hr (k) : energy (slots d T j k-rawBlock T (pf P d) j k) ≤ p.mBar*(forwardLoss d)^2 := by
    refine (Finset.sum_le_sum (s := Finset.univ) fun a _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ht k a) 2).trans ?_
    simp
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (show (∑ k,energy (slots d T j k-rawBlock T (pf P d) j k)) ≤ p.tau*(p.mBar*(forwardLoss d)^2)
      from (Finset.sum_le_sum (fun k _ => hr k)).trans (by simp)) (en_pos _))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  simp only [Pi.sub_apply,resp,← Finset.sum_sub_distrib,← sub_mul,← map_sub]
  have hy := sum_norm_sq (fun i => conj ((slots d T j k-rawBlock T (pf P d) j k) i)) x
  rw [en_conj] at hy
  exact hy

theorem transfer {h' : ℝ} (ht : Plan p d e) (hs : RowError (pf P d) d t)
    (r : Check P I.T s U) (hr : Embedded P I.T d h) (sp : 0 < s) (hp : 0 < h)
    (hc : 1.001*(t^2*(s+h)^2)+1001*(p.tau*(p.mBar*(forwardLoss d)^2)) ≤ h'^2) :
    Near d I h' := by
  intro j x
  let v := resp (p := p) (slots d I.T j) x
  let q := resp (p := p) (rawBlock I.T (pf P d) j) x
  let y := exactResponse I.T d x j
  have h₁ : energy (q-y) ≤ t^2*((s+h)^2*energy x) := linear_response ht hs r hr sp hp j x
  have h₂ : energy (v-q) ≤ p.tau*(p.mBar*(forwardLoss d)^2)*energy x := slot_round P ht j I.T x
  have h₃ := en_split (q-y) (v-q) 0.001 (by norm_num)
  rw [show q-y+(v-q) = v-y by abel] at h₃
  norm_num at h₃
  change energy (v-y) ≤ _
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hc (en_pos x)]

theorem certify {h' s' : ℝ} (r : Check P I.T s U) (hr : Embedded P I.T d h)
    (sp : 0 < s) (hp : 0 < h) (hn : Near d I h') (hh : 0 < h') (hs : s+h+h' ≤ s') :
    Cert d I s' := by
  constructor
  intro j x
  have hy := exact_bound r hr sp hp j x
  have hz := hn j x
  have he := en_change (a := h'/(s+h)) (by positivity) hy
    (x := resp (p := p) (slots d I.T j) x)
    (by rw [show (h'/(s+h))^2*((s+h)^2*energy x)=h'^2*energy x by field_simp]; exact hz)
  change energy (resp (p := p) (slots d I.T j) x) ≤ s'^2*energy x
  apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hs 2) (en_pos x))
  have he' := (abs_le.mp he).2
  rw [show (2*(h'/(s+h))+(h'/(s+h))^2)*((s+h)^2*energy x) =
    (2*h'*(s+h)+h'^2)*energy x by field_simp] at he'
  linarith only [he',hy]

theorem setup (r : Cert d I s) (c : Scalars P s γ K L) (j : Fin p.n) :
    (∀ a, γ/2 ≤ (factorsQ d I P j).D a) ∧
    LDL.frobenius (LDL.gram 64 (factorsQ d I P j))
      (LDL.covariance (base P) (alpha P) (slots d I.T j)) ≤ K := by
  have z := LDL.trapdoor (bits P) c.coeff c.pos (r.spectrum j) c.gap c.precision
  have hr := And.intro z.1 (z.2.2.trans c.cost)
  rw [c.f] at hr
  exact hr

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
