import PE.ExpLUT.Practical.FastTransform.Mask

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
variable {T : Trap p}

theorem shifted (hn : p.n = 2*2^d) (j : Fin p.n) (z : ℂ) (hz : z^p.n = 1) :
    ∃ l : Fin p.n, ∀ i : Fin p.n, wave z i * idealRoots p d j i = idealRoots p d l i := by
  let _ : NeZero p.n := ⟨by rw [hn];positivity⟩
  have hk : (z * (exactRoot d ^ 2)^j.val)^p.n = 1 := by
    rw [mul_pow,hz,one_mul,pow_right_comm,(primitive_sq hn).pow_eq_one,one_pow]
  obtain ⟨l,hl,he⟩ := (primitive_sq hn).eq_pow_of_pow_eq_one hk
  refine ⟨⟨l,hl⟩,fun i => ?_⟩
  simp only [ordinal hn,freq,wave,he,mul_pow]
  ring

def probe (T : Trap p) (d : ℕ) (j : Fin p.n) (x : CV p.mBar) (y : CV p.tau) :
    RowData →ₗ[ℂ] ℂ where
  toFun f := ∑ k, (∑ i : Fin p.n, (f i * idealRoots p d j i) * conj (acted T x k i)) * y k
  map_add' f g := by simp only [Pi.add_apply,add_mul,Finset.sum_add_distrib]
  map_smul' z f := by
    simp only [Pi.smul_apply,smul_eq_mul,RingHom.id_apply,mul_assoc,← Finset.mul_sum]

theorem probe_eq {y : CV p.tau} {x : CV p.mBar} {j : Fin p.n} {f : RowData} {V : CV p.n}
    (h : ∀ i : Fin p.n, f i * idealRoots p d j i = V i) :
    probe T d j x y f = ∑ k, conj (∑ i, conj (V i)*acted T x k i)*y k := by
  simp only [probe,LinearMap.coe_mk,AddHom.coe_mk,h,map_sum,map_mul,starRingEnd_self_apply]

theorem gain_response (hn : p.n = 2*2^d)
    (r : Check P T s U) (hr : Embedded P T d h) (sp : 0 < s) (hp : 0 < h)
    (j : Fin p.n) (x : CV p.mBar) {f : RowData} (hg : Gain p.n f t)
    (hf : ∀ i : Fin p.n, F p d j i - idealRoots p d j i = f i * idealRoots p d j i) :
    energy (resp (p := p) (rawBlock T (pf P d) j) x - exactResponse T d x j) ≤
      t^2*((s+h)^2*energy x) := by
  let y := resp (p := p) (rawBlock T (pf P d) j) x - exactResponse T d x j
  let B := (s+h)^2*energy x
  have hb : 0 ≤ B := mul_nonneg (sq_nonneg _) (en_pos _)
  have hw (z : ℂ) (hz : z^p.n=1) : ‖probe T d j x y (wave z)‖ ≤ Real.sqrt (B*energy y) := by
    obtain ⟨l,hl⟩ := shifted hn j z hz
    rw [probe_eq hl]
    have h₁ : energy (exactResponse T d x l) ≤ B := exact_bound r hr sp hp l x
    have h₂ := sum_norm_sq (fun k => conj (exactResponse T d x l k)) y
    rw [en_conj] at h₂
    refine Real.le_sqrt_of_sq_le ?_
    apply le_trans _ (mul_le_mul_of_nonneg_right h₁ (en_pos _))
    simpa only [exactResponse,resp,exactBlock,ft,distribute] using h₂
  have hh : probe T d j x y f = (energy y:ℂ) := by
    rw [probe_eq (V := fun i => F p d j i - idealRoots p d j i) (fun i => (hf i).symm)]
    have he (k) : (∑ i, conj (F p d j i - idealRoots p d j i)*acted T x k i) = y k := by
      simp only [y,Pi.sub_apply,resp,rawBlock,exactResponse,exactBlock,ft,distribute,pf,
        map_sub,sub_mul,Finset.sum_sub_distrib]
    simp only [he,energy,Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,← Complex.mul_conj]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hs := pow_le_pow_left₀ (norm_nonneg _) (hg _ _ (by positivity) hw) 2
  rw [hh,Complex.norm_real,Real.norm_eq_abs,sq_abs,mul_pow,
    Real.sq_sqrt (mul_nonneg hb (en_pos _))] at hs
  change energy y ≤ t^2*B
  by_cases hy : 0 < energy y
  · exact (mul_le_mul_iff_left₀ hy).mp (by linarith only [hs])
  · exact (le_of_not_gt hy).trans (mul_nonneg (sq_nonneg _) hb)

theorem transfer_gain {h' : ℝ} (ht : Plan p d e) (hs : ∀ j, ∃ f, Gain p.n f t ∧ ∀ i : Fin p.n,
      F p d j i - idealRoots p d j i = f i * idealRoots p d j i)
    (r : Check P I.T s U) (hr : Embedded P I.T d h) (sp : 0 < s) (hp : 0 < h)
    (hc : 1.001*(t^2*(s+h)^2)+1001*(p.tau*(p.mBar*(forwardLoss d)^2)) ≤ h'^2) :
    Near d I h' := by
  intro j x
  obtain ⟨f,hf,ef⟩ := hs j
  let v := resp (p := p) (slots d I.T j) x
  let q := resp (p := p) (rawBlock I.T (pf P d) j) x
  let y := exactResponse I.T d x j
  have h₁ : energy (q-y) ≤ t^2*((s+h)^2*energy x) := gain_response ht.size r hr sp hp j x hf ef
  have h₂ : energy (v-q) ≤ p.tau*(p.mBar*(forwardLoss d)^2)*energy x := slot_round P ht j I.T x
  have h₃ := en_split (q-y) (v-q) 0.001 (by norm_num)
  rw [show q-y+(v-q) = v-y by abel] at h₃
  norm_num at h₃
  change energy (v-y) ≤ _
  linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_right hc (en_pos x)]


end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
