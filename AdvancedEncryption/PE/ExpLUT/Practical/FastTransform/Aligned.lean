import PE.ExpLUT.Practical.FastTransform.Orientation

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {w W : Twiddle} {e : ℝ} {q c : ℂ}

def AlignedNet (d : ℕ) (w W : Twiddle) (c : ℂ) :=
  ∀ k < d, ∀ i < 2^k,
    ‖w k i-c*W k i‖ ≤ driftUnit ∧ |‖w k i‖^2-1| ≤ radial

theorem Aligned.net {z : ℂ} {r : RowData} (a : Aligned n r z c) (hn : n = 2^d) :
    AlignedNet d (tw n r) (tw n (fun i => z^i)) c := by
  intro k hk i hi
  have h₀ : i*(2*n/2^(k+1)) < n := by
    rw [pow_succ',Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
    have h₁ : 2^k ∣ n := by rw [hn];exact pow_dvd_pow 2 hk.le
    have h₂ := Nat.mul_div_cancel' h₁
    have h₃ : 0 < n/2^k := Nat.div_pos (by rw [hn];exact Nat.pow_le_pow_right (by decide) hk.le)
      (by positivity)
    exact (Nat.mul_lt_mul_of_pos_right hi h₃).trans_eq h₂
  exact ⟨a.angle _ h₀, a.radius _ h₀⟩

theorem AlignedNet.norm (h : AlignedNet (d+1) w W c) {i : ℕ} (hi : i < 2^d) :
    ‖w d i‖ ≤ 1.001 := by
  have hh := (abs_le.mp (h _ (Nat.lt_succ_self _) i hi).2).2
  unfold radial at hh
  nlinarith

theorem ls_phase (x : RowData) (hc : ‖c‖ = 1) : ls d (c • x) = ls d x := by
  simp [ls,hc]

def charge (d : ℕ) (a : ℝ) := (1.02*d+a)*driftUnit

theorem ls_aligned (h : AlignedNet d w W c) (hc : ‖c‖ = 1) (hs : ‖1-c‖ ≤ driftUnit)
    (hu : Accurate W 0 d q) (hq : ‖q‖ = 1) (hd : d ≤ 15) {b : ℂ} (hb : ‖b‖ = 1)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1)
    (x X : RowData) (hx : ∀ i < 2^d, ‖x i-b*X i‖ ≤ a*driftUnit*‖X i‖) :
    ls d (linear w d x - (c^d*b) • linear W d X) ≤ (charge d a)^2 * (2^d * ls d X) := by
  have he : 0 < driftUnit := by norm_num [driftUnit]
  induction d generalizing q x X with
  | zero =>
    simpa [ls,linear,path,charge,mul_pow] using pow_le_pow_left₀ (norm_nonneg _) (hx 0 (by decide)) 2
  | succ d ih =>
    have hn : AlignedNet d w W c := fun k hk => h k (by omega)
    have hg {i : ℕ} (hi : i < 2^d) := (h _ (Nat.lt_succ_self _) _ hi).1
    rw [Accurate] at hu
    let u := linear w d (ev x)
    let v := linear w d (od x)
    let U := (c^d*b) • linear W d (ev X)
    let V := (c^d*b) • linear W d (od X)
    let t : RowData := fun j => (v j - V j)*w d j
    let r : RowData := fun j => V j*(w d j-c*W d j)
    let l : RowData := fun j => U j*(1-c)
    have hz : ‖q^2‖ = 1 := by simp [norm_pow,hq]
    have h₁ : ls d (u-U) ≤ _ := ih hn hu.2.2 hz (by omega) (ev x) (ev X)
      (fun i hi => hx _ (by rw [pow_succ];omega))
    have h₂ : ls d (v-V) ≤ _ := ih hn hu.2.2 hz (by omega) (od x) (od X)
      (fun i hi => hx _ (by rw [pow_succ];omega))
    have hw : ls d t ≤ 1.001^2*ls d (v-V) := by
      apply ls_scaled
      intro i hi
      unfold t;rw [Pi.sub_apply,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (h.norm hi) (norm_nonneg _)
    have hr : ls d r ≤ driftUnit^2*ls d V := by
      apply ls_scaled
      intro i hi
      unfold r;rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (hg hi) (norm_nonneg _)
    have hl : ls d l ≤ driftUnit^2*ls d U := by
      apply ls_scaled
      intro i _
      unfold l;rw [norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right hs (norm_nonneg _)
    have hm : linear w (d+1) x - (c^(d+1)*b) • linear W (d+1) X =
        join d (u-U) t + join d l r := by
      funext j
      simp only [Pi.sub_apply,decompose,join,select,Pi.add_apply,Pi.smul_apply,
        smul_eq_mul,t,r,l,u,U,v,V,pow_succ c]
      split <;> ring
    have hpos : 0 < 1.001*charge d a := by unfold charge;positivity
    have hadd : 1.001*charge d a + driftUnit ≤ charge (d+1) a := by
      have hh : (d:ℝ) ≤ 14 := by exact_mod_cast (show d ≤ 14 by omega)
      unfold charge driftUnit;push_cast;linarith
    rw [hm,ls_split X]
    apply le_trans _ (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hadd 2)
      (mul_nonneg (by positivity) (add_nonneg (ls_zero _) (ls_zero _))))
    apply ls_plus hpos he
    · rw [ls_join,pow_succ (2:ℝ) d]
      linarith only [hw,h₁,h₂,ls_zero (d := d) (u-U)]
    · rw [ls_join,pow_succ (2:ℝ) d]
      have hunit : ‖c^d*b‖ = 1 := by simp [norm_pow,hc,hb]
      unfold V at hr
      unfold U at hl
      rw [ls_phase _ hunit,ls_exact hu.2.2 hz] at hr hl
      linarith only [hr,hl]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
