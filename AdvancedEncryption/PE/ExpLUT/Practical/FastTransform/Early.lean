import PE.ExpLUT.Practical.FastTransform.RMS

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {w : Twiddle} {q : ℂ} {e : ℝ}

def Fixed64 (x : ℝ) := ∃ z : ℤ, x = decode 64 z
def Grid64 (v : ℂ) := Fixed64 v.re ∧ Fixed64 v.im

theorem fixedQ (x : ℝ) : Fixed64 (quantize 64 x) := ⟨_,rfl⟩

theorem Fixed64.sub {x y : ℝ} (hx : Fixed64 x) (hy : Fixed64 y) : Fixed64 (x-y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a-b,by simp [decode,sub_div]⟩

theorem Fixed64.add {x y : ℝ} (hx : Fixed64 x) (hy : Fixed64 y) : Fixed64 (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by simp [decode,add_div]⟩

theorem Fixed64.id {x : ℝ} (hx : Fixed64 x) : quantize 64 x = x := by
  obtain ⟨a,rfl⟩ := hx
  have he : decode 64 a * 2^64 = (a:ℝ) := by unfold decode;field_simp
  unfold quantize
  rw [he,FixedPoint.trunc]
  split
  · rw [Int.floor_intCast]
  · rw [← Int.cast_neg,Int.floor_intCast,neg_neg]

theorem grid_product (x y : ℂ) : Grid64 (LDL.times 64 x y) :=
  ⟨(fixedQ _).sub (fixedQ _),(fixedQ _).add (fixedQ _)⟩

theorem grid_times {x : ℂ} (hx : Grid64 x) {z : ℂ} (hz : z = 1 ∨ z = Complex.I) :
    LDL.times 64 x z = x*z := by
  rcases hz with rfl|rfl <;> apply Complex.ext <;>
    simp [LDL.times,qzero,hx.1.id,hx.2.id]

theorem grid_radix (w : Twiddle) (d : ℕ) (x : RowData) (hx : ∀ i, Grid64 (x i)) (j : ℕ) :
    Grid64 (radix w d x j) := by
  induction d generalizing x j with
  | zero => exact hx 0
  | succ d ih =>
    have hu := ih (fun i => x (2*i)) (fun i => hx _) (j%2^d)
    let v := radix w d (fun i => x (2*i+1)) (j%2^d)
    have hv := grid_product v (w d (j%2^d))
    rw [radix];unfold select;split
    · exact ⟨hu.1.add hv.1,hu.2.add hv.2⟩
    · exact ⟨hu.1.sub hv.1,hu.2.sub hv.2⟩

def Early (w : Twiddle) := ∀ k < 2, ∀ i < 2^k, w k i = 1 ∨ w k i = Complex.I

theorem early_calendar (hn : p.n = 32768) : Early (tw p.n (roots p.n 14)) := by
  intro k hk i hi
  rw [hn]
  interval_cases k
  · have : i = 0 := by norm_num at hi;omega
    subst i
    norm_num [tw,roots,power]
  · have : i = 0 ∨ i = 1 := by norm_num at hi;omega
    rcases this with rfl|rfl <;> norm_num [tw,roots,power]

/-- A positive overestimate even when the truncation is exact. -/
def tariff (d : ℕ) : ℝ := if d < 2 then 1/1000 else 2.83

theorem tariff_pos (d : ℕ) : 0 < tariff d := by unfold tariff;split <;> norm_num

def ampExact : ℕ → ℝ
  | 0 => 1.415
  | d+1 => (2*1.001*ampExact d) + tariff d*1.415^(d+1)

theorem amp_posExact : 0 < ampExact d := by
  induction d with
  | zero => norm_num [ampExact]
  | succ d ih => rw [ampExact];have := tariff_pos d;positivity

theorem rms_roundExact (hw₀ : Early w) (h : Accurate w e d q) (hq : ‖q‖ = 1) (he : e ≤ 1/1000)
    {x X : RowData} (hf : ∀ i, Grid64 (x i)) (hx : ∀ i < 2^d, ‖x i-X i‖ ≤ 1.415*LDL.ulp 64) :
    ls d (radix w d x - linear w d X) ≤ (ampExact d)^2 * LDL.ulp 64 ^ 2 := by
  induction d generalizing q x X with
  | zero =>
    have hm := pow_le_pow_left₀ (norm_nonneg _) (hx 0 (by decide)) 2
    simpa [ls,radix,linear,path,ampExact,mul_pow] using hm
  | succ d ih =>
    have ht {i : ℕ} (hi : i < 2^d) := phase_norm h hq he hi
    rw [Accurate] at h
    let u := radix w d (fun i => x (2*i))
    let v := radix w d (fun i => x (2*i+1))
    let U := linear w d (fun i => X (2*i))
    let V := linear w d (fun i => X (2*i+1))
    let t : RowData := fun j => (v j - V j)*w d j
    let r : RowData := fun j => LDL.times 64 (v j) (w d j) - v j*w d j
    have hu : ls d (u-U) ≤ _ := ih h.2.2 (by simp [norm_pow,hq])
      (fun i => hf _) (fun i hi => hx _ (by rw [pow_succ];omega))
    have hv : ls d (v-V) ≤ _ := ih h.2.2 (by simp [norm_pow,hq])
      (fun i => hf _) (fun i hi => hx _ (by rw [pow_succ];omega))
    have hw : ls d t ≤ 1.001^2*ls d (v-V) := by
      apply ls_scaled
      intro i hi
      rw [Pi.sub_apply,show t i = (v i - V i)*w d i from rfl,norm_mul,mul_comm]
      exact mul_le_mul_of_nonneg_right (ht hi) (norm_nonneg _)
    have hm : radix w (d+1) x - linear w (d+1) X =
        join d (u-U) t + join d 0 r := by
      funext j
      simp only [Pi.sub_apply,radix,linear_step,join,select,Pi.add_apply,Pi.zero_apply,
        t,r,u,U,v,V]
      split <;> ring
    rw [hm,ampExact]
    have ht' := tariff_pos d
    apply ls_plus (by have : 0 < ampExact d := amp_posExact; positivity) (by positivity)
    · rw [ls_join]
      linarith only [hw,hu,hv,ls_zero (d := d) (u-U)]
    · have hr : ls d r ≤ 2^d * (tariff d*LDL.ulp 64)^2 := by
        apply ls_upper
        intro i hi
        unfold r tariff
        split
        next h₀ =>
          have hg : Grid64 (v i) := grid_radix w d _ (fun _ => hf _) _
          rw [grid_times hg (hw₀ d h₀ i hi),sub_self,norm_zero]
          unfold LDL.ulp;positivity
        next => exact times_tight _ _
      rw [ls_join,show ls d 0 = 0 by simp [ls]]
      have hc := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show (2:ℝ) ≤ 1.415^2 by norm_num) (d+1)
      rw [← pow_mul,Nat.mul_comm,pow_mul,pow_succ (2:ℝ)] at hc
      linarith only [hr,mul_le_mul_of_nonneg_right hc (sq_nonneg (tariff d*LDL.ulp 64))]

theorem rms_embedExact (a : Plan p d e) (hw₀ : Early (tw p.n (roots p.n d))) (x : Vec p) :
    energy (embedding d x - ft (F p d) x) ≤ (ampExact (d+1))^2 * LDL.ulp 64 ^ 2 := by
  let r := roots p.n d
  let y : RowData := readRow (fun i => (x i : ℂ))
  have hy (i : ℕ) : (y i).im = 0 := by simp [y,readRow];split <;> simp
  have hr (i : ℕ) (_ : i < 2^(d+1)) : ‖twist r y i - y i*r i‖ ≤ 1.415*LDL.ulp 64 := by
    have hz : ((y i).re : ℂ) = y i := by apply Complex.ext <;> simp [hy]
    simpa only [twist,hz] using twist_tight (y i).re (r i)
  have h := rms_roundExact hw₀ (a.fit.full a.length) (by simp [norm_pow,a.fit.2.1]) a.tiny
    (x := twist r y) (X := fun i => y i*r i) (fun _ => grid_product _ _) hr
  rw [ls_fin _ a.length] at h
  refine le_trans (le_of_eq ?_) h
  congr 1; funext j
  simp only [Pi.sub_apply,embedding,forwardQ,run_eq,lin_sum _ _ _ a.length,ft,F,r,y,read_fin,
    mul_comm ((x _ : ℝ):ℂ),← mul_assoc]

theorem rms_initExact (a : Plan p d e) (hw₀ : Early (tw p.n (roots p.n d))) (hg : P.grid = 48) (hc : P.seedCut = radius)
    {W : ℝ} (hw : (ampExact (d+1))^2 * LDL.ulp 64 ^ 2 ≤ p.n * W^2)
    (z : Seed p → ℤ) (hz : z ∈ good (Seed p)) :
    es (initErr d P z) ≤ p.n*(p.mB*W^2) := by
  have hh (i : SpectralSampler.Row p) : energy (initErr d P z i) ≤ p.n*W^2 := by
    simp only [initErr,Pi.sub_apply,seedQ,decoded_input P hg hc hz]
    exact (rms_embedExact a hw₀ (fun j => input z (index i j))).trans hw
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ => hh i).trans ?_
  simp [SpectralSampler.Row,Params.mB];ring_nf;exact le_rfl

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
