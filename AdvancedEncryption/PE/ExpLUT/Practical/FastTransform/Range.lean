import PE.ExpLUT.Practical.FastTransform.Relative

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {w : Twiddle} {e : ℝ} {q : ℂ}

def total (d : ℕ) (x : RowData) := ∑ i ∈ Finset.range (2^d), ‖x i‖

def cap (d : ℕ) (x : RowData) := 1.001^d * total d x + loss d 0

theorem total_fin (x : RowData) (hn : n = 2^d) :
    total d x = ∑ i : Fin n, ‖x i‖ := by
  rw [total,← hn,← Fin.sum_univ_eq_sum_range (fun i => ‖x i‖)]

theorem cap_pos (x : RowData) : 0 ≤ cap d x := by
  unfold cap
  apply add_nonneg (by unfold total;positivity)
  unfold loss
  rw [zero_add]
  exact sub_nonneg.mpr (le_mul_of_one_le_right (by unfold LDL.ulp;positivity)
    (one_le_pow₀ (by norm_num)))

theorem cap_step (x : RowData) :
    cap d (ev x) + (cap d (od x)*1.001 + 4*LDL.ulp 64) ≤ cap (d+1) x := by
  have he : total (d+1) x = total d (ev x) + total d (od x) := by
    rw [total,pow_succ',split_real];rfl
  unfold cap loss
  rw [he,pow_succ (1.001:ℝ),pow_succ (2.001:ℝ)]
  linarith only [show 0 ≤ (1.001:ℝ)^d * total d (ev x) by unfold total;positivity,
    show 0 ≤ LDL.ulp 64 by unfold LDL.ulp;positivity]

/-- Every stored stage value, pre-truncation component product and
complex product after truncation is bounded. The input already includes
any twist and the final inverse scaling is treated separately. -/
def Bounded (w : Twiddle) (B : ℝ) : ℕ → RowData → Prop
  | 0,x => ‖x 0‖ ≤ B
  | d+1,x => Bounded w B d (ev x) ∧ Bounded w B d (od x) ∧
    (∀ i < 2^d, ‖radix w d (od x) i‖ * ‖w d i‖ ≤ B ∧
      ‖LDL.times 64 (radix w d (od x) i) (w d i)‖ ≤ B) ∧
    ∀ j, ‖radix w (d+1) x j‖ ≤ B

theorem times_bound (x y : ℂ) : ‖LDL.times 64 x y‖ ≤ ‖x‖*‖y‖ + 4*LDL.ulp 64 := by
  rw [← norm_mul,add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (times_err 64 _ _) le_rfl)

theorem round_size (x : ℂ) : ‖LDL.roundC 64 x‖ ≤ ‖x‖ + 2*LDL.ulp 64 := by
  rw [add_comm]
  exact (norm_le_norm_sub_add _ _).trans (add_le_add (round_err 64 _) le_rfl)

theorem bounded (h : Accurate w e d q) (hq : ‖q‖ = 1) (he : e ≤ 1/1000)
    (x : RowData) {B : ℝ} (hb : cap d x ≤ B) :
    Bounded w B d x ∧ ∀ j, ‖radix w d x j‖ ≤ cap d x := by
  induction d generalizing q x with
  | zero =>
    have hc : cap 0 x = ‖x 0‖ := by simp [cap,total,loss]
    simpa [Bounded,radix,hc] using hb
  | succ d ih =>
    have ht {i : ℕ} (hi : i < 2^d) := phase_norm h hq he hi
    rw [Accurate] at h
    have hc := cap_step (d := d) x
    have h₁ := cap_pos (d := d) (ev x)
    have h₂ := cap_pos (d := d) (od x)
    have hp : 0 ≤ LDL.ulp 64 := by unfold LDL.ulp;positivity
    obtain ⟨hu,ha⟩ := ih h.2.2 (by simp [norm_pow,hq]) (ev x) (by linarith)
    obtain ⟨hv,hb'⟩ := ih h.2.2 (by simp [norm_pow,hq]) (od x) (by linarith)
    have hm (i : ℕ) (hi : i < 2^d) :
        ‖radix w d (od x) i‖*‖w d i‖ ≤ cap d (od x)*1.001 :=
      mul_le_mul (hb' i) (ht hi) (norm_nonneg _) h₂
    have hr (i : ℕ) (hi : i < 2^d) :
        ‖LDL.times 64 (radix w d (od x) i) (w d i)‖ ≤ cap d (od x)*1.001 + 4*LDL.ulp 64 :=
      (times_bound _ _).trans (add_le_add (hm i hi) le_rfl)
    have hj (j : ℕ) : ‖radix w (d+1) x j‖ ≤ cap (d+1) x := by
      rw [radix]
      have hl := (add_le_add (ha (j%2^d)) (hr _ (Nat.mod_lt j (by positivity)))).trans hc
      unfold select;split
      · exact (norm_add_le _ _).trans hl
      · exact (norm_sub_le _ _).trans hl
    refine ⟨⟨hu,hv,fun i hi => ⟨?_,?_⟩,fun j => (hj j).trans hb⟩,hj⟩
    · linarith only [hm i hi,hc,hb,h₁,hp]
    · linarith only [hr i hi,hc,hb,h₁]

def ForwardRange (d : ℕ) (x : CV n) (B : ℝ) :=
  let r := roots n d
  (∀ i : Fin n, ‖x i‖ * ‖r i‖ ≤ B) ∧
  Bounded (tw n r) B (d+1) (twist r (readRow x)) ∧ ∀ j, ‖forwardQ d x j‖ ≤ B

theorem forward_range (a : Plan p d e) (hd : d ≤ 14) (x : CV p.n)
    {A B : ℝ} (hx : ∀ i, ‖x i‖ ≤ A) (ha : 0 ≤ A)
    (hb : 32768 * 1.016 * (A*1.001 + 4*LDL.ulp 64) + 1 ≤ B) :
    ForwardRange d x B := by
  let r := roots p.n d
  have hr (i : Fin p.n) : ‖x i‖*‖r i‖ ≤ A*1.001 :=
    mul_le_mul (hx i) (a.fit.norm a.tiny i.isLt) (norm_nonneg _) ha
  have hn : (p.n:ℝ) ≤ 32768 := by
    exact_mod_cast (a.length.le.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd)))
  have hc : cap (d+1) (twist r (readRow x)) ≤ B := by
    have ht : total (d+1) (twist r (readRow x)) ≤ 32768*(A*1.001 + 4*LDL.ulp 64) := by
      rw [total_fin _ a.length]
      refine (Finset.sum_le_sum (s := Finset.univ) (g := fun _ => A*1.001 + 4*LDL.ulp 64)
        fun i _ => ?_).trans ?_
      · rw [twist,read_fin];exact (times_bound _ _).trans (add_le_add (hr i) le_rfl)
      · simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using mul_le_mul_of_nonneg_right hn
          (show 0 ≤ A*1.001 + 4*LDL.ulp 64 by unfold LDL.ulp;positivity)
    unfold cap
    have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.001) (Nat.succ_le_succ hd)
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.001) (Nat.succ_le_succ hd)
    apply le_trans _ hb
    rw [mul_comm (32768:ℝ),mul_assoc]
    apply add_le_add (mul_le_mul (hs.trans (by norm_num)) ht (by unfold total; positivity) (by norm_num))
    unfold loss
    exact le_trans (sub_le_sub (mul_le_mul_of_nonneg_left hu (by unfold LDL.ulp;positivity)) le_rfl) (by norm_num [LDL.ulp])
  obtain ⟨h₁,h₂⟩ := bounded (a.fit.full a.length) (by simp [norm_pow,a.fit.2.1]) a.tiny _ hc
  refine ⟨fun i => (hr i).trans ?_,h₁,fun j => ?_⟩
  · linarith [show 0 ≤ LDL.ulp 64 by unfold LDL.ulp;positivity]
  · rw [forwardQ,run_eq];exact (h₂ _).trans hc

def InverseRange (d : ℕ) (x : CV n) :=
  let r := starRow (roots n d)
  Bounded (tw n r) (2^63) (d+1) (readRow x) ∧
    ∀ i : Fin n, ‖run (d+1) n r (readRow x) i‖ * ‖r i‖ < 2^64 ∧
      ‖beforeDiv d x i‖ < 2^64 ∧ ‖inverseQ d x i‖ < 2^63

theorem inverse_range (a : Plan p d e) (hd : d ≤ 14) (x : CV p.n)
    (hx : energy x ≤ 10^33) : InverseRange d x := by
  let r := starRow (roots p.n d)
  have hn : (p.n:ℝ) ≤ 32768 := by
    exact_mod_cast (a.length.le.trans (Nat.pow_le_pow_right (by decide) (Nat.succ_le_succ hd)))
  have hc : cap (d+1) (readRow x) ≤ 6*10^18 := by
    have ht : total (d+1) (readRow x) ≤ 58*10^17 := by
      rw [total_fin _ a.length];simp only [read_fin]
      apply le_of_sq_le_sq _ (by norm_num)
      exact (complex_limit x).trans ((mul_le_mul hn hx (en_pos _) (by norm_num)).trans (by norm_num))
    unfold cap loss
    have hs := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 1.001) (Nat.succ_le_succ hd)
    have hu := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2.001) (Nat.succ_le_succ hd)
    exact (add_le_add (mul_le_mul hs ht (by unfold total; positivity) (by positivity))
      (sub_le_sub (mul_le_mul_of_nonneg_left hu (by unfold LDL.ulp;positivity)) le_rfl)).trans
      (by norm_num [LDL.ulp])
  obtain ⟨h₁,h₂⟩ := bounded (a.fit.star.full a.length) (by simp [norm_pow,a.fit.2.1]) a.tiny _
    (hc.trans (by norm_num : (6:ℝ)*10^18 ≤ 2^63))
  refine ⟨h₁,fun i => ?_⟩
  have hu : ‖run (d+1) p.n r (readRow x) i‖ * ‖r i‖ ≤ 61*10^17 := by
    rw [run_eq]
    exact (mul_le_mul ((h₂ _).trans hc) (a.fit.star.norm a.tiny i.isLt)
      (norm_nonneg _) (by norm_num)).trans (by norm_num)
  have hv : ‖beforeDiv d x i‖ ≤ 62*10^17 :=
    (times_bound _ _).trans ((add_le_add hu le_rfl).trans (by norm_num [LDL.ulp]))
  refine ⟨hu.trans_lt (by norm_num),hv.trans_lt (by norm_num),(round_size _).trans_lt ?_⟩
  rw [norm_div,Complex.norm_natCast]
  have hp : (1:ℝ) ≤ p.n := by exact_mod_cast (show 1 ≤ p.n by rw [a.length]; exact Nat.one_le_pow _ _ (by decide))
  exact (add_le_add ((div_le_self (norm_nonneg _) hp).trans hv) le_rfl).trans_lt
    (by norm_num [LDL.ulp])

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
