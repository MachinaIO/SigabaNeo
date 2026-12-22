import PE.ExpLUT.Practical.FastTransform.WhiteRange
import PE.ExpLUT.Practical.SchurRange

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

structure PivotRange (A : LDL.Mat n) (J : LDL.Factors n) : Prop where
  updates : SchurRange.Safe A J
  pivots : ∀ i, 10^9 ≤ J.D i ∧ J.D i ≤ 2^58
  divide : ∀ k i, ‖J.L k i‖ ≤ 10^9
  scaling : ∀ k i, ‖J.L k i‖ * |root 64 (J.D k)| < 2^63 ∧
    ‖LDL.scaled 64 (J.D k) (J.L k i)‖ < 2^63

/-- Only the spectral bound of this one slot enters the Schur estimate. -/
theorem schur_of_spectrum (c : Scalars P s γ K L) {V : Coefs p} (r : LDL.SpectralBound V s)
    (hn : p.mBar ≤ 265) (hg : 10^10 ≤ γ) (hb : base P ≤ 162000000000000000) :
    PivotRange (LDL.assemble 64 (base P) (alpha P) V)
      (LDL.factor 64 (LDL.assemble 64 (base P) (alpha P) V)) := by
  let A := LDL.assemble 64 (base P) (alpha P) V
  have he := LDL.assemble_near 64 (base P) c.coeff V
  have ha : LDL.Herm A := by
    intro i j
    rcases lt_trichotomy i j with h | h | h
    · simp [A,LDL.assemble,LDL.mirror,h,h.ne,h.ne',h.not_gt]
    · subst j;simp [A,LDL.assemble,LDL.mirror]
    · simp [A,LDL.assemble,LDL.mirror,h,h.ne,h.ne',h.not_gt]
  have hp : 0 ≤ LDL.inputError p.tau 64 (alpha P) := by
    have := c.coeff;unfold LDL.inputError LDL.ulp;positivity
  have hw : LDL.Window A (γ - p.mBar * LDL.inputError p.tau 64 (alpha P))
      (base P + p.mBar * LDL.inputError p.tau 64 (alpha P)) := by
    intro x
    have z := abs_le.mp (he.form_bound hp x)
    have w := LDL.covariance_window c.coeff r c.gap x
    unfold A; constructor <;> linarith
  have prec := c.precision
  rw [c.f] at prec
  unfold LDL.Ready at prec
  have hh := c.gap
  have pos := mul_nonneg c.coeff (sq_nonneg s)
  have h₁ : 10^9 ≤ γ/2 := by linarith
  have h₂ : 0 ≤ base P + γ/2 := by linarith
  have h₃ : base P + γ/2 ≤ 2^58 := by linarith
  have hl : γ/2 + p.mBar^2 * LDL.error 64 (γ/2) (base P + γ/2) ≤
      γ - p.mBar * LDL.inputError p.tau 64 (alpha P) := by linarith
  have hu : base P + p.mBar * LDL.inputError p.tau 64 (alpha P) +
      p.mBar^2 * LDL.error 64 (γ/2) (base P + γ/2) ≤ base P+γ/2 := by linarith
  obtain ⟨hd,hL,_⟩ := LDL.elimination 64 (by linarith : 0 < γ/2) h₂ ha hw hl hu
  have he' (k i) : ‖(LDL.factor 64 A).L k i‖ ≤ 10^9 := by
    refine (hL k i).trans ?_
    unfold LDL.sizeLimit
    rw [← le_sub_iff_add_le,div_le_iff₀ (by linarith)]
    linarith
  refine ⟨SchurRange.schur_safe hn h₁ h₂ h₃ ha hw hl hu,
    fun i => ⟨h₁.trans (hd i).1,(hd i).2.trans h₃⟩,he',fun k i => ?_⟩
  have hx : |root 64 ((LDL.factor 64 A).D k)| ≤ 2^29 := by
    rw [abs_of_nonneg (root_nonneg _ _)]
    exact (root_le 64 ((show 0 ≤ γ/2 by linarith).trans (hd k).1)).trans
      (Real.sqrt_le_iff.mpr ⟨by norm_num,(hd k).2.trans (h₃.trans (by norm_num))⟩)
  have hy := mul_le_mul (he' k i) hx (abs_nonneg _) (by norm_num)
  refine ⟨hy.trans_lt (by norm_num), (round_size _).trans_lt ?_⟩
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  exact (add_le_add hy le_rfl).trans_lt (by norm_num [LDL.ulp])

theorem schur_range (c : Scalars P s γ K L) (r : Cert d I s)
    (hn : p.mBar ≤ 265) (hg : 10^10 ≤ γ) (hb : base P ≤ 162000000000000000)
    (j : Fin p.n) :
    PivotRange (LDL.assemble 64 (base P) (alpha P) (slots d I.T j)) (factorsQ d I P j) :=
  schur_of_spectrum c (r.spectrum j) hn hg hb

theorem slot_size (r : Cert d I s) (hs : s^2 ≤ (22000:ℝ)^2) (j : Fin p.n)
    (k : Fin p.tau) (i : Fin p.mBar) : ‖slots d I.T j k i‖ ≤ 22000 :=
  le_of_sq_le_sq ((en_component _ i).trans ((spectral_row (r.spectrum j) k).trans hs)) (by norm_num)

theorem prefix_bound {A B : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (x y : CV n) (hx : ∀ i, ‖x i‖ ≤ A) (hy : ∀ i, ‖y i‖ ≤ B)
    (S : Finset (Fin n)) :
    ‖∑ i ∈ S, LDL.times 64 (x i) (y i)‖ ≤ n * (A*B + 4*LDL.ulp 64) := by
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum (g := fun _ => A*B + 4*LDL.ulp 64)
    fun i _ => (times_bound _ _).trans (add_le_add
      (mul_le_mul (hx i) (hy i) (norm_nonneg _) ha) le_rfl)).trans ?_)
  rw [Finset.sum_const,nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (by unfold LDL.ulp;positivity)
  exact_mod_cast (Finset.card_le_univ S).trans_eq (Fintype.card_fin _)

def gramPrefix (V : Coefs p) (i j : Fin p.mBar) (S : Finset (Fin p.tau)) :=
  ∑ k ∈ S, LDL.times 64 (V k i) (conj (V k j))

def GramRange (P : Profile p) (V : Coefs p) :=
  ∀ i j S, let x := gramPrefix (p := p) V i j S
           ‖x‖ < 2^63 ∧ ‖x‖*|alpha P| < 2^63 ∧
             ‖(if i = j then (base P : ℂ) else 0) - LDL.roundC 64 (x*alpha P)‖ < 2^63

/-- Bound every accumulation prefix regardless of the transform producing V. -/
theorem gram_of_spectrum {V : Coefs p} (r : LDL.SpectralBound V s)
    (hs : s^2 ≤ (22000:ℝ)^2) (hk : p.tau ≤ 30)
    (P : Profile p) (hb : |base P| ≤ 162000000000000000)
    (ha : |alpha P| ≤ 352000000) : GramRange P V := by
  intro i l S
  have packed (k : Fin p.tau) (i : Fin p.mBar) : ‖V k i‖ ≤ 22000 :=
    le_of_sq_le_sq ((en_component _ i).trans ((spectral_row r k).trans hs)) (by norm_num)
  let x := gramPrefix (p := p) V i l S
  have hx : ‖x‖ ≤ 15*10^9 := by
    refine (prefix_bound (A := 22000) (B := 22000) (by norm_num) (by norm_num)
      (fun k => V k i) (fun k => conj (V k l)) (fun k => packed k i)
      (fun k => by rw [Complex.norm_conj];exact packed k l) S).trans ?_
    exact (mul_le_mul_of_nonneg_right (show (p.tau:ℝ) ≤ 30 by exact_mod_cast hk)
      (by unfold LDL.ulp;positivity)).trans (by norm_num [LDL.ulp])
  have hy := mul_le_mul hx ha (abs_nonneg _) (by norm_num)
  refine ⟨hx.trans_lt (by norm_num),hy.trans_lt (by norm_num),(norm_sub_le _ _).trans_lt ?_⟩
  have hc : ‖(if i = l then (base P : ℂ) else 0)‖ ≤ 162000000000000000 := by
    split
    · simpa only [Complex.norm_real,Real.norm_eq_abs] using hb
    · norm_num
  refine (add_le_add hc (round_size _)).trans_lt ?_
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
  linarith only [hy,show LDL.ulp 64 ≤ 1 by norm_num [LDL.ulp]]

theorem gram_range (r : Cert d I s) (hs : s^2 ≤ (22000:ℝ)^2) (hk : p.tau ≤ 30)
    (P : Profile p) (hb : |base P| ≤ 162000000000000000)
    (ha : |alpha P| ≤ 352000000) (j : Fin p.n) : GramRange P (slots d I.T j) :=
  gram_of_spectrum (r.spectrum j) hs hk P hb ha

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
