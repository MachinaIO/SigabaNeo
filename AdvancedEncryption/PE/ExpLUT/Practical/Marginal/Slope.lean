import PE.ExpLUT.Practical.Marginal.Iso

namespace AdvancedEncryption.ExpLUT.Practical.Source.Marginal
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2200000
set_option maxRecDepth 5000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {ι : Type} [Fintype ι] {p : Params}

open Strict

/-- Embed a single row into the full white tape, with all other coefficients zero. -/
def putRow {m n : ℕ} (k : Fin m) (f : Fin n → ℝ) (x : Fin (m*n)) :=
  let t := (finProdFinEquiv.symm x : Fin m × Fin n)
  if t.1 = k then f t.2 else 0

theorem put_dot {m n : ℕ} (k : Fin m) (f : Fin n → ℝ) (y : Fin (m*n) → ℝ) :
    putRow k f ⬝ᵥ y = ∑ j, f j * y (finProdFinEquiv (k,j)) := by
  unfold dotProduct
  rw [← (finProdFinEquiv (m := m) (n := n)).sum_comp,Fintype.sum_prod_type,Finset.sum_comm]
  simp [putRow, ite_mul]

theorem put_sq {m n : ℕ} (k : Fin m) (f : Fin n → ℝ) :
    putRow k f ⬝ᵥ putRow k f = f ⬝ᵥ f := by
  rw [put_dot]
  simp [dotProduct,putRow]

def injectRow (k : Fin p.tau) (f : Fin p.n → ℝ) : Seed p → ℝ :=
  putRow (finSumFinEquiv (Sum.inr k : SpectralSampler.Row p)) f

theorem inject_dot (k : Fin p.tau) (f : Fin p.n → ℝ) (y : Seed p → ℝ) :
    injectRow (p := p) k f ⬝ᵥ y = ∑ j, f j * y (index (.inr k) j) :=
  put_dot (finSumFinEquiv (Sum.inr k : SpectralSampler.Row p)) f y

theorem inject_sq (k : Fin p.tau) (f : Fin p.n → ℝ) :
    injectRow (p := p) k f ⬝ᵥ injectRow (p := p) k f = f ⬝ᵥ f :=
  put_sq (finSumFinEquiv (Sum.inr k : SpectralSampler.Row p)) f

def B := bottomRoot calendarProfile
def D := 2*B^2
def V := variance calendarProfile.roundingStd
def coeffs (l : Fin calendar.n) := innerRow calendarProfile first l + innerRow calendarProfile second l
def slope (k : Fin calendar.tau) :=
  (B/(grid:ℝ)) • injectRow (p := calendar) k coeffs

theorem B_eq : B = 7407401598430443778695741179/2^64 :=
  (calendar_raw calendarProfile rfl rfl rfl rfl).2.1

theorem B_range : 4*10^8 ≤ B ∧ B ≤ 5*10^8 := by norm_num [B_eq]
theorem B_pos : 0 < B := by linarith [B_range.1]
theorem D_large : 256 ≤ D := by norm_num [D,B_eq]
theorem V_range : 16 ≤ V ∧ V ≤ 25 := by
  have he : calendarProfile.roundingStd = trapdoorStdDev := rfl
  norm_num [V,variance,he,trapdoorStdDev]

theorem row_bound_aux {P : Profile p} {d : ℕ} {e : ℝ} (ht : Table P d e)
    (i l : Fin p.n) : |innerRow P i l| ≤ 2 := by
  have hr (j i) : ‖P.roots j i‖ ≤ 1.001 := by
    refine (norm_le_norm_sub_add _ (idealRoots p d j i)).trans ?_
    have hu : ‖idealRoots p d j i‖ = 1 := by simp [idealRoots,norm_pow,unit_root]
    linarith [ht.near j i,ht.small]
  unfold innerRow
  rw [abs_div,abs_of_nonneg (Nat.cast_nonneg p.n : (0:ℝ) ≤ p.n),div_le_iff₀ (by rw [ht.size]; positivity : (0:ℝ)<p.n)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans (b := ∑ _j : Fin p.n, (2:ℝ))
    (Finset.sum_le_sum fun j _ => ?_) ?_)
  · refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,Complex.norm_conj]
    exact (mul_le_mul (hr j i) (hr j l) (norm_nonneg _) (by norm_num)).trans (by norm_num)
  · simp [mul_comm]

theorem row_bound (i l : Fin calendar.n) : |innerRow calendarProfile i l| ≤ 2 :=
  row_bound_aux calendar_table_bound i l

theorem coeffs_bound (l : Fin calendar.n) : |coeffs l| ≤ 4 :=
  (abs_add_le _ _).trans (by linarith [row_bound first l,row_bound second l])

theorem slope_le (k : Fin calendar.tau) (x : Seed calendar) :
    64*(slope k x)^2 ≤ D+2*V := by
  have he : |injectRow (p := calendar) k coeffs x| ≤ 4 := by
    unfold injectRow putRow;dsimp only
    split
    · exact coeffs_bound _
    · norm_num
  have h := pow_le_pow_left₀ (abs_nonneg _) he 2
  rw [sq_abs] at h
  rw [slope,Pi.smul_apply,smul_eq_mul,mul_pow]
  norm_num [D,B_eq,grid]
  linarith only [h,V_range.1]

theorem slope_energy (k : Fin calendar.tau) :
    2*(1+3/10^14)^2*B^2 ≤ variance grid*(slope k ⬝ᵥ slope k) := by
  unfold slope
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,inject_sq]
  have he : 2*(1+3/10^14)^2 ≤ coeffs ⬝ᵥ coeffs := amplified
  norm_num [variance,grid]
  linarith only [mul_le_mul_of_nonneg_right he (sq_nonneg B)]

theorem slope_dot (k : Fin calendar.tau) (z : Seed calendar → ℤ) :
    slope k ⬝ᵥ realVec z = B * (∑ l, coeffs l * input z (index (.inr k) l)) := by
  rw [slope,smul_dotProduct,smul_eq_mul,inject_dot,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [input,Pi.smul_apply,smul_eq_mul,div_eq_mul_inv]
  ring

theorem slope_limit (k : Fin calendar.tau) {z : Seed calendar → ℤ}
    (hz : z ∈ good (Seed calendar)) : |slope k ⬝ᵥ realVec z| ≤ 10^19 := by
  have hx (x : Seed calendar) : |input z x| ≤ 24 := by
    have he := hz x
    have h : |(z x:ℝ)| ≤ (radius:ℝ) := by
      rw [← Int.cast_abs,← Int.natCast_natAbs]
      exact_mod_cast he
    rw [input,Pi.smul_apply,smul_eq_mul,realVec,abs_mul]
    norm_num [grid,radius] at *
    linarith
  rw [slope_dot,abs_mul,abs_of_pos B_pos]
  have he : |∑ l, coeffs l * input z (index (.inr k) l)| ≤ ∑ _ : Fin calendar.n, (4*24:ℝ) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _ => ?_)
    rw [abs_mul]
    exact mul_le_mul (coeffs_bound _) (hx _) (abs_nonneg _) (by norm_num)
  refine (mul_le_mul B_range.2 he (abs_nonneg _) (by norm_num)).trans ?_
  norm_num [calendar]

theorem center_shift (I : Input calendar) (k : Fin calendar.tau) {z : Seed calendar → ℤ}
    (hz : z ∈ good (Seed calendar)) :
    let c := decoded I calendarProfile z (.inr k,first) + decoded I calendarProfile z (.inr k,second)
    |c| ≤ 10^20 ∧ |c - slope k ⬝ᵥ realVec z| ≤ 52/10^16*B := by
  intro c
  have h : |c - slope k ⬝ᵥ realVec z| ≤ 52/10^16*B := by
    rw [slope_dot]
    simp only [coeffs,add_mul,Finset.sum_add_distrib, mul_add B]
    unfold c B
    have hi := calendar_bottom I hz k first
    have hj := calendar_bottom I hz k second
    rw [abs_le] at hi hj ⊢
    constructor <;> linarith
  exact ⟨by linarith [abs_sub_abs_le_abs_sub c (slope k ⬝ᵥ realVec z),slope_limit k hz,B_range.2],h⟩

end
end AdvancedEncryption.ExpLUT.Practical.Source.Marginal
