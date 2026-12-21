import PE.ExpLUT.Practical.Source.ComplexEnergy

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

/-- Per-frequency squared error, summed across the entire row. -/
def RowError (P : Profile p) (d : ℕ) (t : ℝ) :=
  ∀ j, energy (fun i => P.roots j i-idealRoots p d j i) ≤ t^2

theorem row_uniform (ht : Table P d e) (hs : p.n*e^2 ≤ t^2) : RowError P d t := by
  intro j
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
      pow_le_pow_left₀ (norm_nonneg _) (ht.near j i) 2).trans ?_
  simpa using hs

theorem row_apply (h : RowError P d t) (x : Vec p) (j : Fin p.n) :
    ‖ft P.roots x j - ft (idealRoots p d) x j‖^2 ≤ t^2 * (x ⬝ᵥ x) := by
  unfold ft
  rw [← Finset.sum_sub_distrib]
  simp_rw [← sub_mul]
  have hb := sum_norm_sq (fun i => P.roots j i-idealRoots p d j i) (fun i => (x i:ℂ))
  refine hb.trans ((mul_le_mul_of_nonneg_right (h j) (en_pos _)).trans ?_)
  simp only [energy,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  simp [sq,dotProduct]

theorem range_sq (n : ℕ) :
    3 * ∑ j ∈ Finset.range n, (j:ℝ)^2 ≤ (n:ℝ)^3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,Nat.cast_succ]
    linarith [Nat.cast_nonneg (α := ℝ) n]

theorem times_odd (n d j : ℕ) (hn : n = 2*2^d) (f : ℕ → ℝ) :
    ∑ i : Fin n, f (((2*j+1)*i.val)%(2*n)%(n/2)) =
      2 * ∑ i ∈ Finset.range (2^d), f i := by
  have hm : n/2 = 2^d := by rw [hn]; omega
  have hn' : 0 < n := by rw [hn]; positivity
  have hc : Nat.Coprime (2*j+1) n := by
    have hx : Nat.Coprime (2*j+1) 2 := Nat.coprime_two_right.mpr ⟨j,rfl⟩
    rw [hn]; exact hx.mul_right (hx.pow_right d)
  let g : Fin n → Fin n := fun i => ⟨((2*j+1)*i.val)%n,Nat.mod_lt _ hn'⟩
  have hinj : Function.Injective g := by
    intro i k e
    exact Fin.ext ((Nat.ModEq.cancel_left_of_coprime hc.symm (congrArg Fin.val e :
      (2*j+1)*i.val ≡ (2*j+1)*k.val [MOD n])).eq_of_lt_of_lt i.isLt k.isLt)
  let u := Equiv.ofBijective g ⟨hinj,Finite.surjective_of_injective hinj⟩
  have hd : 2^d ∣ n := by rw [hn]; exact dvd_mul_left _ _
  rw [hm]
  calc
    _ = ∑ i : Fin n, f ((u i).val % (2^d)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      change _ = f (((2*j+1)*i.val)%n%(2^d))
      rw [Nat.mod_mod_of_dvd _ (hd.trans (dvd_mul_left n 2)),Nat.mod_mod_of_dvd _ hd]
    _ = ∑ i : Fin n, f (i.val % (2^d)) := Equiv.sum_comp u (fun i => f (i.val % (2^d)))
    _ = _ := by
      rw [Fin.sum_univ_eq_sum_range (fun i => f (i % (2^d))),hn,two_mul,Finset.sum_range_add,two_mul]
      congr 1
      · exact Finset.sum_congr rfl fun i hi => by rw [Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]
      · exact Finset.sum_congr rfl fun i hi => by
          rw [Nat.add_mod_left,Nat.mod_eq_of_lt (Finset.mem_range.mp hi)]

theorem row_power {a : ℝ} (hn : p.n = 2*2^d)
    (hr : P.roots = quantizedRoots p d) (he : ‖primitive d - exactRoot d‖ ≤ e)
    (ha : 0 ≤ a) (hm : (2:ℝ)^d*a ≤ 1/1000)
    (hb : 4*LDL.ulp 64 + 1.001*e ≤ a)
    (hu : 2*(2^d:ℝ)^3*a^2 ≤ 3*t^2) : RowError P d t := by
  intro j
  let k (i : Fin p.n) := ((2*j.val+1)*i.val) % (2*p.n) % (p.n/2)
  have hf (i) : ‖P.roots j i - idealRoots p d j i‖ ≤ (k i:ℝ)*a := by
    have hk : k i ≤ 2^d := by
      apply le_trans (Nat.mod_lt _ (by rw [hn, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]; positivity : 0 < p.n/2)).le
      omega
    rw [hr]
    unfold quantizedRoots idealRoots
    dsimp only
    rw [← mul_sub, norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
    exact power_bound he ha ((mul_le_mul_of_nonneg_right (by exact_mod_cast hk) ha).trans hm) hb
  refine (Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    pow_le_pow_left₀ (norm_nonneg _) (hf i) 2).trans ?_
  unfold k
  rw [times_odd _ _ _ hn (fun i => ((i:ℝ)*a)^2)]
  simp only [mul_pow,← Finset.sum_mul]
  have hx := range_sq (2^d)
  push_cast at hx
  linarith [mul_le_mul_of_nonneg_right hx (sq_nonneg a)]

theorem sharper14 : ‖primitive 14 - exactRoot 14‖ ≤ 873/10^20 := by
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  obtain ⟨⟨hr,l,h⟩,hi,u,v⟩ := step14
  simp only [Complex.sub_re, Complex.sub_im, hr, hi, exactRoot]
  push_cast
  rw [abs_eq_max_neg, abs_eq_max_neg, max_def, max_def]
  split_ifs <;> linarith

theorem small_mean : RowError smallProfile 3 (8/10^18) :=
  row_power (a := 42/10^20) rfl rfl primitive3 (by norm_num) (by norm_num)
    (by norm_num [LDL.ulp]) (by norm_num)

theorem noisy_mean : RowError noisyProfile 3 (8/10^18) :=
  row_power (a := 42/10^20) rfl rfl primitive3 (by norm_num) (by norm_num)
    (by norm_num [LDL.ulp]) (by norm_num)

theorem calendar_mean : RowError calendarProfile 14 (154/10^13) :=
  row_power (a := 896/10^20) rfl rfl sharper14 (by norm_num) (by norm_num)
    (by norm_num [LDL.ulp]) (by norm_num)

end
end AdvancedEncryption.ExpLUT.Practical.Source
