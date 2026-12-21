import PE.ExpLUT.Practical.FastTransform.Model
import PE.ExpLUT.Practical.FastTransform.Arithmetic

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable {e : ℝ}

structure Plan (p : Params) (d : ℕ) (e : ℝ) : Prop where
  size : p.n = 2*2^d
  fit : Fits p.n (roots p.n d) (exactRoot d) e
  pos : 0 ≤ e
  small : ((d:ℝ)+1)*e ≤ 1/2000

theorem Plan.length (a : Plan p d e) : p.n = 2^(d+1) := by rw [a.size,pow_succ']

theorem Plan.tiny (a : Plan p d e) : e ≤ 1/1000 := by
  linarith [a.small,mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) a.pos]

def fe (d : ℕ) (e : ℝ) := ((d:ℝ)+1)*(1.001*e)*1.001 + e

theorem Plan.path {r : RowData} {z : ℂ} (a : Plan p d e) (h : Fits p.n r z e)
    (j i k : Fin p.n) :
    ‖path (tw p.n r) (d+1) j i * r k - z^k.val*((z^2)^j.val)^i.val‖ ≤ fe d e := by
  have hn := a.length
  have he := path_bound (h.full hn) (by simp [norm_pow,h.2.1]) a.pos
    (by push_cast;exact a.small) (show j.val < 2^(d+1) by rw [←hn];exact j.isLt)
    (show i.val < 2^(d+1) by rw [←hn];exact i.isLt)
  let u := ((z^2)^j.val)^i.val
  rw [mul_comm (z^k.val)]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u*r k) _).trans ?_
  change ‖_ - u*_‖ + ‖u*_ - u*_‖ ≤ _
  rw [← sub_mul,← mul_sub,norm_mul,norm_mul,show ‖u‖ = 1 by simp [u,norm_pow,h.2.1],one_mul]
  push_cast at he
  exact add_le_add (mul_le_mul he (h.norm a.tiny k.isLt) (norm_nonneg _)
    (le_trans (norm_nonneg _) he)) (h.2.2 _ k.isLt)

theorem Plan.forward (a : Plan p d e) (j i : Fin p.n) :
    ‖F p d j i - idealRoots p d j i‖ ≤ fe d e := by
  rw [factor_root a.size,pow_right_comm _ i.val j.val]
  exact a.path a.fit j i i

theorem Plan.inverse (a : Plan p d e) (j i : Fin p.n) :
    ‖S p d j i - idealRoots p d j i‖ ≤ fe d e := by
  rw [← Complex.norm_conj, map_sub, factor_root a.size,map_mul,map_pow,map_pow,map_pow,map_pow,
    S,starRingEnd_self_apply]
  exact a.path a.fit.star i j i

theorem path_first (w : Twiddle) (j : ℕ) : path w d j 0 = 1 := by
  induction d generalizing j with
  | zero => rfl
  | succ d ih => simp [path,ih]

theorem path_zero (w : Twiddle) (hw : ∀ t, w t 0 = 1) (i : ℕ) : path w d 0 i = 1 := by
  induction d generalizing i with
  | zero => rfl
  | succ d ih => simp [path,ih,phase,hw]

def pf (P : Profile p) (d : ℕ) := { P with roots := F p d }
def ps (P : Profile p) (d : ℕ) := { P with roots := S p d }

theorem Plan.tables (a : Plan p d e) (P : Profile p) (h : fe d e ≤ 1/1000) :
    Table (pf P d) d (fe d e) ∧ Table (ps P d) d (fe d e) := by
  have hp : 0 ≤ fe d e := by have := a.pos;unfold fe;positivity
  refine ⟨⟨a.size,hp,h,a.forward,?_⟩,⟨a.size,hp,h,a.inverse,?_⟩⟩
  · intro j i hi
    simp [pf,F,hi,path_first,roots,power]
  · intro j i hi
    have hz (l : ℕ) : tw p.n (starRow (roots p.n d)) l 0 = 1 := by
      simp [tw,starRow,roots,power]
    simp only [ps,S,hi,path_zero _ hz]
    simp [starRow,roots,power]

theorem small_plan : Plan small 3 (4/10^18) :=
  ⟨rfl,fits_profile small_table_bound rfl,by norm_num,by norm_num⟩

theorem noisy_plan : Plan smallNoisy 3 (4/10^18) :=
  ⟨rfl,fits_profile noisy_table_bound rfl,by norm_num,by norm_num⟩

theorem calendar_plan : Plan calendar 14 (147/10^15) := by
  have ht : Table calendarProfile 14 (147/10^15) :=
    table _ _ (896/10^20) _ _ rfl rfl sharper14 (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [LDL.ulp])
  exact ⟨rfl,fits_profile ht rfl,by norm_num,by norm_num⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
