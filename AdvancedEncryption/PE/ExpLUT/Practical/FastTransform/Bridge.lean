import PE.ExpLUT.Practical.FastTransform.Tables

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

theorem lin_sum (w : Twiddle) (x : RowData) (j : ℕ) (hn : n = 2^d) :
    linear w d x j = ∑ i : Fin n, path w d j i * x i := by
  rw [linear, ← hn, ← Fin.sum_univ_eq_sum_range (fun i => path w d j i * x i)]

theorem run_error {r : RowData} {z : ℂ} {e a : ℝ} (hn : n = 2^d) (h : Fits n r z e)
    (he : e ≤ 1/1000) (x X : RowData) (hx : ∀ i, ‖x i-X i‖ ≤ a) (j : ℕ) :
    ‖run d n r x j - ∑ i : Fin n, path (tw n r) d j i * X i‖ ≤ loss d a := by
  rw [run_eq,← lin_sum _ X _ hn]
  exact round_bound (h.full hn) (by simp [norm_pow,h.2.1]) he (fun i _ => hx i) j

def forwardLoss (d : ℕ) := loss (d+1) (4*LDL.ulp 64)
def lastLoss (d : ℕ) := 4*LDL.ulp 64 + loss (d+1) 0 * 1.001

theorem forward_round {e : ℝ} (a : Plan p d e) (x : CV p.n) (j : Fin p.n) :
    ‖forwardQ d x j - ∑ i, F p d j i * x i‖ ≤ forwardLoss d := by
  let r := roots p.n d
  have h := run_error a.length a.fit a.tiny (twist r (readRow x))
    (fun i => readRow x i * r i) (fun i => times_err 64 _ _) j
  simpa only [F,forwardQ,r,read_fin,mul_comm (x _),← mul_assoc,forwardLoss] using h

theorem embed_round {e : ℝ} (a : Plan p d e) (x : Vec p) (j : Fin p.n) :
    ‖embedding d x j - ft (F p d) x j‖ ≤ forwardLoss d :=
  forward_round a _ _

theorem before_round {e : ℝ} (a : Plan p d e) (x : CV p.n) (i : Fin p.n) :
    ‖beforeDiv d x i - adj (p := p) (S p d) x i‖ ≤ lastLoss d := by
  let r := starRow (roots p.n d)
  let u := run (d+1) p.n r (readRow x) i
  let v := ∑ j : Fin p.n, path (tw p.n r) (d+1) i j.val * x j
  have h : ‖u-v‖ ≤ loss (d+1) 0 := by
    simpa only [read_fin] using run_error a.length a.fit.star a.tiny (readRow x)
      (readRow x) (a := 0) (by simp) i
  have he : adj (p := p) (S p d) x i = v * r i := by
    simp only [adj,S,starRingEnd_self_apply,v,r,Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
  rw [he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (u*r i) _).trans
    (add_le_add (times_err 64 u (r i)) ?_)
  rw [← sub_mul,norm_mul]
  exact mul_le_mul h (a.fit.star.norm a.tiny i.isLt) (norm_nonneg _) ((norm_nonneg _).trans h)

theorem inverse_round {e : ℝ} (a : Plan p d e) (x : CV p.n) (i : Fin p.n) :
    ‖inverseQ d x i - adj (p := p) (S p d) x i / (p.n:ℂ)‖ ≤
      2*LDL.ulp 64 + lastLoss d / p.n := by
  refine (norm_sub_le_norm_sub_add_norm_sub _ (beforeDiv d x i / (p.n:ℂ)) _).trans
    (add_le_add (round_err _ _) ?_)
  rw [← sub_div,norm_div,Complex.norm_natCast]
  exact div_le_div_of_nonneg_right (before_round a x i) (by positivity)

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
