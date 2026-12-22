import PE.ExpLUT.Practical.FastTransform.Network

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
variable {e t : ℝ}

def action (R : Fin n → CV n) (x : CV n) (j : Fin n) := ∑ i, R j i*x i

def Spectral (R : Fin n → CV n) (t : ℝ) :=
  ∀ x : CV n, energy (action R x) ≤ t^2 * (n*energy x)

theorem Spectral.dual {R : Fin n → CV n} (h : Spectral R t) : Spectral (Source.dual R) t := by
  let M : Fin n → CV n := fun i j => R j i
  have hx : LDL.SpectralBound (Source.dual M) (t*Real.sqrt n) := by
    intro x
    simp only [Source.dual,M,starRingEnd_self_apply,mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),
      mul_assoc]
    exact h x
  intro x
  have he := dual_bound hx x
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _),mul_assoc] at he
  exact he

theorem spectral_net {R : Fin p.n → CV p.n} (b : Bool) (a : Plan p d e) (hd : d+1 ≤ 15)
    (he : 0 < e) (ht : 1.001*dev (d+1) e+e ≤ t) {r : RowData} {z : ℂ} (h : Fits p.n r z e)
    (hr : ∀ x j, action R x j = network p.n (d+1) b r (readRow x) j -
      network p.n (d+1) b (fun i => z^i) (readRow x) j) : Spectral R t := by
  intro x
  have hx := relative h a.length hd he a.tiny b (readRow x)
  rw [ls_fin _ a.length,ls_fin _ a.length,show (2:ℝ)^(d+1) = p.n by exact_mod_cast a.length.symm] at hx
  simp only [read_fin,Pi.sub_apply] at hx
  rw [show action R x = _ from funext (hr x)]
  exact hx.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (by unfold dev;positivity) ht 2) (mul_nonneg (Nat.cast_nonneg _) (en_pos _)))

theorem forward_spectral (a : Plan p d e) (hd : d+1 ≤ 15)
    (he : 0 < e) (ht : 1.001*dev (d+1) e+e ≤ t) :
    Spectral (F p d - idealRoots p d) t := by
  apply spectral_net true a hd he ht a.fit
  intro x j
  simp only [action,Pi.sub_apply,network,postTw,preTw,ite_true,mul_one,
    lin_sum _ _ _ a.length,read_fin,pure_path a.fit a.length,
    F,factor_root a.size,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_right_comm _ i.val j.val]
  ring

theorem inverse_spectral (a : Plan p d e) (hd : d+1 ≤ 15)
    (he : 0 < e) (ht : 1.001*dev (d+1) e+e ≤ t) :
    Spectral (S p d - idealRoots p d) t := by
  suffices h : Spectral (Source.dual (S p d - idealRoots p d)) t by
    have hh (R : Fin p.n → CV p.n) : Source.dual (Source.dual R) = R := by
      funext i j;simp [Source.dual]
    simpa only [hh] using h.dual
  apply spectral_net false a hd he ht a.fit.star
  intro x j
  simp only [action,Source.dual,Pi.sub_apply,network,postTw,preTw,Bool.false_eq_true,ite_false,
    mul_one,lin_sum _ _ _ a.length,read_fin,pure_path a.fit.star a.length,
    S,factor_root a.size,map_sub,map_mul,map_pow,starRingEnd_self_apply,
    Finset.sum_mul,← Finset.sum_sub_distrib,starRow]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
