import PE.ExpLUT.Practical.Source.ExactCap.Decision

/-! Equality of the rational dual Gram test and the spectral predicate on every input. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

/-- The smaller of the two profile dimensions, the gadget width,
suffices for the spectral decision. -/
def difference (s : ℚ) (u : Rect k a) : Square k :=
  fun i h => (if i = h then (s^2,0) else 0) -
    ∑ l : Fin a, qm (qc (u i l)) (u h l)

def frequency (s : ℚ) (u : Rect k a) : Bool := check k (fetch (store (difference s (fetch (store u)))))

def accepts (w : Pair) (s : ℚ) (T : Raw n a k) : Bool :=
  decide (∀ j : Fin n, frequency s (qview w T j) = true)

noncomputable section
open LDL

theorem dual_iff (V : Fin k → LDL.Vec a) (s : ℝ) :
    SpectralBound (dual V) s ↔ SpectralBound V s := by
  refine ⟨dual_bound,fun hv => dual_bound ?_⟩
  have he : dual (dual V) = V := by
    funext i j
    simp only [dual,starRingEnd_self_apply]
  rw [he]
  exact hv

theorem covariance_iff (V : Fin k → LDL.Vec a) (s : ℝ) :
    Nonnegative (covariance (s^2) 1 V) ↔ SpectralBound V s := by
  simp only [Nonnegative,covariance_form,one_mul,sub_nonneg,SpectralBound]

theorem matrix_eq (s : ℚ) (u : Rect k a) :
    toC (difference s u) = covariance ((s:ℝ)^2) 1 (dual (fun i j => incl (u i j))) := by
  have aux (z : ℚ) : incl (z,0) = (z : ℂ) := by apply Complex.ext <;> simp [incl]
  funext i h
  simp only [toC,difference,map_sub,apply_ite incl,map_sum,map_zero,incl_qm,incl_qc,
    covariance,dual,starRingEnd_self_apply,aux,Rat.cast_pow,Complex.ofReal_pow,
    Complex.ofReal_ratCast,Complex.ofReal_one,mul_one]

theorem frequency_iff (s : ℚ) (u : Rect k a) :
    frequency s u = true ↔ SpectralBound (fun i j => incl (u i j)) (s:ℝ) := by
  have hh : Herm (toC (difference s u)) := by
    rw [matrix_eq]
    exact covariance_herm _ _ _
  rw [frequency,fetch_store,fetch_store,check_iff _ hh,matrix_eq,covariance_iff,dual_iff]

variable {P : Profile p} {d : ℕ}

theorem accepts_iff {w : Pair} (hw : incl w = primitive d)
    (hr : P.roots = quantizedRoots p d) (hf : bits P = 64) (s : ℚ) (T : Trap p) :
    accepts w s (centered T) = true ↔ Admitted P T (s:ℝ) := by
  simp only [accepts,decide_eq_true_eq,frequency_iff,incl_view hw hr hf,Admitted]

#print axioms frequency_iff
#print axioms accepts_iff
end

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
