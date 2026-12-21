import PE.ExpLUT.Practical.Source.Rational
import PE.ExpLUT.Practical.Source.Dual

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]


end

/-- Rational witnesses to positive semidefiniteness, indexed only by the
syndrome width, independent of the implementation's rounded LDL factors. -/
structure Witness (n k : ℕ) where
  D : Fin n → Fin k → ℚ
  L : Fin n → Fin k → Fin k → Pair

def verify {n a k : ℕ} (w : Pair) (s : ℚ) (T : Raw n a k) (W : Witness n k) : Bool :=
  decide (∀ j : Fin n, (∀ r, 0 ≤ W.D j r) ∧
    ∀ i h : Fin k, (if i = h then (s^2,0) else 0) -
        (∑ l : Fin a, qm (qc (qview w T j i l)) (qview w T j h l)) =
      ∑ r, qm (qm (W.L j r i) (W.D j r,0)) (qc (W.L j r h)))

def trivialWitness (n k : ℕ) (s : ℚ) : Witness n k where
  D _ _ := s^2
  L _ r i := if r = i then (1,0) else 0

noncomputable section
open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {P : Profile p} {I : Input p} {s γ K L U e t h g b δ : ℝ} {d : ℕ}


theorem verify_sound {w : Pair} {q : ℚ} (hw : incl w = primitive d)
    (hr : P.roots = quantizedRoots p d) (hf : bits P = 64) (T : Trap p)
    (W : Witness p.n p.tau) (ok : verify w q (centered T) W = true) :
    Admitted P T q := by
  intro j
  obtain ⟨hd,hm⟩ := of_decide_eq_true ok j
  refine dual_bound (gram_bound (fun r => W.D j r) (fun r i => incl (W.L j r i))
    (fun r => Rat.cast_nonneg.mpr (hd r)) ?_)
  intro i l
  have aux (z : ℚ) : incl (z,0) = (z : ℂ) := by apply Complex.ext <;> simp [incl]
  have eq := congrArg incl (hm i l)
  simp only [map_sub,map_sum,incl_qm,incl_qc,incl_view hw hr hf,apply_ite incl,
    map_zero,aux,Rat.cast_pow] at eq
  simpa only [LDL.covariance,dual,starRingEnd_self_apply,Complex.ofReal_one,mul_one,
    Complex.ofReal_pow,Complex.ofReal_ratCast,LDL.rankOne] using eq

theorem qtr_zero : qtr 0 = 0 := by simp [qtr]

theorem verify_zero {n a k : ℕ} (w : Pair) (q : ℚ) :
    verify w q (0 : Raw n a k) (trivialWitness n k q) = true := by
  apply decide_eq_true
  intro j
  refine ⟨fun r => sq_nonneg q,?_⟩
  intro i h
  have z (i : Fin k) (l : Fin a) : qview w (0 : Raw n a k) j i l = 0 := by
    simp [qview,qtr_zero,Prod.mk_zero_zero]
  have ez (x : Pair) : qm 0 x = 0 := by simp [qm]
  have cz : qc 0 = 0 := by simp [qc]
  simp only [z,cz,ez,Finset.sum_const_zero,sub_zero,trivialWitness]
  rw [Finset.sum_eq_single i]
  · by_cases e : i = h <;> simp [e,qm,qc,Prod.mk_zero_zero]
  · intro r _ hr
    simp [hr,ez]
  · simp

theorem verify_centered_zero (p : Params) (w : Pair) (q : ℚ) :
    verify w q (centered (0 : Trap p)) (trivialWitness p.n p.tau q) = true := by
  have h : centered (0 : Trap p) = 0 := by
    funext a k i
    change (0 : ZMod p.q).valMinAbs = 0
    simp
  rw [h,verify_zero]

end
end AdvancedEncryption.ExpLUT.Practical.Source
