import PE.ExpLUT.Practical.FastWords.Complex

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

def changeAt (F : LDL.Factors n) (k i j : Fin n) :=
  LDL.update 64 (F.D k) (F.L k i) (F.L k j)

/-- On a diagonal entry the imaginary part is cleared after the subtraction.
The running real part and both off-diagonal parts retain all previous updates. -/
def Cell (i j : Fin n) (z : ℂ) : Prop :=
  if i = j then |z.re| < 2^64 else ‖z‖ < 2^64

structure Budget (A : LDL.Mat n) (F : LDL.Factors n) : Prop where
  pivots : ∀ k, 0 < F.D k
  column : ∀ k i, ‖F.L k i‖ < 2^64
  products : ∀ k i j,
    ‖F.L k i * (F.D k:ℂ)‖ < 2^64 ∧
    ‖LDL.roundC 64 (F.L k i * (F.D k:ℂ))‖ * ‖F.L k j‖ < 2^64 ∧
    ‖changeAt F k i j‖ < 2^64
  sums : ∀ i j, j ≤ i → ∀ S : Finset (Fin n), Cell i j (A i j - ∑ k ∈ S, changeAt F k i j)

theorem budget {A : LDL.Mat n} {F : LDL.Factors n} (h : PivotRange A F) : Budget A F := by
  refine ⟨fun k => lt_of_lt_of_le (by norm_num) (h.pivots k).1,
    fun k i => (h.divide k i).trans_lt (by norm_num),?_,?_⟩
  · intro k i j
    obtain ⟨ha,_,hb,hc⟩ := (h.updates i j).1 k
    exact ⟨ha,hb,hc⟩
  · intro i j _ S
    have hx := (h.updates i j).2 S
    unfold Cell
    split
    · exact (Complex.abs_re_le_norm _).trans_lt hx
    exact hx

def liftSet (S : Finset (Fin n)) :=
  insert (0 : Fin (n+1)) (S.map ⟨Fin.succ,Fin.succ_injective n⟩)

theorem lift_sum (F : LDL.Factors n) (l : LDL.Vec (n+1)) (u : ℝ)
    (i j : Fin n) (S : Finset (Fin n)) :
    (∑ k ∈ liftSet S, changeAt (LDL.prepend l u F) k i.succ j.succ) =
      LDL.update 64 u (l i.succ) (l j.succ) + ∑ k ∈ S, changeAt F k i j := by
  unfold liftSet
  rw [Finset.sum_insert (by simp),Finset.sum_map]
  simp [changeAt,LDL.prepend]

theorem budget_step {A : LDL.Mat (n+1)} (h : Budget A (LDL.factor 64 A)) :
    Budget (LDL.trailing 64 A) (LDL.factor 64 (LDL.trailing 64 A)) := by
  rw [LDL.factor] at h
  constructor
  · intro k
    simpa [LDL.prepend] using h.pivots k.succ
  · intro k i
    simpa [LDL.prepend] using h.column k.succ i.succ
  · intro k i j
    simpa [LDL.prepend,changeAt] using h.products k.succ i.succ j.succ
  · intro i j hj S
    have ht := h.sums i.succ j.succ (Fin.succ_le_succ_iff.mpr hj) (liftSet S)
    rw [lift_sum,← sub_sub] at ht
    rcases hj.eq_or_lt with e|e
    · subst j
      simpa [Cell,LDL.trailing,LDL.mirror] using ht
    · simpa [Cell,LDL.trailing,LDL.mirror,e,e.ne'] using ht

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
