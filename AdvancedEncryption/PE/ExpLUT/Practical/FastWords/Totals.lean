import PE.ExpLUT.Practical.FastWords.Bins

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

open BlockSampler BlockSampler.IntegerTable

variable {x s : Q} {A : Parameters}

def totals (x s : Q) (f : Factors) : ℕ → Mag
  | 0 => zeroPair
  | k+1 => (FixedPoint.Limbs.add (totals x s f k) ⟨envelope x s f k,0⟩).1

theorem totals_exact (x s : Q) (f : Factors) (hk : k ≤ 192) :
    (totals x s f k).val = ∑ i ∈ Finset.range k, (envelope x s f i).val ∧
    (totals x s f k).val ≤ k*R := by
  induction k with
  | zero => simp [totals,zeroPair,FixedPoint.Limbs.Pair.val]
  | succ k ih =>
    obtain ⟨he,ht⟩ := ih (by omega)
    have h₀ := FixedPoint.Limbs.add_spec (totals x s f k) ⟨envelope x s f k,0⟩
    have h₁ := (envelope x s f k).isLt
    rw [show (⟨envelope x s f k,0⟩:Mag).val = (envelope x s f k).val by
      simp [FixedPoint.Limbs.Pair.val]] at h₀
    rw [totals,Finset.sum_range_succ,← he]
    unfold R FixedPoint.Limbs.radix at *
    omega

theorem SafeTable.totals_eq (h : SafeTable x s A) (hk : k ≤ binCount s) :
    (totals x s A.factors k).val = ∑ i ∈ Finset.range k, bin A i := by
  rw [(totals_exact x s A.factors (hk.trans h.shape.2.2.1)).1]
  exact Finset.sum_congr rfl fun _ hi => h.envelope_eq ((Finset.mem_range.mp hi).trans_le hk)

theorem SafeTable.nonempty (h : SafeTable x s A) :
    0 < (totals x s A.factors (binCount s)).val := by
  rw [h.totals_eq le_rfl]
  have he := h.valid
  unfold Valid at he
  have e : (∑ i ∈ Finset.range (binCount s+1), bin A i) =
      ∑ i ∈ Finset.Icc ((IntegerTable.half A:ℤ)-IntegerTable.half A)
        ((IntegerTable.half A:ℤ)+IntegerTable.half A), bin A i := by
    have hc := h.shape.2.1
    apply Finset.sum_bij (fun (i : ℕ) _ => (i:ℤ))
    · intro i hi
      rw [Finset.mem_range] at hi
      rw [Finset.mem_Icc]
      omega
    · intro i _ j _ eq
      omega
    · intro j hj
      rw [Finset.mem_Icc] at hj
      exact ⟨j.toNat,Finset.mem_range.mpr (by omega),by omega⟩
    · intros;rfl
  have hz : bin A (binCount s) = 0 := by simp [IntegerTable.bin,h.shape.2.1]
  rw [← e,Finset.sum_range_succ,hz,add_zero] at he
  exact he

def initPass (x s : Q) (f : Factors) :=
  guards x s ∧ binCount s ≤ 192 ∧ 0 < (totals x s f (binCount s)).val

theorem SafeTable.success (h : SafeTable x s A) : initPass x s A.factors :=
  ⟨h.guards_ok,h.shape.2.2.1,h.nonempty⟩

theorem SafeTable.all_offsets (h : SafeTable x s A) (hk : k < binCount s)
    {i : ℕ} (hi : i < stepSize s) :
    let o := offsetOf s k + i
    let t := distance x s (sideOf k) o
    o < 2^60 ∧ ¬t.bad ∧ (t.mag.hi.val < 10 → ¬(squareHalf t).bad) ∧
    (mass t A.factors).val = weight A (candidate x (sideOf k) o) := by
  have ho := h.offset_bound hk hi
  exact ⟨ho,(h.internal _ ho).1,(h.internal _ ho).2,h.mass_ok _ ho⟩

end
end AdvancedEncryption.ExpLUT.Practical.FastWords
