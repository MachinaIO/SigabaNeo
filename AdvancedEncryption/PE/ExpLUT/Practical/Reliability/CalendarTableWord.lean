import PE.ExpLUT.Practical.Reliability.CalendarTwo

/-! The fixed-point initializer and the pair-of-UInt64 lookup read the same table, including its full prefix array. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Checked
open BlockSampler.IntegerTable FastWords

variable {x s : Q} {A : Parameters}

/-- The guard established before the fixed-point call supplies the
preconditions used by the binary search and rejection code. -/
theorem sized (h : SafeTable x s A) : Lookup.Sized A := by
  have e := h.high
  refine ⟨?_,h.low,?_⟩
  · exact h.bound.trans_le (by decide)
  · rw [Nat.div_lt_iff_lt_mul (by decide : 0 < unit)]
    exact e

theorem count (h : SafeTable x s A) :
    Lookup.blockWidth A = some (UInt64.ofNat (stepSize s)) ∧
    (Lookup.physicalCount A (UInt64.ofNat (stepSize s))).toNat = binCount s := by
  rw [h.shape.1,h.shape.2.1,Lookup.width_eq A (sized h),Lookup.count_eq A (sized h)]
  exact ⟨rfl,rfl⟩

theorem prefix_words (h : SafeTable x s A) (k : ℕ) (hk : k ≤ binCount s) :
    (Lookup.generate A (UInt64.ofNat (stepSize s)) k).value =
      (totals x s A.factors k).val := by
  have cap (n : ℕ) (hn : n ≤ Lookup.count A) :
      (Lookup.scan A n).value = ∑ i ∈ Finset.range n, bin A i := by
    rw [(Lookup.exact_prefix A h.valid n hn).1]
    induction n with
    | zero => rw [Nat.cast_zero,Lookup.cumulative_zero,Finset.sum_range_zero]
    | succ n ih =>
      have h' := Nat.le_of_succ_le hn
      rw [Nat.cast_succ,Lookup.step A h.valid n h',ih h',Finset.sum_range_succ]
  rw [h.totals_eq hk,h.shape.1]
  rw [h.shape.2.1] at hk
  rw [Lookup.generate_eq A (sized h) hk]
  exact cap k hk

theorem no_fault (h : SafeTable x s A) (l : List Packet) (j : ℕ) :
    (Lookup.probe A l j).isSome := by
  rw [Lookup.probe,Lookup.attempt_eq A (sized h) h.valid]
  rfl

theorem reached (h : SafeTable x s A) {l : List Packet} {j : ℕ}
    (hj : j+384 ≤ l.length) {v : ℤ} (hv : Lookup.read A l j 128 = some v) :
    some v ∈ (BlockSampler.draw (table A h.valid)).support := by
  have hq := Window.support (table A h.valid) l j hj
  rw [← Window.scalar A (sized h) h.valid l j hj,hv] at hq
  exact hq

#print axioms count
#print axioms prefix_words
#print axioms no_fault
end Checked

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
