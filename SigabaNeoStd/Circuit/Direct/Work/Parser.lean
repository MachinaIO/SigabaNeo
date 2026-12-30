import SigabaNeoStd.Circuit.Direct.Work.Arithmetic
import SigabaNeoStd.Circuit.Direct.Parser

/-! Counts for field and table validation when the length bus covers every input. -/

namespace SigabaNeo.Circuit.Direct

namespace Cost
variable {α : Type} [Add α] [Mul α] [∀ n : ℕ, OfNat α n]

def field (n v m : α) (exact : Bool) :=
  n * (54*v + 14) + (19*v + 10) + (if exact then 7*v else 10*v + 2) + m * (10*v + 5)

def table (n v a r layers : α) :=
  n * (10*v + 3) + (21*v + 3) + layers*r * (a * (14*(a+1))) + (layers*r*a + r)*7

end Cost

namespace Block

private theorem padded_max {n v : ℕ} (hv : 0 < v) (hn : n < 2^v) :
    max v (n.log2+1) = v := by
  apply max_eq_left
  by_cases hz : n = 0
  · subst n
    exact hv
  · exact (Nat.log2_lt hz).mpr hn

theorem padded_work {n v : ℕ} (hv : 0 < v) (hn : n < 2^v) :
    (padded n v).work = n * (10*v + 3) := by
  simp only [padded, padded_max hv hn, via_work, pad, batch_work, band_work, wire_work,
    seq_work, lt_work, Nat.zero_add]

theorem fieldStep_work {w j : ℕ} (hj : 0 < j) (h : j < 2^w) :
    (fieldStep w j).work = 50*w + 14 := by
  have hw : 0 < w := by
    by_contra! h0
    obtain rfl : w = 0 := by omega
    simp at h
    omega
  simp only [fieldStep, fieldAdvance, ite_eq_right hj.ne', bind_work, seq_work, pair_work, wire_work,
    constant_work, binary_work, lt_work, inv_work, band_work, choose_work, mux_work,
    add_work, ite_eq_right hw.ne', isValue_work h, isValue_work (show j-1 < 2^w by omega)]
  omega

theorem fieldOutput_work (n : ℕ) {v m : ℕ} (flag : ℕ) (hv : 0 < v) (hm : m+1 < 2^v) :
    (fieldOutput n v v m flag).work =
      2 + (if flag = 1 then 7*v else 10*v + 2) + m * (10*v + 3) + (m+v+1)*2 := by
  have h : m < 2^v := by omega
  simp only [fieldOutput, ite_eq_right (show ¬ m ≥ 2^v-1 by omega), seq_work, pair_work, band_work,
    wire_work, via_work, padded_work hv h, mask_work, constant_work]
  split <;> simp only [isValue_work h, inv_work, before_value_work h] <;> ring

theorem field_work {n v count j m : ℕ} (flag : ℕ) (hj : 0 < j) (hjc : j < count)
    (hn : count ≤ n) (hm : m+1 ≤ n) (h : n < 2^v) :
    (field n v count j m flag).work = Cost.field n v m (decide (flag = 1)) := by
  have hv : 0 < v := by
    by_contra! h0
    obtain rfl : v = 0 := by omega
    simp at h
    omega
  have hc : count < 2^v := hn.trans_lt h
  simp only [field, ite_eq_right (show ¬(j ≥ count ∨ count > n) by omega), padded_max hv h,
    bind_work, fieldScan, fold_work, constant_work, fieldStep_work hj (hjc.trans hc),
    fieldParse, seq_work, pair_work, band_work, inv_work, bor_work, wire_work, isValue_work hc,
    binary_work, sub_work, shiftRight_work, fieldOutput_work n flag hv (hm.trans_lt h),
    Cost.field, decide_eq_true_eq]
  ring

theorem table_work {s b t n v : ℕ} (hs : 0 < s) (ht : 0 < t)
    (ha : (s*256-1).log2 + 1 = b) (hl : (t-1)*2^b*b+2^b ≤ n) (h : n+1 < 2^v) :
    (table s b t n v).work = Cost.table n v b (2^b) (t-1) := by
  have hv : 0 < v := by
    by_contra! h0
    obtain rfl : v = 0 := by omega
    simp at h
  have hn : n < 2^v := by omega
  simp only [table, ite_eq_right (show ¬(s = 0 ∨ t = 0) by omega), ha, tableInput,
    padded_work hv hn, limit, ite_eq_right (show ¬n ≥ 2^v-1 by omega), before_value_work hn,
    tableCanonical, reduceBy, rem_work, tableCheck, ite_eq_right (not_lt.mpr hl),
    isValue_work (hl.trans_lt hn), via_work, eq_work, tableEntries, seq_work, bind_work,
    pair_work, batch_work, wires_work, wire_work, constant_work, mux_work, band_work, Cost.table]
  ring

end Block
end SigabaNeo.Circuit.Direct
