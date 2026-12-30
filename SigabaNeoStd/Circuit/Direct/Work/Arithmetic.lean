import SigabaNeoStd.Circuit.Direct.Work

/-! Physical gate counts of shared Boolean and word circuits. -/

namespace SigabaNeo.Circuit.Direct.Block

theorem via_work (r : Route) (a : Block) : (via r a).work = a.work := Nat.zero_add _

theorem bind_work (n : Nat) (a b : Block) : (bind n a b).work = a.work + b.work := rfl

theorem inv_work (a : Block) : (inv a).work = a.work + 1 := rfl

theorem band_work (a b : Block) : (band a b).work = a.work + b.work + 2 := rfl

theorem bor_work (a b : Block) : (bor a b).work = a.work + b.work + 3 := by
  change (a.work + 1 + (b.work + 1)) + 1 = _
  omega

theorem choose_work (s a b : Block) :
    (choose s a b).work = s.work * 2 + a.work + b.work + 4 := by
  change (s.work + a.work + 1 + (s.work + 1 + b.work + 1)) + 1 = _
  omega

theorem mux_work (w : ℕ) : (mux w).work = w * 4 := rfl

theorem all_work (n : ℕ) : (all n).work = n * 2 := Nat.zero_add _

theorem eq_work (n : ℕ) : (eq n).work = n * 7 := by
  change n * 5 + (0 + n * 2) = _
  omega

theorem lt_work (n : ℕ) : (lt n).work = 10 * n + 1 := by
  rw [lt, seq_work, sub_work]
  rfl

theorem correct_work (w : ℕ) : (correct w).work = 14 * w := by
  rw [correct, bind_work, sub_work, via_work, mux_work]
  omega

theorem rem_work (n w : ℕ) : (rem n w).work = n * (14 * (w + 1)) := by
  rw [rem, fold_work, constant_work, via_work, correct_work, Nat.zero_add]

theorem shiftRight_work (n w : ℕ) : (shiftRight n w).work = w * (n * 4) := by
  induction w with
  | zero => rw [shiftRight, wire_work, zero_mul]
  | succ _ ih => rw [shiftRight, bind_work, ih, via_work, mux_work, Nat.succ_mul]

theorem isValue_work {w i : ℕ} (hi : i < 2 ^ w) : (isValue w i).work = w * 7 := by
  rw [isValue, ite_eq_right (not_le.mpr hi), binary_work, eq_work, constant_work, wire_work,
    Nat.zero_add]

theorem before_value_work {w i : ℕ} (hi : i < 2 ^ w) : (before w i).work = 10 * w + 1 := by
  rw [before, ite_eq_right (not_le.mpr hi), binary_work, lt_work, constant_work, wire_work,
    Nat.zero_add]

end SigabaNeo.Circuit.Direct.Block
