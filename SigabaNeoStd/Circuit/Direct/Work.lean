import SigabaNeo.Trusted.Circuit.Plan
import SigabaNeoStd.Circuit.Direct.Words

/-! Cost identities for composition of physical NAND schedules. -/

namespace SigabaNeo.Circuit.Direct

theorem Plan.seq_work (x y : Plan) : (x.seq y).work = x.work + y.work := rfl

namespace Block

theorem seq_work (x y : Block) : (x.seq y).work = x.work + y.work := rfl
theorem pair_work (n : ℕ) (x y : Block) : (pair n x y).work = x.work + y.work := rfl
theorem wires_work (r : Route) : (wires r).work = 0 := rfl
theorem wire_work (n : ℕ) : (wire n).work = 0 := rfl
theorem constant_work (n : ℕ) : (constant n).work = 0 := rfl
theorem mask_work (w : ℕ) : (mask w).work = w * 2 := rfl

theorem batch_work (n w : ℕ) (f : ℕ → Route) (x : Block) :
    (batch n w f x).work = n * x.work := rfl

theorem fold_work (n w : ℕ) (init : Block) (f : ℕ → Route) (x : Block) :
    (fold n w init f x).work = init.work + n * x.work := rfl

theorem binary_work (w : ℕ) (op a b : Block) :
    (binary w op a b).work = a.work + b.work + op.work := rfl

theorem mul_work (w out : ℕ) : (mul w out).work = w * (out * 2 + (add out).work) := by
  simp only [mul, fold_work, constant_work, seq_work, pair_work, wire_work, mask_work, Nat.zero_add]

theorem dot_work (n w : ℕ) : (dot n w).work =
    n * (w * (w * 2 + (add w).work) + (add w).work) := by
  simp only [dot, fold_work, constant_work, binary_work, seq_work, wire_work, mul_work, Nat.zero_add]

theorem bitDot_work (n w : ℕ) : (bitDot n w).work = n * (w * 2 + (add w).work) := by
  simp only [bitDot, fold_work, constant_work, binary_work, seq_work, wire_work, mask_work,
    Nat.zero_add]

end Block
end SigabaNeo.Circuit.Direct
