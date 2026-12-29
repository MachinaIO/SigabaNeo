import SigabaNeoStd.Circuit.Run

/-! # Evaluation of the size expressions used to calculate circuit costs -/

namespace SigabaNeo.Circuit

theorem size_beq_const (a : Size) (k : ℕ) (h : (a == Size.const k) = true) : a = .const k := by
  cases a with
  | const n =>
    have : (Size.const n == Size.const k) = (n == k) := rfl
    rw [this] at h; simp at h; rw [h]
  | _ => exact absurd h (by intro h; cases h)

@[simp] theorem eval_plus (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.plus a b).eval κ env = a.eval κ env + b.eval κ env := by
  unfold Size.plus
  split
  · rename_i h; rw [size_beq_const a 0 h]; simp [Size.eval]
  · split
    · rename_i _ h; rw [size_beq_const b 0 h]; simp [Size.eval]
    · rfl

@[simp] theorem eval_times (κ : ℕ) (env : String → ℕ) (a b : Size) :
    (Size.times a b).eval κ env = a.eval κ env * b.eval κ env := by
  unfold Size.times
  split
  · rename_i h
    rcases Bool.or_eq_true_iff.mp h with h | h
    · rw [size_beq_const a 0 h]; simp [Size.eval]
    · rw [size_beq_const b 0 h]; simp [Size.eval]
  · split
    · rename_i _ h; rw [size_beq_const a 1 h]; simp [Size.eval]
    · split
      · rename_i _ _ h; rw [size_beq_const b 1 h]; simp [Size.eval]
      · rfl

theorem eval_foldl_plus (κ : ℕ) (env : String → ℕ) :
    ∀ (l : List Size) (a : Size),
      (l.foldl Size.plus a).eval κ env = a.eval κ env + (l.map (·.eval κ env)).sum
  | [], a => by simp
  | x :: l, a => by
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [eval_foldl_plus κ env l, eval_plus]; omega

@[simp] theorem eval_sum (κ : ℕ) (env : String → ℕ) (l : List Size) :
    (Size.sum l).eval κ env = (l.map (·.eval κ env)).sum := by
  simp [Size.sum, eval_foldl_plus, Size.eval]

@[simp] theorem eval_zero' (κ : ℕ) (env : String → ℕ) : (0 : Size).eval κ env = 0 := rfl
@[simp] theorem eval_one' (κ : ℕ) (env : String → ℕ) : (1 : Size).eval κ env = 1 := rfl

end SigabaNeo.Circuit
