import PE.ExpLUT.Practical.IR.ApplyGrid

/-! Direct white embedding, slot inversion and publication of the real center words. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


/-- The input is a signed coefficient on the 48-bit fractional grid.
The coefficient index varies fastest in every polynomial. -/
def seed (z : Int) := checked (z*2^16) false

def whiteAt (r : Matrix) (n : Nat) (z : Nat → Int) (i j : Nat) :=
  accumulate (fun l => scale .times (r (((2*j+1)*l)%(2*n))) (seed (z (i*n+l)))) n

def whites (r : Matrix) (m n : Nat) (z : Nat → Int) :=
  tabulate (fun _ => true) (fun a => whiteAt r n z (a/n) (a%n)) (fun _ => czero) (m*n)

theorem white_at {m n i j : Nat} (hi : i < m) (hj : j < n) (r : Matrix) (z : Nat → Int) :
    value (whites r m n z) (lane n j i) = value (whiteAt r n z i j) := by
  have lim := Nat.mul_le_mul_right n hi
  rw [Nat.succ_mul] at lim
  rw [whites,tabulate_value,lane,ite_eq_left ⟨by omega,rfl⟩,Nat.mul_comm i n,
    Nat.mul_add_div (by omega : n > 0),Nat.mul_add_mod,Nat.div_eq_of_lt hj,
    Nat.mod_eq_of_lt hj,Nat.add_zero]

def inverseSum (r : Matrix) (n : Nat) (x : Matrix) (i k : Nat) :=
  accumulate (fun j => product (r (((2*j+1)*k)%(2*n))).conj (x (lane n j i))) n

def invert (r : Matrix) (n : Nat) (x : Matrix) (i k : Nat) :=
  seq (inverseSum r n x i k) fun v =>
    .call .divide v.re (Q.integer n) .ret

abbrev Centers := Nat → Q

/-- A failed input of the scalar rounding operation cannot supply a
center. Here we collect all centers before rounding. -/
def collectCenters (atIndex : Nat → Program Q) : Nat → Program (Option Centers)
  | 0 => .ret (some fun _ => zero)
  | k+1 => seq (collectCenters atIndex k) fun
    | none => .ret none
    | some cs => seq (atIndex k) fun q =>
      .ret (if q.bad then none else some fun i => if i = k then q else cs i)

theorem collect_success (f : Nat → Program Q) (n : Nat) :
    (value (collectCenters f n)).isSome ↔ ∀ i < n, (value (f i)).bad = false := by
  induction n with
  | zero => simp [collectCenters,value]
  | succ k ih =>
    rw [collectCenters,value_seq]
    have e : (∀ i < k+1, (value (f i)).bad = false) ↔
        (∀ i < k, (value (f i)).bad = false) ∧ (value (f k)).bad = false := by
      constructor
      · exact fun h => ⟨fun i hi => h i (by omega),h k (by omega)⟩
      intro h i hi
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
      · exact h.1 i lt
      subst i
      exact h.2
    rw [e,← ih]
    cases value (collectCenters f k) with
    | none => simp [value]
    | some cs =>
      simp only [value_seq,value]
      cases (value (f k)).bad <;> simp

theorem collect_at {f : Nat → Program Q} {n i : Nat} {cs : Centers}
    (got : value (collectCenters f n) = some cs) (hi : i < n) :
    cs i = value (f i) := by
  induction n generalizing cs with
  | zero => omega
  | succ k ih =>
    rw [collectCenters,value_seq] at got
    cases h : value (collectCenters f k) with
    | none => rw [h,value] at got; contradiction
    | some w =>
      rw [h,value_seq,value] at got
      split at got
      · contradiction
      replace got := Option.some.inj got
      subst cs
      dsimp only
      split
      · subst i; rfl
      exact ih h (by omega)

end ExpLUT.LDL
