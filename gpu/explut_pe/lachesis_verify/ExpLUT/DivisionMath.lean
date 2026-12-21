import ExpLUT.Signed

namespace ExpLUT
set_option maxHeartbeats 3000000

/-- Pair magnitudes and the sticky error before an iteration of Q::operator/. -/
structure QDivState where
  rem : Nat
  out : Nat
  err : Bool

/-- The carry from the remainder is tested separately from the wrapped
    comparison. The conditional subtraction also wraps at 128 bits. -/
def divStep (y bit : Nat) (s : QDivState) : QDivState :=
  let r := (2*s.rem + bit) % (B*B)
  let take := B*B ≤ 2*s.rem ∨ y ≤ r
  ⟨if take then (r + B*B - y) % (B*B) else r,
    (2*s.out + (if take then 1 else 0)) % (B*B),
    s.err || decide (B*B ≤ 2*s.out)⟩

theorem div_step_bounds (y bit : Nat) (s : QDivState) :
    (divStep y bit s).rem < B*B ∧ (divStep y bit s).out < B*B := by
  simp only [divStep]
  split <;> constructor <;> exact Nat.mod_lt _ (by decide)

def divRun (x y : Nat) : Nat → QDivState → QDivState
  | 0, s => s
  | i+1, s => divRun x y i (divStep y (x / 2^i % 2) s)

def divStores (p : Nat) (n m : Bool) (s : QDivState) : List Access :=
  qStores p (s.out/B) (s.out%B) ((n ^^ m) && decide (s.out ≠ 0)).toNat s.err.toNat

private theorem bit_of_word (x j : Nat) (hj : j < 64) :
    x % B / 2^j % 2 = x / 2^j % 2 := by
  have h : 2^j * 2 ∣ B := by
    rw [← pow_succ]
    exact pow_dvd_pow _ hj
  rw [← Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ h, Nat.mod_mul_right_div_self]

/-- The numerator consists of the high limb, low limb and 64 zero bits. -/
theorem div_input_bit (a b i : Nat) (ha : a < B) (hb : b < B) (hi : i < 192) :
    (if 128 ≤ i then a else if 64 ≤ i then b else 0) / 2^(i%64) % 2 =
      (mag a b * B) / 2^i % 2 := by
  have h := bit_of_word (mag a b * B / 2^(i/64*64)) (i%64) (by omega)
  rw [Nat.div_div_eq_div_mul, ← pow_add, show i / 64 * 64 + i % 64 = i by omega] at h
  rw [← h]
  congr 3
  split_ifs
  · rw [show i/64 = 2 by omega]
    unfold mag B at *
    omega
  · rw [show i/64 = 1 by omega]
    unfold mag B at *
    omega
  · rw [show i/64 = 0 by omega]
    unfold mag B
    omega

/-- State after consuming k bits whose value is z. With zero divisor every
    quotient bit is one and the remainder shifts in the input without change. -/
def divPrefix (y z k : Nat) (bad : Bool) : QDivState :=
  if y = 0 then ⟨z % (B*B), (2^k - 1) % (B*B), true⟩
  else ⟨z % y, (z / y) % (B*B), bad || decide (B*B ≤ z/y)⟩

private theorem div_chunk {z y b : Nat} (hy : 0 < y) (hb : b < 2) :
    (2*z+b)/y = 2*(z/y) + (if y ≤ 2*(z%y)+b then 1 else 0) ∧
    (2*z+b)%y = if y ≤ 2*(z%y)+b then 2*(z%y)+b-y else 2*(z%y)+b := by
  have h := Nat.div_add_mod z y
  have ht := Nat.mod_lt z hy
  have a : 2*z+b = 2*(z%y)+b + y*(2*(z/y)) := by
    linarith only [h]
  rw [a, Nat.add_mul_div_left _ _ hy, Nat.add_mul_mod_self_left]
  split
  · rw [Nat.mod_eq_sub_mod (by omega : y ≤ 2*(z%y)+b), Nat.mod_eq_of_lt (by omega : 2*(z%y)+b-y < y),
      Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)]
    omega
  · rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    omega

private theorem shift_wrap (x b : Nat) :
    (2 * (x % (B*B)) + b) % (B*B) = (2*x+b) % (B*B) :=
  ((Nat.mod_modEq x (B*B)).mul_left 2).add_right b

/-- One iteration preserves exact quotient, remainder and accumulated overflow. -/
theorem div_step_prefix {y b : Nat} (hy : y < B*B) (hb : b < 2) (z k : Nat) (bad : Bool) :
    divStep y b (divPrefix y z k bad) = divPrefix y (2*z+b) (k+1) bad := by
  by_cases hz : y = 0
  · subst y
    have hk : 0 < 2^k := Nat.two_pow_pos _
    simp only [divStep, divPrefix, ite_true, Nat.zero_le, or_true, Nat.sub_zero,
      Nat.add_mod_right, Nat.mod_mod, Bool.true_or, shift_wrap]
    rw [pow_succ, show 2*(2^k-1)+1 = 2^k*2-1 by omega]
  have hp : 0 < y := Nat.pos_of_ne_zero hz
  have h := Nat.mod_lt z hp
  have take : (B*B ≤ 2*(z%y) ∨ y ≤ (2*(z%y)+b)%(B*B)) ↔ y ≤ 2*(z%y)+b := by
    unfold B at *
    omega
  obtain ⟨hq,hr⟩ := div_chunk (z := z) hp hb
  simp only [divPrefix, hz, ite_false, divStep, take, hq, hr, shift_wrap]
  congr 1
  · unfold B at *
    split <;> omega
  · apply Bool.eq_iff_iff.mpr
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    unfold B at *
    cases bad <;> simp
    split <;> omega

theorem div_run_prefix (x y i k : Nat) (bad : Bool) (hy : y < B*B) :
    divRun x y i (divPrefix y (x / 2^i) k bad) = divPrefix y x (k+i) bad := by
  induction i generalizing k with
  | zero => simp [divRun]
  | succ i ih =>
    rw [divRun, div_step_prefix hy (Nat.mod_lt _ (by decide : 0 < 2)), pow_succ,
      ← Nat.div_div_eq_div_mul, Nat.div_add_mod, ih, show k+1+i = k+i.succ by omega]

/-- Full restoring division, including the zero-divisor path. -/
theorem div_run_192 (x y : Nat) (bad : Bool) (hx : x < B*B) (hy : y < B*B) :
    divRun (x*B) y 192 ⟨0,0,bad || decide (y = 0)⟩ = divPrefix y (x*B) 192 bad := by
  have hz : x*B / 2^192 = 0 := Nat.div_eq_of_lt (by unfold B at *; omega)
  have init : divPrefix y (x*B / 2^192) 0 bad = ⟨0,0,bad || decide (y = 0)⟩ := by
    rw [hz]
    by_cases h : y = 0 <;> simp [divPrefix, h, B]
  rw [← init, div_run_prefix _ _ _ _ _ hy]

private theorem output_signed (p z r : Nat) (n m bad : Bool) :
    divStores p n m ⟨r, z%(B*B),bad || decide (B*B ≤ z)⟩ =
      qOutput p (qNumerator z (n ^^ m)) bad := by
  have h : (qNumerator z (n ^^ m)).natAbs = z := by
    unfold qNumerator
    split <;> simp
  have s : ((n ^^ m) && decide (z%(B*B) ≠ 0)) =
      decide (qNumerator z (n ^^ m) < 0 ∧ z%(B*B) ≠ 0) := by
    cases n ^^ m <;> simp [qNumerator]
    unfold B
    omega
  simp only [divStores, qOutput, h, s, qStores, output, second, Nat.mod_mul_right_div_self,
    Nat.mod_mod, Nat.mod_mul_left_mod]

/-- Mathematical signed quotient for valid divisors. A zero divisor sets the
    error and produces all-one magnitude limbs with the input sign XOR. -/
theorem div_stores_192 (p x y : Nat) (n m e f : Bool) (hx : x < B*B) (hy : y < B*B) :
    divStores p n m (divRun (x*B) y 192 ⟨0,0,e || f || decide (y = 0)⟩) =
      if y = 0 then qStores p (B-1) (B-1) (n ^^ m).toNat 1
      else qOutput p ((qNumerator x n * (B : Int)).tdiv (qNumerator y m)) (e || f) := by
  rw [div_run_192 _ _ _ hx hy, divPrefix]
  split
  · change qStores p ((2^192-1)%(B*B)/B) ((2^192-1)%(B*B)%B)
      ((n ^^ m) && decide ((2^192-1)%(B*B) ≠ 0)).toNat 1 = _
    rw [decide_eq_true (by decide), Bool.and_true]
    rfl
  · rw [output_signed]
    have hs : (qNumerator x n * (B : Int)).tdiv (qNumerator y m) =
        qNumerator (x*B/y) (n ^^ m) := by
      cases n <;> cases m <;> simp [qNumerator, Int.neg_tdiv, Int.tdiv_neg] <;>
        rw [Int.tdiv_eq_ediv] <;> simp
    rw [hs]

#print axioms div_step_bounds
#print axioms div_input_bit
#print axioms div_step_prefix
#print axioms div_run_prefix
#print axioms div_run_192
#print axioms div_stores_192
end ExpLUT
