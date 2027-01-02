import SigabaNeoStd.Circuit.Words

/-! Static bit routing and unsigned borrow for the standard NAND nets. -/
namespace SigabaNeo.Fixed.Net

variable {A : WireTy} {m n : Nat}

/-- Unroll a public vector of bit wires, with no run-time indexing. -/
def assemble (f : Nat → Net A .bit) : (n : Nat) → Net A (.vec n)
  | 0 => .seq (.seq (.lit false) .word) (.resize 0)
  | n+1 => .seq (.pair (f n) (assemble f n)) .cons

theorem assemble_get (f : Nat → Net A .bit) (a : A.Value) (n i : Nat) (hi : i < n) :
    ((assemble f n).eval a).getLsbD i = (f i).eval a := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [assemble, eval, BitVec.getLsbD_cons]
    by_cases h : i = n
    · simp [h]
    · simp [h, ih (by omega)]

theorem assemble_free (f : Nat → Net A .bit) (h : ∀ i, (f i).schedule.count = 0)
    (n : Nat) : (assemble f n).schedule.count = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (f n).schedule.count + (assemble f n).schedule.count + 0 = 0
    rw [h,ih]

def literal (x : BitVec n) : Net A (.vec n) :=
  if x = 0 then .seq (.seq (.lit false) .word) (.resize n)
  else assemble (fun i => .lit (x.getLsbD i)) n

theorem literal_spec (x : BitVec n) (a : A.Value) : (literal x).eval a = x := by
  unfold literal
  split
  · subst x
    apply BitVec.eq_of_toNat_eq
    rw [eval,eval,eval,eval,eval,BitVec.toNat_setWidth,BitVec.toNat_ofBool]
    simp
  · apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [assemble_get _ _ _ _ hi, eval]

theorem literal_work (x : BitVec n) : (literal (A:=A) x).schedule.count = 0 := by
  unfold literal
  split
  · rfl
  · exact assemble_free _ (fun _ => rfl) _

/-- A zero offset is just a connection to low pins, including zero extension. -/
def extract (n off len : Nat) : Net (.vec n) (.vec len) :=
  if off = 0 then .resize len else assemble (fun i => .get (off + i)) len

theorem extract_spec (x : BitVec n) (off len : Nat) :
    (extract n off len).eval x = x.extractLsb' off len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  unfold extract
  split
  · subst off
    rw [eval,BitVec.getLsbD_setWidth,BitVec.getLsbD_extractLsb',Nat.zero_add]
  · rw [assemble_get _ _ _ _ hi, eval, BitVec.getLsbD_extractLsb',
      decide_eq_true hi, Bool.true_and]

theorem extract_work (n off len : Nat) : (extract n off len).schedule.count = 0 := by
  unfold extract
  split
  · rfl
  · exact assemble_free _ (fun _ => rfl) _

theorem mux_work (n : Nat) : (mux n).schedule.count = 4*n := by
  change min 1 n * 4 + (n-1) * 4 + 0 = 4*n
  omega

/-- Connect the low word once, then attach each high pin once. Keeping the
low word whole makes repeated concatenation linear in the new wiring. -/
private def extendHigh (m n : Nat) : (k : Nat) →
    Net (.pair (.vec m) (.vec n)) (.vec (n+k))
  | 0 => .snd
  | k+1 => .seq (.pair (.seq .fst (.get k)) (extendHigh m n k)) .cons

private theorem extendHigh_get (x : BitVec m) (y : BitVec n) (k i : Nat) (h : i < n+k) :
    ((extendHigh m n k).eval (x,y)).getLsbD i =
      if i < n then y.getLsbD i else x.getLsbD (i-n) := by
  induction k with
  | zero => rw [ite_eq_left (by omega : i < n)]; rfl
  | succ k ih =>
    simp only [extendHigh,eval,BitVec.getLsbD_cons]
    by_cases e : i = n+k
    · rw [ite_eq_left e,ite_eq_right (by omega : ¬ i < n),show i-n = k by omega]
    · rw [ite_eq_right e,ih (by omega)]

def append (m n : Nat) : Net (.pair (.vec m) (.vec n)) (.vec (m+n)) :=
  .seq (extendHigh m n m) (.resize (m+n))

theorem append_spec (x : BitVec m) (y : BitVec n) :
    (append m n).eval (x, y) = x ++ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [append,eval,eval,BitVec.getLsbD_setWidth,decide_eq_true hi,Bool.true_and,
    extendHigh_get _ _ _ _ (by omega),BitVec.getLsbD_append]

theorem append_work (m n : Nat) : (append m n).schedule.count = 0 := by
  suffices ∀ k, (extendHigh m n k).schedule.count = 0 from this m
  intro k
  induction k with
  | zero => rfl
  | succ k ih =>
    change 0 + (extendHigh m n k).schedule.count + 0 = 0
    rw [ih]

/-- Compare the two words by the high bit of an extra-wide difference. -/
def ult (n : Nat) : Net (Binary n) .bit := .seq (sub n) (.get n)

theorem ult_spec (x y : BitVec n) :
    (ult n).eval (x, y) = decide (x.toNat < y.toNat) := by
  rw [ult, eval, eval, sub_spec]
  rw [show ∀ z : BitVec (n+1), z.getLsbD n = z.msb from fun z => (BitVec.msb_eq_getLsbD_last z).symm]
  apply Bool.eq_iff_iff.mpr
  have hp : (2 : Int) ^ n = ↑((2 : Nat) ^ n) := by rw [Int.natCast_pow]; rfl
  rw [decide_eq_true_eq, BitVec.msb_eq_true_iff_two_mul_ge, ge_iff_le, ← BitVec.toInt_neg_iff, BitVec.toInt_ofInt_eq_self (Nat.succ_pos n)]
  all_goals have := x.isLt; have := y.isLt; try rw [Nat.succ_sub_one, hp]
  all_goals omega

def bitAnd (n : Nat) : Net (Binary n) (.vec n) :=
  assemble (fun i => .seq (.pair (.seq .fst (.get i)) (.seq .snd (.get i))) band) n

theorem bitAnd_spec (x y : BitVec n) : (bitAnd n).eval (x,y) = x &&& y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [bitAnd, assemble_get _ _ _ _ hi, BitVec.getLsbD_and]
  simp [eval, band, inv]

end SigabaNeo.Fixed.Net
