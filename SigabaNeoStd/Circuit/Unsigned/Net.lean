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

def literal (x : BitVec n) : Net A (.vec n) := assemble (fun i => .lit (x.getLsbD i)) n

theorem literal_spec (x : BitVec n) (a : A.Value) : (literal x).eval a = x := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [literal, assemble_get _ _ _ _ hi, eval]

def extract (n off len : Nat) : Net (.vec n) (.vec len) :=
  assemble (fun i => .get (off + i)) len

theorem extract_spec (x : BitVec n) (off len : Nat) :
    (extract n off len).eval x = x.extractLsb' off len := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [extract, assemble_get _ _ _ _ hi, eval, BitVec.getLsbD_extractLsb',
    decide_eq_true hi, Bool.true_and]

def append (m n : Nat) : Net (.pair (.vec m) (.vec n)) (.vec (m+n)) :=
  assemble (fun i => if i < n then .seq .snd (.get i) else .seq .fst (.get (i-n))) (m+n)

theorem append_spec (x : BitVec m) (y : BitVec n) :
    (append m n).eval (x, y) = x ++ y := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [append, assemble_get _ _ _ _ hi, BitVec.getLsbD_append]
  split <;> rfl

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
