import SigabaNeo.Trusted.Fixed.Circuit

/-! # Word operations derived from two-input NAND and static wiring -/
namespace SigabaNeo.Fixed
set_option autoImplicit false
namespace Net

abbrev Cell := Net (.pair .bit (.pair .bit .bit)) (.pair .bit .bit)

def inv : Net .bit .bit := .seq (.pair .id .id) .nand
def band : Net (.pair .bit .bit) .bit := .seq .nand inv

/-- Share the first NAND between the carry path and the two XOR branches. -/
def partialSum : Net (.pair .bit .bit) (.pair .bit .bit) :=
  .seq (.pair .nand .id)
    (.pair .fst (.seq (.pair
      (.seq (.pair .fst (.seq .snd .fst)) .nand)
      (.seq (.pair .fst (.seq .snd .snd)) .nand)) .nand))

def half : Cell :=
  .seq (.pair .fst (.seq .snd .fst))
    (.seq partialSum (.pair (.seq .fst inv) .snd))

def full : Cell :=
  .seq (.pair (.seq (.pair .fst (.seq .snd .fst)) partialSum) (.seq .snd .snd))
    (.seq (.pair (.seq .fst .fst) (.seq (.pair (.seq .fst .snd) .snd) partialSum))
      (.pair (.seq (.pair .fst (.seq .snd .fst)) .nand) (.seq .snd .snd)))

theorem half_spec (a b c : Bool) : half.eval (a,b,c) = BitVec.adcb a b false := by
  cases a <;> cases b <;> rfl

theorem full_spec (a b c : Bool) : full.eval (a,b,c) = BitVec.adcb a b c := by
  cases a <;> cases b <;> cases c <;> rfl

variable {n : Nat}

abbrev Binary (n : Nat) := WireTy.pair (.vec n) (.vec n)

def ripple (n : Nat) : Net (Binary n) (.pair .bit (.vec n)) :=
  .seq (.pair .id (.lit false)) (.scan half full)

theorem ripple_spec (x y : BitVec n) :
    (ripple n).eval (x,y) = (BitVec.carry n x y false, x + y) := by
  unfold ripple
  rw [eval, eval, eval, eval, eval]
  apply BitVec.iunfoldr_replace (fun i => BitVec.carry i x y false) (x+y) false
  · simp [BitVec.carry, Nat.mod_one]
  intro i
  have hz : BitVec.carry 0 x y false = false := by simp [BitVec.carry, Nat.mod_one]
  split
  · next h =>
      have hc : BitVec.carry i.val x y false = false := by rw [h, hz]
      rw [half_spec, BitVec.carry_succ, BitVec.getElem_add i.isLt, hc]
      rfl
  · rw [full_spec, BitVec.carry_succ, BitVec.getElem_add i.isLt]
    rfl

def add (n : Nat) : Net (Binary n) (.vec (n+1)) := .seq (ripple n) .cons

theorem add_spec (x y : BitVec n) :
    ((add n).eval (x,y)).toNat = x.toNat + y.toNat := by
  rw [add, eval, ripple_spec, eval, BitVec.toNat_cons', BitVec.carry_width,
    Nat.shiftLeft_eq, BitVec.toNat_add, Bool.toNat_false, Nat.add_zero]
  have hx := x.isLt
  have hy := y.isLt
  by_cases h : x.toNat + y.toNat ≥ 2^n
  · rw [decide_eq_true h, Bool.toNat_true, Nat.one_mul, Nat.mod_eq_sub_mod h,
      Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [decide_eq_false h, Bool.toNat_false, Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt (by omega)]

theorem add_work (w : Width) : (add w.n).schedule.count = 5 + (w.n - 1) * 9 := by
  change 0 + (min 1 w.n * 5 + (w.n - 1) * 9) + 0 = _
  rw [Nat.min_eq_left w.pos, Nat.one_mul, Nat.zero_add, Nat.add_zero]

def selectCell : Cell :=
  .pair (.seq .snd .snd)
    (.seq (.pair (.seq (.pair .fst (.seq .snd .snd)) .nand)
      (.seq (.pair (.seq .snd .fst) (.seq (.seq .snd .snd) inv)) .nand)) .nand)

theorem selectCell_spec (a b c : Bool) :
    selectCell.eval (a,b,c) = (c, if c then a else b) := by
  cases a <;> cases b <;> cases c <;> rfl

def mux (n : Nat) : Net (.pair (Binary n) .bit) (.vec n) := .seq (.scan selectCell selectCell) .snd

theorem mux_spec (x y : BitVec n) (c : Bool) :
    (mux n).eval ((x,y),c) = if c then x else y := by
  rw [mux, eval, eval, eval]
  apply BitVec.iunfoldr_replace_snd (fun _ => c) _ c rfl
  intro i
  rw [ite_self,selectCell_spec]
  cases c <;> simp

def eqCell : Cell :=
  .pair (.seq (.pair (.seq (.seq (.pair .fst (.seq .snd .fst)) partialSum)
    (.seq .snd inv)) (.seq .snd .snd)) band) (.lit false)

theorem eqCell_spec (a b c : Bool) :
    eqCell.eval (a,b,c) = (decide (a = b) && c, false) := by
  cases a <;> cases b <;> cases c <;> rfl

def equal (n : Nat) : Net (Binary n) .bit :=
  .seq (.pair .id (.lit true)) (.seq (.scan eqCell eqCell) .fst)

theorem equal_spec (x y : BitVec n) : (equal n).eval (x,y) = decide (x = y) := by
  let ok (i : Nat) := ∀ j, j < i → x.getLsbD j = y.getLsbD j
  letI : ∀ i, Decidable (ok i) := fun i => Nat.decidableBallLT i _
  rw [equal, eval, eval, eval, eval, eval, eval, eval,
    BitVec.iunfoldr_replace (fun i => decide (ok i)) 0 true]
  · have he : ok n ↔ x = y := ⟨fun h => BitVec.eq_of_getLsbD_eq h, by intro h; simp [ok,h]⟩
    simp [he]
  · simp [ok]
  · intro i
    have hs : ok (i.val+1) ↔ x.getLsbD i = y.getLsbD i ∧ ok i := by
      exact ⟨fun h => ⟨h _ (Nat.lt_succ_self _), fun j hj => h j (Nat.lt_succ_of_lt hj)⟩,
        fun ⟨a,b⟩ j hj => by rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with h|h
                             · exact b j h
                             · exact h.symm ▸ a⟩
    rw [ite_self,eqCell_spec]
    simp [hs]

def invCell : Cell := .pair (.lit false) (.seq .fst inv)

def complement (n : Nat) : Net (.vec n) (.vec n) :=
  .seq (.pair (.pair .id .id) (.lit false)) (.seq (.scan invCell invCell) .snd)

theorem complement_spec (x : BitVec n) : (complement n).eval x = ~~~x := by
  simp only [complement, eval]
  apply BitVec.iunfoldr_replace_snd (fun _ => false) _ false rfl
  intro i
  simp [invCell, inv, eval]

def subCore (n : Nat) : Net (Binary n) (.vec n) :=
  .seq (.pair (.pair .fst (.seq .snd (complement n))) (.lit true))
    (.seq (.scan full full) .snd)

theorem subCore_spec (x y : BitVec n) : (subCore n).eval (x,y) = x - y := by
  simp only [subCore, eval, complement_spec, ite_self]
  have h : full.eval = fun p => BitVec.adcb p.1 p.2.1 p.2.2 := by
    funext ⟨a,b,c⟩;exact full_spec a b c
  rw [h]
  change (BitVec.adc x (~~~y) true).2 = _
  have hone : (BitVec.ofBool true).setWidth n = 1#n := by
    apply BitVec.eq_of_toNat_eq
    simp [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  rw [BitVec.adc_spec, BitVec.sub_eq_add_neg, BitVec.neg_eq_not_add, ← BitVec.add_assoc, hone]

def widen (n m : Nat) : Net (Binary n) (Binary m) :=
  .pair (.seq .fst (.resize m)) (.seq .snd (.resize m))

def sub (n : Nat) : Net (Binary n) (.vec (n+1)) := .seq (widen n (n+1)) (subCore (n+1))

theorem sub_spec (x y : BitVec n) :
    (sub n).eval (x,y) = BitVec.ofInt (n+1) ((x.toNat : Int) - y.toNat) := by
  simp only [sub, widen, eval]
  rw [subCore_spec]
  simp only [Int.sub_eq_add_neg, BitVec.ofInt_add,
    BitVec.ofInt_neg, BitVec.ofInt_natCast, BitVec.ofNat_toNat, BitVec.sub_eq_add_neg]

def maskCell : Cell := .pair (.seq .snd .snd) (.seq (.pair .fst (.seq .snd .snd)) band)

def row (n i : Nat) : Net (Binary n) (.vec n) :=
  .seq (.pair (.pair (.seq .fst (.shl i)) .fst) (.seq .snd (.get i)))
    (.seq (.scan maskCell maskCell) .snd)

theorem row_spec (i : Nat) (x y : BitVec n) :
    (row n i).eval (x,y) = if y.getLsbD i then x <<< i else 0 := by
  simp only [row, eval]
  apply BitVec.iunfoldr_replace_snd (fun _ => y.getLsbD i) _ _ rfl
  intro j
  cases h : y.getLsbD i <;> simp [maskCell, band, inv, eval]

def rows (n : Nat) : Nat → Net (Binary n) (.vec n)
  | 0 => row n 0
  | i+1 => .seq (.pair (rows n i) (row n (i+1))) (.seq (ripple n) .snd)

theorem rows_spec (i : Nat) (x y : BitVec n) :
    (rows n i).eval (x,y) = BitVec.mulRec x y i := by
  induction i with
  | zero => rw [rows,row_spec,BitVec.mulRec_zero_eq];simp
  | succ i ih =>
    simp only [rows,eval,ih,BitVec.mulRec_succ_eq]
    rw [row_spec,ripple_spec]

def mul (n : Nat) : Net (Binary n) (.vec (n+n)) :=
  .seq (widen n (n+n)) (rows (n+n) (n-1))

theorem mul_spec (w : Width) (x y : BitVec w.n) :
    ((mul w.n).eval (x,y)).toNat = x.toNat * y.toNat := by
  have hw : w.n - 1 + 1 = w.n := by have := w.pos; omega
  simp only [mul,widen,eval]
  rw [rows_spec,BitVec.mulRec_eq_mul_signExtend_setWidth]
  rw [hw, BitVec.setWidth_setWidth_of_le y (Nat.le_add_right _ _), BitVec.setWidth_eq,
    BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (Nat.le_add_right _ _),
    BitVec.toNat_setWidth_of_le (Nat.le_add_right _ _)]
  rw [Nat.pow_add, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_lt_of_lt x.isLt y.isLt)]


theorem sub_work (n : Nat) : (sub n).schedule.count = 10 * (n+1) := by
  simp only [sub, subCore, widen, complement, schedule, Schedule.count]
  rw [show invCell.schedule.count = 1 from rfl, show full.schedule.count = 9 from rfl]
  simp only [List.length_nil]
  rw [Nat.min_eq_left (Nat.succ_pos n)]
  omega

theorem row_work (n i : Nat) : (row n i).schedule.count = 2 * n := by
  change 0 + ((min 1 n * 2 + (n-1) * 2) + 0) = _
  omega

theorem rows_work (w : Width) (i : Nat) :
    (rows w.n i).schedule.count =
      (i+1) * (2 * w.n) + i * (5 + (w.n - 1) * 9) := by
  induction i with
  | zero => simp [rows, row_work]
  | succ i ih =>
    change (rows w.n i).schedule.count + (row w.n (i+1)).schedule.count +
      (add w.n).schedule.count = _
    rw [ih, row_work, add_work, Nat.succ_mul (i+1), Nat.succ_mul i (5 + (w.n - 1) * 9)]
    omega

theorem mul_work (w : Width) :
    (mul w.n).schedule.count =
      w.n * (2 * (w.n + w.n)) + (w.n - 1) * (5 + (w.n + w.n - 1) * 9) := by
  change 0 + (rows w.twice.n (w.n - 1)).schedule.count = _
  rw [Nat.zero_add, rows_work, Nat.sub_add_cancel w.pos]
  rfl

end Net

namespace Val
variable {w : Width}

def add (x y : Val (.uint w)) : Val (.uint w.next) :=
  unsigned w.next (x.data.toNat + y.data.toNat) (by
    have hx : x.data.toNat < 2 ^ w.n := x.data.isLt
    have hy : y.data.toNat < 2 ^ w.n := y.data.isLt
    change _ < 2 ^ (w.n + 1)
    rw [Nat.pow_succ]
    omega)

def sub (x y : Val (.uint w)) : Val (.sint w.next) :=
  ⟨BitVec.ofInt (w.n + 1) ((x.data.toNat : Int) - y.data.toNat)⟩

def mul (x y : Val (.uint w)) : Val (.uint w.twice) :=
  unsigned w.twice (x.data.toNat * y.data.toNat) (by
    change _ < 2 ^ (w.n + w.n)
    rw [Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt x.data.isLt y.data.isLt)

theorem add_exact (x y : Val (.uint w)) :
    (add x y).data.toNat = x.data.toNat + y.data.toNat := rfl

theorem sub_exact (x y : Val (.uint w)) :
    (sub x y).data.toInt = (x.data.toNat : Int) - y.data.toNat := by
  have hx : x.data.toNat < 2 ^ w.n := x.data.isLt
  have hy : y.data.toNat < 2 ^ w.n := y.data.isLt
  have hp : (2 : Int) ^ w.n = ↑((2 : Nat) ^ w.n) := by rw [Int.natCast_pow]; rfl
  apply BitVec.toInt_ofInt_eq_self (Nat.succ_pos w.n)
  all_goals rw [Nat.succ_sub_one, hp]; omega

theorem mul_exact (x y : Val (.uint w)) :
    (mul x y).data.toNat = x.data.toNat * y.data.toNat := rfl

theorem carry (x y : Val (.uint w)) :
    (add x y).data.msb = true ↔ 2 ^ w.n ≤ x.data.toNat + y.data.toNat := by
  rw [BitVec.msb_eq_decide, decide_eq_true_eq, add_exact]
  rfl

theorem borrow (x y : Val (.uint w)) :
    (sub x y).data.msb = true ↔ x.data.toNat < y.data.toNat := by
  rw [BitVec.msb_eq_true_iff_two_mul_ge, ge_iff_le, ← BitVec.toInt_neg_iff, sub_exact]
  omega

end Val


namespace Op
variable {Γ : List Ty} {t : Ty} {w : Width}

def add (x y : View Γ (.uint w)) : Op Γ (.uint w.next) :=
  .circuit (.pair (.word x) (.word y)) (Net.add w.n)

def sub (x y : View Γ (.uint w)) : Op Γ (.sint w.next) :=
  .circuit (.pair (.word x) (.word y)) (Net.sub w.n)

def mul (x y : View Γ (.uint w)) : Op Γ (.uint w.twice) :=
  .circuit (.pair (.word x) (.word y)) (Net.mul w.n)

theorem eval_sub (ρ : Env Γ) (x y : View Γ (.uint w)) (r) :
    (sub x y).eval ρ r = Val.sub (x.eval ρ) (y.eval ρ) :=
  congrArg Val.mk (Net.sub_spec (x.eval ρ).data (y.eval ρ).data)

theorem eval_mul (ρ : Env Γ) (x y : View Γ (.uint w)) (r) :
    (mul x y).eval ρ r = Val.mul (x.eval ρ) (y.eval ρ) :=
  congrArg Val.mk (BitVec.eq_of_toNat_eq (Net.mul_spec w (x.eval ρ).data (y.eval ρ).data))

def equal (x y : View Γ t) : Op Γ .bit :=
  .circuit (.pair (.word x) (.word y)) (.seq (Net.equal t.width) .word)

def select (c : View Γ .bit) (x y : View Γ t) : Op Γ t :=
  .circuit (.pair (.pair (.word x) (.word y)) (.bit c)) (Net.mux t.width)

theorem eval_add (ρ : Env Γ) (x y : View Γ (.uint w)) (r) :
    (add x y).eval ρ r = Val.add (x.eval ρ) (y.eval ρ) :=
  congrArg Val.mk (BitVec.eq_of_toNat_eq (Net.add_spec (x.eval ρ).data (y.eval ρ).data))

theorem eval_equal (ρ : Env Γ) (x y : View Γ t) (r) :
    (equal x y).eval ρ r = Val.flag (decide ((x.eval ρ).data = (y.eval ρ).data)) :=
  congrArg Val.flag (Net.equal_spec (x.eval ρ).data (y.eval ρ).data)

theorem eval_select (ρ : Env Γ) (c : View Γ .bit) (x y : View Γ t) (r) :
    (select c x y).eval ρ r = if (c.eval ρ).test then x.eval ρ else y.eval ρ := by
  change Val.mk ((Net.mux t.width).eval (((x.eval ρ).data, (y.eval ρ).data), (c.eval ρ).test)) = _
  rw [Net.mux_spec]
  split <;> rfl

end Op
end SigabaNeo.Fixed
