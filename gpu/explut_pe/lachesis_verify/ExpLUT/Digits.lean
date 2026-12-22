import ExpLUT.Arithmetic

namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def digitsBody : Code := kernel% "../ptx/digits.ptx" "rns_digits"

/-- Compact.step specialized to the radix of the two small profiles. -/
def balanced (x : Int) : Int :=
  let r := x % 1024
  if 2*r > 1024 ∨ (2*r = 1024 ∧ (x/1024)%2 = 1) then r-1024 else r

def quotient (x : Int) := (x - balanced x)/1024

def centered (x q : Nat) := (x : Int) - (if q/2 < x then (q : Int) else 0)

private def low10 (x : Nat) := AluOp.apply (.and 64) [x,1023]
private def shift10 (sg : Bool) (x : Nat) := AluOp.apply (.shr 64 sg) [x,10]
private def parity (x : Nat) := AluOp.apply (.and 64) [x,1]
private def roundFlag (sg : Bool) (x : Nat) :=
  AluOp.apply (.setp .gt 64 false) [low10 x,sub 512 (parity (shift10 sg x))]
private def digitWord (sg : Bool) (x : Nat) :=
  sub (low10 x) (sel 1024 0 (roundFlag sg x))
private def nextWord (x : Nat) :=
  add (shift10 true x) (sel 1 0 (roundFlag true x))
private def startWord (x q : Nat) := sub x (sel q 0 (lt (shr q 1) x))

private theorem traceDigits (p x q : Nat) :
    let a := startWord x q
    let b := nextWord a
    let c := nextWord b
    Refines digitsBody (params [p,x,q] ++ [output p (digitWord true a),
      second p (digitWord true b),.write (address p 16) (digitWord false c % B)]) := by
  dsimp only
  replay

private theorem startWord_eq (x q : Nat) (hx : x < q) (hq : q < 2^31) :
    startWord x q = ofInt 64 (centered x q) := by
  have h : shr q 1 = q/2 := by
    change (q%B) >>> 1 = _
    rw [Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt (by unfold B; omega)]
  rw [startWord, select, h, Nat.mod_eq_of_lt (show q/2 < B by unfold B; omega),
    Nat.mod_eq_of_lt (show x < B by unfold B; omega)]
  unfold centered
  split <;> rfl

private theorem low10_eq (x : Int) : low10 (ofInt 64 x) = (x%1024).toNat := by
  change ((ofInt 64 x &&& (2^10-1))%2^64) = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  unfold ofInt
  omega

private theorem shift10_eq (x : Int) (h : -2^31 ≤ x ∧ x < 2^31) :
    shift10 true (ofInt 64 x) = ofInt 64 (x/1024) := by
  have he : toInt 64 (ofInt 64 x) = x := by
    unfold ofInt toInt
    split <;> omega
  change ofInt 64 (toInt 64 (ofInt 64 x) / 1024) = _
  rw [he]

/-- The last instruction group uses a logical shift. Only the low bit of
    that quotient is live, so the sign extension is immaterial. -/
private theorem parity_eq (sg : Bool) (x : Int) (h : -2^31 ≤ x ∧ x < 2^31) :
    parity (shift10 sg (ofInt 64 x)) = (x/1024%2).toNat := by
  cases sg
  · change (((((ofInt 64 x)%2^64) >>> 10) &&& 1)%2^64) = _
    rw [Nat.and_one_is_mod,Nat.shiftRight_eq_div_pow]
    unfold ofInt
    omega
  · rw [shift10_eq x h]
    change ((ofInt 64 (x/1024) &&& 1)%2^64) = _
    rw [Nat.and_one_is_mod]
    unfold ofInt
    omega

private theorem flag_eq (sg : Bool) (x : Int) (h : -2^31 ≤ x ∧ x < 2^31) :
    roundFlag sg (ofInt 64 x) =
      if 2*(x%1024) > 1024 ∨ (2*(x%1024) = 1024 ∧ (x/1024)%2 = 1) then 1 else 0 := by
  rw [roundFlag, low10_eq, parity_eq sg x h, minus]
  simp [AluOp.apply,Cmp.on,Cmp.test,B]
  split_ifs <;> omega

private theorem words_eq (sg : Bool) (x : Int) (h : -2^31 ≤ x ∧ x < 2^31) :
    digitWord sg (ofInt 64 x) = ofInt 64 (balanced x) ∧
    nextWord (ofInt 64 x) = ofInt 64 (quotient x) ∧
    (-2^31 ≤ quotient x ∧ quotient x < 2^31) := by
  rw [digitWord, nextWord, low10_eq, flag_eq sg x h, flag_eq true x h, shift10_eq x h]
  by_cases hround : 2*(x%1024) > 1024 ∨ (2*(x%1024) = 1024 ∧ (x/1024)%2 = 1)
  all_goals simp [sel, sub, add, AluOp.apply, ofInt, quotient, balanced,hround]; omega

theorem rns_digits (p x q : Nat) (hx : x < q) (hq : q < 2^31) :
    let a := centered x q
    let b := quotient a
    let c := quotient b
    Refines digitsBody (params [p,x,q] ++ [output p (ofInt 64 (balanced a)),
      second p (ofInt 64 (balanced b)),.write (address p 16) (ofInt 64 (balanced c)%B)]) := by
  have ha : -2^31 ≤ centered x q ∧ centered x q < 2^31 := by unfold centered; split <;> omega
  have a := words_eq true _ ha
  have b := words_eq true _ a.2.2
  have c := words_eq false _ b.2.2
  have h := traceDigits p x q
  dsimp only at h
  rw [startWord_eq x q hx hq, a.1, a.2.1, b.1, b.2.1, c.1] at h
  exact h

theorem digits_reconstruct (x : Int) (hx : -2^29 ≤ x ∧ x ≤ 2^29) :
    balanced x + 1024*balanced (quotient x) + 1024^2*balanced (quotient (quotient x)) = x := by
  have step (a : Int) : a = balanced a + 1024*quotient a ∧
      -512 ≤ balanced a ∧ balanced a ≤ 512 := by
    simp only [quotient,balanced]
    split <;> omega
  have h := step x
  have h' := step (quotient x)
  have h'' : balanced (quotient (quotient x)) = quotient (quotient x) := by
    simp only [balanced]
    split <;> omega
  omega

#print axioms rns_digits
#print axioms digits_reconstruct
end ExpLUT
