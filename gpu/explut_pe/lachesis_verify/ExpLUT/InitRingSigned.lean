import ExpLUT.InitRingReference
import ExpLUT.DivBit

/-! Signed master coefficients. The bfi loop implements unsigned long
division bit by bit. Its input magnitude includes the negative endpoint. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Codegen

theorem red_val (e : Env) (x m : T) : T.val e (red x m) = ExpLUT.red (T.val e x) (T.val e m) := rfl

theorem shr_val (e : Env) (x : T) (k : Nat) (hk : k ≤ 64) (hx : T.val e x < B) :
    T.val e (shr x k) = T.val e x / 2^k := by
  change (T.val e x % B) >>> Nat.min (k%2^32) 64 = _
  rw [Nat.mod_eq_of_lt hx,Nat.mod_eq_of_lt (by omega : k < 2^32), show Nat.min k 64 = k from Nat.min_eq_left hk,
    Nat.shiftRight_eq_div_pow]

theorem bit_val (e : Env) (x : T) (k : Nat) (hk : k ≤ 64) (hx : T.val e x < B) :
    T.val e (bit x k) = T.val e x / 2^k % 2 := by
  let u := if k = 0 then x else shr x k
  have eq : T.val e u = T.val e x / 2^k := by
    unfold u;split
    next h => simp [h]
    exact shr_val e x k hk hx
  change (T.val e u &&& 1) % B = _
  rw [eq,Nat.and_one_is_mod]
  unfold B; omega

theorem remaining_val (e : Env) (x m : T) (hx : T.val e x < B)
    (hp : 0 < T.val e m) (hm : T.val e m < 2^31) (n : Nat) (hn : n ≤ 63) :
    T.val e (remaining x m n) = T.val e x / 2^(63-n) % T.val e m := by
  induction n with
  | zero =>
    rw [remaining,red_val,shr_val e x 63 (by decide) hx,ExpLUT.reduce]
    · unfold B; omega
    · unfold B at hx;omega
  | succ n ih =>
    let k := 62-n
    let w := T.val e x / 2^k
    let q := T.val e m
    have step : T.val e x / 2^(63-n) = w / 2 := by
      rw [show 63-n = k+1 by unfold k; omega,pow_succ,← Nat.div_div_eq_div_mul]
    have hi := ih (by omega)
    rw [step] at hi
    have bitEq : T.val e (bit x (62-n)) = w%2 := bit_val e x _ (by omega) hx
    rw [remaining,red_val]
    change ExpLUT.red (AluOp.apply (.bfi 64) [T.val e (remaining x m n),
      T.val e (bit x (62-n)),1,63]) q = _
    rw [hi,bitEq,div_bfi _ _ (by omega)]
    have ht := Nat.mod_lt (w/2) hp
    have lt : 2*(w/2%q)+w%2 < 2*q := by unfold q;omega
    have cap : 2*q < B := by unfold q B;omega
    rw [Nat.mod_eq_of_lt (lt.trans cap),ExpLUT.reduce cap lt,show 63-(n+1) = k by unfold k;omega]
    change (2*(w/2%q)+w%2)%q = w%q
    rw [Nat.add_mod,Nat.mul_mod_mod,← Nat.add_mod,Nat.div_add_mod]

def magnitude (v : T) := T.op (.max 64 true) [v,.op (.neg 64) [v]]
def mag (x : Nat) := if x < 2^63 then x else B-x

theorem mag_val (e : Env) (v : T) (hx : T.val e v < B) :
    T.val e (magnitude v) = mag (T.val e v) := by
  change AluOp.apply (.max 64 true) [T.val e v,AluOp.apply (.neg 64) [T.val e v]] = _
  generalize T.val e v = x at *
  simp only [AluOp.apply, Cmp.on, Cmp.test,ofInt,toInt,mag,ite_true]
  unfold B at *
  by_cases h0 : x = 0
  · subst x; decide
  have ng : (- (x : Int) % 2^64).toNat % 2^64 = 2^64-x := by omega
  simp only [Nat.mod_eq_of_lt hx,ng,decide_eq_true_iff]
  by_cases h : x < 2^63
  · simp only [h,show ¬ 2^64-x < 2^(64-1) by omega,ite_true,ite_false];split <;> omega
  simp only [h,ite_false]
  by_cases k : 2^64-x < 2^(64-1)
  · simp only [k,ite_true]
    split <;> omega
  have eq : x = 9223372036854775808 := by omega
  subst x;decide

def residue (v q : Nat) :=
  let r := mag v % q
  if 2^63 ≤ v ∧ r ≠ 0 then q-r else r

theorem sign_correct {v q : Nat} (hv : v < B) (hp : 0 < q) (hq : q < 2^31)
    (r : Nat) (hr : r < q) :
    ExpLUT.sel (sub q r) r (AluOp.apply (.and 1) [
      AluOp.apply (.setp .lt 64 true) [v,0],AluOp.apply (.setp .ne 64 true) [r,0]]) =
      if 2^63 ≤ v ∧ r ≠ 0 then q-r else r := by
  rw [ExpLUT.minus]
  simp only [ExpLUT.sel,AluOp.apply,Cmp.on,Cmp.test,toInt,ite_true,
    bne_iff_ne]
  unfold B at *
  split_ifs <;> first | omega | (simp_all;try omega)

theorem signed_val (e : Env) (v m : T) (hv : T.val e v < B) (hp : 0 < T.val e m)
    (hm : T.val e m < 2^31) :
    T.val e (signed v m) = residue (T.val e v) (T.val e m) := by
  have hmag := mag_val e v hv
  have small : T.val e (magnitude v) < B := by
    rw [hmag];unfold mag B;unfold B at hv;split <;> omega
  let r := T.val e (remaining (magnitude v) m 63)
  have hr : r = mag (T.val e v) % T.val e m := by
    unfold r
    rw [remaining_val e _ m small hp hm 63 (by decide),hmag];simp
  change ExpLUT.sel (sub (T.val e m) r) r (AluOp.apply (.and 1)
    [AluOp.apply (.setp .lt 64 true) [T.val e v,0],AluOp.apply (.setp .ne 64 true) [r,0]]) = _
  rw [hr,sign_correct hv hp hm _ (Nat.mod_lt _ hp)];rfl

end Codegen
end ExpLUT.InitPTX.Ring
