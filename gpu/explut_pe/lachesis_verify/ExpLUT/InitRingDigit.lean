import ExpLUT.InitRingExpr
import ExpLUT.InitRingMath
import ExpLUT.DigitRound

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Codegen

theorem center {x m : Nat} (hx : x < m) (hm : m < 2^31) :
    sub x (ExpLUT.sel m 0 (AluOp.apply (.setp .gt 64 true) [x,ExpLUT.shr m 1])) =
    ofInt 64 (centered x m) := by
  simp [sub,ExpLUT.sel,ExpLUT.shr,AluOp.apply,Nat.shiftRight_eq_div_pow,Cmp.on,Cmp.test,
    toInt,ofInt,centered]
  split_ifs <;> omega

theorem pick_val (e : Env) (x : T) : T.val e (pick x) = Digit.takeDigit (T.val e x) := rfl

theorem advance_val (e : Env) (x : T) (n : Nat) :
    T.val e (advance x (n+1)) =
      Digit.nextWord (sub (T.val e (advance x n)) (Digit.takeDigit (T.val e (advance x n)))) := rfl

theorem select (e : Env) (x : T) (n : Nat) (hn : n < 3)
    {v : Int} (hx : T.val e x = ofInt 64 v) (hv : Digit.InRange v) :
    T.val e (pick (advance x n)) = ofInt 64 (Digit.pick v n) := by
  have h := digit_words hv
  have hv' := (digit_bounds _ hv).2.2
  have h' := digit_words hv'
  have h'' := digit_words (digit_bounds _ hv').2.2
  have cases : n = 0 ∨ n = 1 ∨ n = 2 := by omega
  rcases cases with rfl|rfl|rfl <;>
    simp only [pick_val,advance_val,show advance x 0 = x by rfl,hx,h.1,h.2.2,h'.1,h'.2.2,h''.1] <;> rfl

theorem convert (r : Int) (m : Nat) (hr : -512 ≤ r ∧ r ≤ 512) (hm : 512 < m ∧ m < 2^31) :
    add (ExpLUT.sel 0 m (AluOp.apply (.setp .gt 64 true) [ofInt 64 r,B-1])) (ofInt 64 r) =
      (r%(m : Int)).toNat := by
  have test : AluOp.apply (.setp .gt 64 true) [ofInt 64 r,B-1] =
      if r < 0 then 0 else 1 := by
    simp [AluOp.apply,Cmp.on,Cmp.test,ofInt,toInt,B];split_ifs <;> omega
  rw [test]
  by_cases neg : r < 0
  · rw [← Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega),ite_eq_left neg]
    simp [add,ExpLUT.sel,AluOp.apply,ofInt];omega
  rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_right neg]
  simp [add,ExpLUT.sel,AluOp.apply,ofInt];omega

def balancedResidue (m k q v : Nat) := (Digit.pick (centered v m) k % (q : Int)).toNat

theorem extract_val (e : Env) (x : T) (d k t : Nat) (hk : k < 3)
    {v m n : Nat} (hx : T.val e x = v) (hd : T.val e (q d) = m) (ht : T.val e (q t) = n)
    (hv : v < m) (hm : m < 2^31) (hn : 512 < n ∧ n < 2^31) :
    T.val e (extract d k t x) = balancedResidue m k n v := by
  let c := minus x (sel (q d) (.lit 0) (.op (.setp .gt 64 true) [x,shr (q d) 1]))
  have hc : T.val e c = ofInt 64 (centered v m) := by
    change sub (T.val e x) (ExpLUT.sel (T.val e (q d)) 0
      (AluOp.apply (.setp .gt 64 true) [T.val e x,ExpLUT.shr (T.val e (q d)) 1])) = _
    rw [hx,hd,center hv hm]
  have small : Digit.InRange (centered v m) := by unfold Digit.InRange centered; split <;> omega
  let r := T.val e (pick (advance c k))
  change add (ExpLUT.sel 0 (T.val e (q t)) (AluOp.apply (.setp .gt 64 true) [r,B-1])) r % B = _
  unfold r
  rw [ht,select e c k hk hc small,convert _ n (digit_pick_bound small k) hn]
  have := Int.emod_lt_of_pos (Digit.pick (centered v m) k) (show (0:Int) < n by omega)
  rw [Nat.mod_eq_of_lt (by unfold B;omega)]; rfl

end Codegen
end ExpLUT.InitPTX.Ring
