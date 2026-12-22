import ExpLUT.Kernels
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
namespace ExpLUT
open Lachesis

theorem high {x y : Nat} (hx : x < B) (hy : y < B) : hi x y = x*y / B := by
  have h : x*y/B < B := (Nat.div_lt_iff_lt_mul (by decide)).mpr
    (Nat.mul_lt_mul_of_lt_of_lt hx hy)
  simp only [hi, AluOp.apply, product, Bool.false_eq_true, ite_false,
    Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ofInt]
  norm_cast
  exact Nat.mod_eq_of_lt h

theorem select (x y a b : Nat) :
    sel a b (lt x y) = if x % B < y % B then a else b := by
  simp [lt, sel, AluOp.apply, Cmp.on, Cmp.test, B]
  split <;> simp_all <;> omega

theorem minus (x y : Nat) : sub x y = (x % B + B - y % B) % B := by
  simp only [sub, AluOp.apply, ofInt, B]
  omega

theorem reduce {x q : Nat} (hq : 2*q < B) (h : x < 2*q) : red x q = x % q := by
  rw [red, select, Nat.mod_eq_of_lt (show x < B by omega),
    Nat.mod_eq_of_lt (show q < B by omega)]
  split
  · rename_i hl
    rw [minus, Nat.mod_eq_of_lt hl]
    unfold B at *
    omega
  · rename_i hl
    rw [minus, Nat.mod_eq_sub_mod (Nat.le_of_not_lt hl),
      Nat.mod_eq_of_lt (show x-q < q by omega)]
    unfold B at *
    omega

theorem shoup_eq {x w q : Nat} (hx : x < q) (hw : w < q) (hq : 2*q < B) :
    shoup x w (w*B/q) q = x*w % q := by
  have hp : 0 < q := by omega
  have ht : w*B/q < B := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right hw (by decide))
  let t := w*B/q
  let h := x*t/B
  have ht1 : t*q ≤ w*B := Nat.div_mul_le_self _ _
  have ht2 : w*B < (t+1)*q := (Nat.div_lt_iff_lt_mul hp).mp (Nat.lt_succ_self t)
  have hh1 : h*B ≤ x*t := Nat.div_mul_le_self _ _
  have hh2 : x*t < (h+1)*B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mp (Nat.lt_succ_self h)
  have h1 : h*q ≤ x*w := by
    apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < B)
    nlinarith only [Nat.mul_le_mul_left x ht1, Nat.mul_le_mul_right q hh1]
  have h2 : x*w < h*q + 2*q := by
    apply Nat.lt_of_mul_lt_mul_right (a := B)
    nlinarith only [Nat.mul_le_mul_left x ht2.le, Nat.mul_le_mul_right q hh2.le,
      Nat.mul_lt_mul_of_pos_right (show x < B by omega) hp]
  have hr : x*w-h*q < 2*q := by omega
  rw [shoup, high (by omega) ht]
  have hm : sub (lo x w) (lo h q) = x*w-h*q := by
    rw [minus]
    change ((x*w % B) % B + B - (h*q % B) % B) % B = _
    unfold B at *
    omega
  rw [show sub (lo x w) (lo (x * (w * B / q) / B) q) = _ from hm, reduce hq hr]
  conv => rhs; rw [← Nat.sub_add_cancel h1, Nat.add_mul_mod_self_right]

theorem sum_eq {x y q : Nat} (hx : x < q) (hy : y < q) (hq : 2*q < B) :
    sum x y q = (x+y)%q := by
  change red ((y+x)%B) q = _
  rw [Nat.add_comm y x, Nat.mod_eq_of_lt (by omega), reduce hq (by omega)]

theorem diff_eq {x y q : Nat} (hx : x < q) (hy : y < q) (hq : 2*q < B) :
    diff x y q = (x+q-y)%q := by
  have hs : sub (add x q) y = x+q-y := by
    rw [minus]
    change ((x+q)%B%B + B - y%B)%B = _
    unfold B at *
    omega
  rw [diff, hs, reduce hq (by omega)]

theorem root_step (p x r t : Nat) (hx : x < B) (ht : t < 2^32) :
    Refines rootBody (params [p,x,r,t] ++ [output p (if t^2 ≤ x then t else r)]) := by
  have h : t*t < 2^32 * 2^32 := Nat.mul_lt_mul_of_lt_of_lt ht ht
  have ht' : trial x r t = if t^2 ≤ x then t else r := by
    simp only [trial, sel, lo, AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true,
      ite_false, Nat.mod_eq_of_lt hx, pow_two]
    split_ifs <;> simp_all <;> omega
  rw [← ht']
  exact root_trace p x r t

theorem shoup_mul (p x w q : Nat) (hx : x < q) (hw : w < q) (hq : 2*q < B) :
    Refines shoupBody (params [p,x,w,w*B/q,q] ++ [output p (x*w % q)]) := by
  rw [← shoup_eq hx hw hq]
  exact shoup_trace p x w _ q

theorem dif (p x y w q : Nat) (hx : x < q) (hy : y < q) (hw : w < q) (hq : 2*q < B) :
    Refines difBody (params [p,x,y,w,w*B/q,q] ++
      [output p ((x+y)%q), second p (((x+q-y)%q)*w%q)]) := by
  have h := dif_trace p x y w (w*B/q) q
  rw [sum_eq hx hy hq, diff_eq hx hy hq, shoup_eq (Nat.mod_lt _ (by omega)) hw hq] at h
  exact h

theorem dit (p x y w q : Nat) (hx : x < q) (hy : y < q) (hw : w < q) (hq : 2*q < B) :
    Refines ditBody (params [p,x,y,w,w*B/q,q] ++
      [output p ((x+y*w%q)%q), second p ((x+q-y*w%q)%q)]) := by
  have h := dit_trace p x y w (w*B/q) q
  rw [shoup_eq hy hw hq, sum_eq hx (Nat.mod_lt _ (by omega)) hq,
    diff_eq hx (Nat.mod_lt _ (by omega)) hq] at h
  exact h

#print axioms high
#print axioms select
#print axioms minus
#print axioms reduce
#print axioms shoup_eq
#print axioms sum_eq
#print axioms diff_eq
#print axioms root_step
#print axioms shoup_mul
#print axioms dif
#print axioms dit
end ExpLUT
