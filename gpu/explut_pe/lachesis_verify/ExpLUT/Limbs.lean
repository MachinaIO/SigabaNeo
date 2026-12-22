import ExpLUT.Arithmetic

namespace ExpLUT
open Lachesis
set_option maxHeartbeats 2000000

/-- Unsigned magnitude and the two words stored by the scalar probes. -/
def mag (a b : Nat) := a*B + b
def pairOut (p z : Nat) := [output p (z/B), second p z]

theorem carry_eq {x y : Nat} (hx : x < B) (hy : y < B) :
    carry x y = (x+y)/B := by
  rw [carry, select]
  change (if (x+y)%B%B < x%B then 1 else 0) = _
  unfold B at *
  split <;> omega

theorem limb_add (p a b c d : Nat) (hb : b < B) (hd : d < B) :
    Refines addBody (params [p,a,b,c,d] ++ pairOut p (mag a b + mag c d)) := by
  have hh : addH a b c d % B = (mag a b + mag c d)/B%B := by
    rw [addH, carry_eq hd hb]
    simp only [add, AluOp.apply, mag, B]
    omega
  have hl : add d b % B = (mag a b + mag c d)%B := by
    simp only [add, AluOp.apply, mag, B]
    omega
  have h := add_trace p a b c d
  unfold pairOut output second
  unfold output second at h
  rw [hh, hl] at h
  exact h

theorem limb_sub (p a b c d : Nat) (hc : c < B) (hd : d < B) (hb : b < B) :
    Refines subBody (params [p,a,b,c,d] ++ pairOut p (mag a b + B*B - mag c d)) := by
  have hh : subH a b c d % B = (mag a b + B*B - mag c d)/B%B := by
    rw [subH, select, minus]
    simp only [add, AluOp.apply, mag, B]
    unfold B at *
    split <;> omega
  have hl : sub b d % B = (mag a b + B*B - mag c d)%B := by
    rw [minus]
    unfold mag B at *
    omega
  have h := sub_trace p a b c d
  unfold pairOut output second
  unfold output second at h
  rw [hh, hl] at h
  exact h

private theorem product_split (a b c d : Nat) :
    mag a b * mag c d / B = c*a*B + d*a + c*b + b*d/B := by
  have h : mag a b * mag c d = b*d + B*(c*a*B + d*a + c*b) := by
    unfold mag
    ring
  rw [h, Nat.add_mul_div_left _ _ (by decide), Nat.add_comm]

theorem limb_mul (p a b c d : Nat) (ha : a < B) (hb : b < B) (hc : c < B) (hd : d < B) :
    Refines mulBody (params [p,a,b,c,d] ++ pairOut p (mag a b * mag c d / B)) := by
  have hh : mulH a b c d % B = (mag a b * mag c d / B)/B%B := by
    have hm : mid a b d < B := Nat.mod_lt _ (by decide : 0 < B)
    have ht : hi b d < B := by
      rw [high hb hd]
      exact (Nat.div_lt_iff_lt_mul (by decide)).mpr (Nat.mul_lt_mul_of_lt_of_lt hb hd)
    rw [mulH, carry_eq ht (show lo d a < B from Nat.mod_lt _ (by decide : 0 < B)),
      carry_eq hm (show lo c b < B from Nat.mod_lt _ (by decide : 0 < B)), mid,
      high ha hd, high hb hc, high hb hd, product_split, Nat.mul_comm a d, Nat.mul_comm b c]
    simp only [add, lo, AluOp.apply, B]
    omega
  have hl : mulL a b c d % B = (mag a b * mag c d / B)%B := by
    rw [mulL, mid, high hb hd, product_split]
    simp only [add, lo, AluOp.apply, B]
    omega
  have h := mul_trace p a b c d
  unfold pairOut output second
  unfold output second at h
  rw [hh, hl] at h
  exact h

#print axioms carry_eq
#print axioms limb_add
#print axioms limb_sub
#print axioms limb_mul
end ExpLUT
