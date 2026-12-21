import ExpLUT.SwitchMath
import ExpLUT.Factor

/-! Mathematics of a peHelper product tower. Two twisted radix-two forward
transforms, pointwise multiplication, inverse transform and modular accumulation. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Mac
open Switch (Tower width exponent)

structure Row where
  a : Tower
  y : Nat → Nat
  acc : Nat → Nat
  recip : Nat
  residue : Nat

def Row.side (r : Row) (right : Bool) :=
  if right then { r.a with x := r.y } else r.a

structure Row.Good (r : Row) : Prop where
  left : r.a.Good
  right : ∀ i < 16, r.y i < r.a.q
  sum : ∀ i < 16, r.acc i < r.a.q
  small : r.a.q < 2^31
  carry : r.recip < B
  low : r.residue < r.a.q
  div : r.recip*r.a.q + r.residue = B

def Row.prod (r : Row) (i : Nat) := r.a.forward i * (r.side true).forward i % r.a.q
def Row.inv (r : Row) := r.a.layer true r.prod
def Row.scale (r : Row) (i : Nat) := r.inv 4 i * r.a.scale % r.a.q
def Row.term (r : Row) (i : Nat) := r.scale i * r.a.weight ((32-i)%32) % r.a.q
def Row.out (r : Row) (i : Nat) := (r.acc i + r.term i) % r.a.q

variable {r : Row}

private theorem invPair (r : Row) (s i : Nat) (low : i%(2*width true s) < width true s) :
    (r.inv (s+1) i,r.inv (s+1) (i+width true s)) =
      nttPair true (r.inv s i) (r.inv s (i+width true s))
        (r.a.weight (exponent true s i)) r.a.q := by
  let h := width true s
  have big : ¬ (i+h)%(2*h) < h := by
    rw [Nat.add_mod,Nat.mod_eq_of_lt (show h < 2*h by unfold h; omega),
      Nat.mod_eq_of_lt (show i%(2*h)+h < 2*h by unfold h; omega)]
    omega
  simp only [Row.inv,Tower.layer,h] at *
  simp only [low,big,ite_true,ite_false,Nat.add_sub_cancel,Prod.mk.eta]

end Mac
open Mac
open Switch (Tower width exponent)

theorem mac_side {r : Row} (ok : r.Good) (right : Bool) :
    (r.side right).Good ∧ (r.side right).q = r.a.q ∧
    (r.side right).weight = r.a.weight ∧ (r.side right).pre = r.a.pre := by
  cases right
  · exact ⟨ok.left,rfl,rfl,rfl⟩
  · exact ⟨⟨ok.left.1,ok.left.2.1,ok.left.2.2.1,ok.left.2.2.2.1,ok.right⟩,rfl,rfl,rfl⟩

theorem mac_inv_lt {r : Row} (ok : r.Good) (s i : Nat) : r.inv s i < r.a.q := by
  cases s with
  | zero => exact Nat.mod_lt _ ok.left.1
  | succ =>
    simp only [Row.inv,Tower.layer,nttPair,ite_true]
    split <;> exact Nat.mod_lt _ ok.left.1

theorem mac_inverse {r : Row} (ok : r.Good) (s i : Nat)
    (low : i%(2*width true s) < width true s) :
    let x := r.inv s i
    let y := r.inv s (i+width true s)
    let j := exponent true s i
    let z := shoup y (r.a.weight j) (r.a.pre j) r.a.q
    (sum x z r.a.q,diff x z r.a.q) = (r.inv (s+1) i,r.inv (s+1) (i+width true s)) := by
  dsimp only
  rw [invPair r s i low]
  have hx := mac_inv_lt ok s i
  have hy := mac_inv_lt ok s (i+width true s)
  have hw := ((switch_bounds ok.left).1 (exponent true s i)).1
  simp only [Tower.pre,nttPair,ite_true]
  rw [shoup_eq hy hw ok.left.2.1,sum_eq hx (Nat.mod_lt _ ok.left.1) ok.left.2.1,
    diff_eq hx (Nat.mod_lt _ ok.left.1) ok.left.2.1]

theorem mac_dynamic {r : Row} (ok : r.Good) (i : Nat) :
    let x := r.a.forward i
    let y := (r.side true).forward i
    red (shoup x y (factor y r.a.q r.recip r.residue) r.a.q) r.a.q = r.prod i := by
  dsimp only
  have hx := (switch_bounds ok.left).2.1 false 4 i
  have hy : (r.side true).forward i < r.a.q := (switch_bounds (mac_side ok true).1).2.1 false 4 i
  have eq := factor_eq hy ok.small ok.carry ok.low ok.div
  have x : r.a.forward i < r.a.q := hx
  rw [eq,shoup_eq x hy ok.left.2.1,reduce ok.left.2.1 (by have := Nat.mod_lt (r.a.forward i*(r.side true).forward i) ok.left.1; omega),
    Nat.mod_mod]
  rfl

#print axioms mac_side
#print axioms mac_inv_lt
#print axioms mac_inverse
#print axioms mac_dynamic
end ExpLUT
