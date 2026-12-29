import SigabaNeoStd.Circuit.Words
import SigabaNeo.Trusted.Fixed.Submission

/-! # Standard proof-carrying arithmetic subcircuits -/
namespace SigabaNeo.Fixed.Standard
open Paper

def add (v : Width) : Subcircuit [.uint v, .uint v] [.uint v.next] where
  circuit := .bind (.add (.wire .here) (.wire (.prev .here))) (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := "Add"
    identifier := by decide
    args := [.a, .b]
    arity := rfl
    body := .output .s (.add (α := Nat) (.var .a) (.var .b))
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons a (.cons b .nil) =>
        simp only [Circuit.output, Circuit.run, Bundle.map, View.eval, Bundle.get, Op.eval_add]
        exact (Val.add_exact a b).symm }

def sub (v : Width) : Subcircuit [.uint v, .uint v] [.sint v.next] where
  circuit := .bind (.sub (.wire .here) (.wire (.prev .here))) (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := "Sub"
    identifier := by decide
    args := [.a, .b]
    arity := rfl
    body := .output .s (.sub (α := Int) (.intOfNat (.var .a)) (.intOfNat (.var .b)))
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons a (.cons b .nil) =>
        simp only [Circuit.output, Circuit.run, Bundle.map, View.eval, Bundle.get, Op.eval_sub]
        exact (Val.sub_exact a b).symm }

def mul (v : Width) : Subcircuit [.uint v, .uint v] [.uint v.twice] where
  circuit := .bind (.mul (.wire .here) (.wire (.prev .here))) (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := "Mul"
    identifier := by decide
    args := [.a, .b]
    arity := rfl
    body := .output .s (.mul (α := Nat) (.var .a) (.var .b))
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons a (.cons b .nil) =>
        simp only [Circuit.output, Circuit.run, Bundle.map, View.eval, Bundle.get, Op.eval_mul]
        exact (Val.mul_exact a b).symm }

end SigabaNeo.Fixed.Standard
