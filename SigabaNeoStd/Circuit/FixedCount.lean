import SigabaNeo.Trusted.Fixed.Circuit

/-! Inspect large fixed circuits without allocating the full schedule.
The fold counts every logical copy, even when several uses share a Lean object. -/
namespace SigabaNeo.Fixed

set_option autoImplicit false
variable {A B : WireTy} {Γ Δ : List Ty} {t : Ty}

def Net.countNands {A B : WireTy} : Net A B → Nat
  | .nand => 1
  | .pair a b | .seq a b => a.countNands + b.countNands
  | .scan (w := w) a b => min 1 w * a.countNands + (w-1) * b.countNands
  | _ => 0

theorem Net.countNands_eq (z : Net A B) : z.countNands = z.schedule.count := by
  induction z <;> simp_all only [countNands,schedule,Schedule.count,List.length_cons,List.length_nil]

def Op.countNands : Op Γ t → Nat
  | .circuit _ z => z.countNands
  | _ => 0

theorem Op.countNands_eq (op : Op Γ t) : op.countNands = op.work := by
  cases op with
  | circuit _ z => exact z.countNands_eq
  | _ => rfl

def Circuit.countNands {Γ Δ : List Ty} : Circuit Γ Δ → Nat
  | .ret _ => 0
  | .bind op g => op.countNands + g.countNands
  | .seq a b | .parallel a b => a.countNands + b.countNands
  | .loop n g => n * g.countNands

theorem Circuit.countNands_eq (c : Circuit Γ Δ) : c.countNands = c.work := by
  induction c <;> simp_all only [countNands,work,Op.countNands_eq]

end SigabaNeo.Fixed
