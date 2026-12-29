import SigabaNeo.Trusted.Circuit.Controller

/-! Controllers for constant, noninteractive algorithms. The elaborator
must prove constancy on all inputs, even if a program has no input buffers. -/
namespace SigabaNeo.Circuit.Controller
open Cslib
variable {ops : Nat}

def constant (y : List Bool) : Controller ops where
  width _ := (Encodable.encode (Sum.inl y : Event ops)).log2 + 1
  logic _ := .bind (.const ⟨BitVec.ofNat _ (Encodable.encode (Sum.inl y : Event ops))⟩)
    (.ret (.cons (.wire .here) .nil))
  deterministic _ := rfl

theorem constant_correct (p : Program ops) (y : List Bool)
    (h : ∀ x, p.runOracle x = .pure y) : (constant y).Implements p := by
  intro x
  rw [h]
  apply Executes.done
  let u := Encodable.encode (Sum.inl y : Event ops)
  change (BitVec.ofNat (u.log2 + 1 + 1) u).toNat = u
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

noncomputable def candidate (p : Program ops) : List Bool :=
  match p.runOracle [] with
  | .pure y => y
  | .liftBind .. => []

end SigabaNeo.Circuit.Controller
