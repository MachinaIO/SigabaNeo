import SigabaNeo.Trusted.Circuit.Controller
import SigabaNeoStd.Circuit.Direct.Lower

/-! Direct block families as physical controllers. A certificate checks the
actual framed input and the output event code at each reachable step. -/
namespace SigabaNeo.Circuit.Direct
set_option autoImplicit false

structure Driver where
  width : Nat → Nat
  logic : Nat → Block

namespace Driver
variable {ops : Nat}

def controller (d : Driver) : Controller ops where
  width := d.width
  logic n := (d.logic n).toCircuit ⟨n+1,Nat.succ_pos _⟩ ⟨d.width n+1,Nat.succ_pos _⟩
  deterministic _ := rfl

theorem gates (d : Driver) (n : Nat) :
    (d.controller (ops := ops)).gates n = (d.logic n).work :=
  (d.logic n).toCircuit_exact _ _

/-- The event has to fit and every emitted bit has to be correct. The last
output position is the physical padding bit, also checked by this predicate. -/
def Emits (d : Driver) (h : List (List Bool)) (e : Event ops) : Prop :=
  let xs := encodeTuple h
  let n := xs.length
  let w := d.width n + 1
  let code := Encodable.encode e
  code < 2^w ∧ ∀ i < w, (d.logic n).run (fun j => xs.getD j false) i = code.testBit i

theorem Emits.read {d : Driver} {h : List (List Bool)} {e : Event ops} (cert : d.Emits h e) :
    (d.controller (ops := ops)).read h = Encodable.encode e := by
  let xs := encodeTuple h
  let n := xs.length
  let m := d.width n+1
  let input := (BitVec.ofBoolListLE xs).setWidth (n+1)
  let out : BitVec m := (((d.logic n).toCircuit ⟨n+1,Nat.succ_pos _⟩ ⟨m,Nat.succ_pos _⟩).run
    (.cons ⟨input⟩ .nil) 0 |>.get .here).data
  change out.toNat = _
  have ein : input.getLsbD = (fun j => xs.getD j false) := by
    funext j
    simp only [input, BitVec.getLsbD, BitVec.toNat_setWidth_of_le (Nat.le_succ n)]
    exact BitVec.getLsbD_ofBoolListLE
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < m
  · change out.getLsbD i = _
    exact ((d.logic n).toCircuit_correct ⟨n+1,Nat.succ_pos _⟩ ⟨m,Nat.succ_pos _⟩ input i hi).trans
      (by rw [ein]; exact cert.2 i hi)
  · have le : 2^m ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le out.isLt le),
      Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le cert.1 le)]

theorem done {d : Driver} {h : List (List Bool)} {y : List Bool}
    (e : d.Emits h (.inl y : Event ops)) :
    (d.controller (ops := ops)).Executes h (.pure y) := .done e.read

theorem ask {d : Driver} {h : List (List Bool)} {q : Query ops}
    {k : Answer ops q → Process ops} (e : d.Emits h (.inr q))
    (next : ∀ r, d.controller.Executes (h ++ [reply q r]) (k r)) :
    d.controller.Executes h (.liftBind q k) := .ask e.read next

end Driver
end SigabaNeo.Circuit.Direct
