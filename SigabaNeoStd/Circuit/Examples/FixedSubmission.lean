import SigabaNeoStd.Circuit.Arithmetic
import SigabaNeoStd.Circuit.Asymptotic
import SigabaNeoStd.Circuit.Examples.FixedProblem

/-! Nested definitions with an independently sampled output. -/
namespace SigabaNeo.Fixed.Example
open Paper

def sum := Standard.add

def twice (v : Width) : Subcircuit [.uint v] [.uint v.next] where
  circuit := .bind (.add (.wire .here) (.wire .here)) (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := "Twice"
    identifier := by decide
    args := [.x]
    arity := rfl
    body := .output .y (.add (α := Nat) (.var .x) (.var .x))
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons a .nil =>
        simp only [Circuit.output, Circuit.run, Bundle.map, View.eval, Bundle.get, Op.eval_add]
        exact (Val.add_exact a a).symm }

def doubled (v : Width) : Subcircuit [.uint v, .uint v] [.uint v.next.next] where
  circuit := .seq (sum v).circuit (twice v.next).circuit
  body := .seq (sum v).call (twice v.next).call
  page := {
    name := "DoubleSum"
    identifier := by decide
    args := [.a, .b]
    arity := rfl
    body := .output .y (.mul (α := Nat) (.nat 2) (.add (α := Nat) (.var .a) (.var .b)))
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons a (.cons b .nil) =>
        simp only [Circuit.output, Circuit.run, sum, Standard.add, twice,
          Bundle.map, View.eval, Bundle.get, Op.eval_add]
        exact two_mul (a.data.toNat + b.data.toNat) }

theorem doubled_run (v : Width) (a b : Val (.uint v)) (r) :
    (doubled v).circuit.run (.cons a (.cons b .nil)) r =
      .cons (Val.add (Val.add a b) (Val.add a b)) .nil := by
  simp only [doubled, sum, Standard.add, twice, Circuit.run, Bundle.map,
    View.eval, Bundle.get, Op.eval_add]

def draw (v : Width) : Circuit [.uint v, .uint v] [.bits one] :=
  .bind (.uniformBits one) (.ret (.cons (.wire .here) .nil))

theorem mix_spec (v : Width) (a b : Val (.uint v))
    (r : Tape ((doubled v).circuit.parallel (draw v)).coins) :
    (2 * (a.data.toNat + b.data.toNat), r.val) =
      result (((doubled v).circuit.parallel (draw v)).output (.cons a (.cons b .nil)) r) := by
  rw [Circuit.output, Circuit.run.eq_4, doubled_run]
  apply Prod.ext
  · exact two_mul (a.data.toNat + b.data.toNat)
  · change r.val = (((BitVec.ofFin (w := 1) r).extractLsb' 0 1).extractLsb' 0 1).toNat
    rw [BitVec.extractLsb'_eq_self, BitVec.extractLsb'_eq_self]; rfl

def mix (v : Width) : Algorithm (signature v) where
  circuit := .parallel (doubled v).circuit (draw v)
  body := .parallel (doubled v).call (.basic _)
  page := {
    name := "Mix"
    identifier := by decide
    args := [.a, .b]
    arity := rfl
    body := .both (.output .y (.mul (α := Nat) (.nat 2) (.add (α := Nat) (.var .a) (.var .b))))
      (.output .z (.var .r))
    valid := rfl
    exact := by
      intro x r
      match x with
      | .cons a (.cons b .nil) =>
        exact mix_spec v a b r }
  named := rfl
  deterministic := by intro h; contradiction

def demo.data : Submission addAndSample where
  algorithm k _ := mix (w k)

def demo.target := Submission.Goal addAndSample demo.data

theorem demo : demo.target := by
  constructor
  · intro k i
    refine ⟨rfl, fun x y r ↦ ?_⟩
    exact ((mix (w k)).page.exact (.cons x (.cons y .nil)) r).symm
  · intro k
    exact ⟨⟨id, fun a ↦ by change a.cost ≤ 1 * a.cost; rw [one_mul], fun _ ↦ le_rfl⟩⟩

/-- Both adders are expanded at their actual widths. Sampling uses no NAND. -/
theorem demo.nandCosts : demo.data.HasNandCosts [("Mix", 18 * .kappa + 19)] := by
  intro row hr
  obtain rfl := List.mem_singleton.mp hr
  apply Filter.Eventually.of_forall
  intro k
  refine ⟨rfl, ?_⟩
  change (Net.add (w k).n).schedule.count + 0 +
    ((Net.add (w k).next.n).schedule.count + 0) + 0 = 18 * k + 19
  rw [Net.add_work, Net.add_work]
  simp only [w, Width.next]
  omega

end SigabaNeo.Fixed.Example
