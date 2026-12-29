import SigabaNeoStd.Graph.FixedArithmetic
import SigabaNeoStd.Graph.Examples.FixedProblem

/-! Nested definitions with an independently sampled output. -/
namespace SigabaNeo.Fixed.Example
open Paper

def sum := Standard.add

def twice (v : Width) : Subgraph [.uint v] [.uint v.next] where
  graph := .bind (.add (.wire .here) (.wire .here)) (.ret (.cons (.wire .here) .nil))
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
        simp only [Graph.output, Graph.run, Bundle.map, View.eval, Bundle.get, Op.eval_add]
        exact (Val.add_exact a a).symm }

def doubled (v : Width) : Subgraph [.uint v, .uint v] [.uint v.next.next] where
  graph := .seq (sum v).graph (twice v.next).graph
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
        simp only [Graph.output, Graph.run, sum, Standard.add, twice,
          Bundle.map, View.eval, Bundle.get, Op.eval_add]
        exact two_mul (a.data.toNat + b.data.toNat) }

theorem doubled_run (v : Width) (a b : Val (.uint v)) (r) :
    (doubled v).graph.run (.cons a (.cons b .nil)) r =
      .cons (Val.add (Val.add a b) (Val.add a b)) .nil := by
  simp only [doubled, sum, Standard.add, twice, Graph.run, Bundle.map,
    View.eval, Bundle.get, Op.eval_add]

def draw (v : Width) : Graph [.uint v, .uint v] [.bits one] :=
  .bind (.uniformBits one) (.ret (.cons (.wire .here) .nil))

theorem mix_spec (v : Width) (a b : Val (.uint v))
    (r : Tape ((doubled v).graph.parallel (draw v)).coins) :
    (2 * (a.data.toNat + b.data.toNat), r.val) =
      result (((doubled v).graph.parallel (draw v)).output (.cons a (.cons b .nil)) r) := by
  rw [Graph.output, Graph.run.eq_4, doubled_run]
  apply Prod.ext
  · exact two_mul (a.data.toNat + b.data.toNat)
  · change r.val = (((BitVec.ofFin (w := 1) r).extractLsb' 0 1).extractLsb' 0 1).toNat
    rw [BitVec.extractLsb'_eq_self, BitVec.extractLsb'_eq_self]; rfl

def mix (v : Width) : Algorithm (signature v) where
  graph := .parallel (doubled v).graph (draw v)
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

end SigabaNeo.Fixed.Example
