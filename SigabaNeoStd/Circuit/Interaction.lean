import SigabaNeo.Trusted.Submission
import SigabaNeoDSL.Synthesis

/-!
# Execution and exact NAND cost of a controller

Each evaluation uses the public length of the complete framed history.
The host adds the reply and invokes the next circuit. A terminal event
costs one evaluation too. Sampling and external queries are separate events.
-/

namespace SigabaNeo.Circuit.Controller
open Cslib
set_option autoImplicit false
variable {ops : Nat} {c : Controller ops}

/-- Totality includes termination and every possible oracle response. -/
def Total (c : Controller ops) : Prop := ∀ x, ∃ a, c.Executes [x] a

/-- Recover the unique free interaction tree from a certified controller.
No external program is an argument to this definition. -/
noncomputable def interact (c : Controller ops) (h : c.Total) (x : List Bool) : Process ops :=
  Classical.choose (h x)

theorem interact_spec (h : c.Total) (x : List Bool) : c.Executes [x] (c.interact h x) :=
  Classical.choose_spec (h x)

theorem Implements.total {p : Program ops} (h : c.Implements p) : c.Total :=
  fun x => ⟨p.runOracle x, h x⟩

theorem Implements.interact_eq {p : Program ops} (h : c.Implements p) (x : List Bool) :
    c.interact h.total x = p.runOracle x :=
  (interact_spec h.total x).unique (h x)

/-- Every prefix is observed once, including the prefix before any reply. -/
def traceWork (c : Controller ops) (x : List Bool) (rs : List (List Bool)) : Nat :=
  ((List.range (rs.length + 1)).map fun i => c.gates (encodeTuple (x :: rs.take i)).length).sum

def traceGates (c : Controller ops) (x : List Bool) (rs : List (List Bool)) : List Fixed.Gate :=
  (List.range (rs.length + 1)).flatMap fun i =>
    (c.logic (encodeTuple (x :: rs.take i)).length).schedule.expand

theorem traceWork_exact (c : Controller ops) (x : List Bool) (rs : List (List Bool)) :
    c.traceWork x rs = (c.traceGates x rs).length := by
  unfold traceWork traceGates
  induction List.range (rs.length + 1) with
  | nil => rfl
  | cons i is ih =>
    simp only [List.map_cons, List.sum_cons, List.flatMap_cons, List.length_append, ih]
    rw [gates_exact]

theorem reference_work (p : Program ops) (x : List Bool) (rs : List (List Bool)) :
    (compile p).traceWork x rs =
      ((List.range (rs.length + 1)).map fun i =>
        let n := (encodeTuple (x :: rs.take i)).length
        bits p n * (4 * (2 ^ n - 1))).sum := by
  simp only [traceWork, compile_gates]

end SigabaNeo.Circuit.Controller

namespace SigabaNeo.Submission
open Cslib
variable {P : Primitive} {R : Registry} {u : Submission P R}

/-- The joint law of the physical controller and its oracle state is the
law used in the requirements, for the same oracle and starting state. -/
theorem Realized.runWith (h : u.Realized) (κ : Nat) (a : P.Alg)
    {σ : Type} (o : Fin u.oracle.ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) :
    ProbOracleComp.runWith o ((u.controllers κ a).interact (h κ a).total x) s =
      (u.program κ a).runWith o x s := by
  rw [(h κ a).interact_eq]
  rfl

end SigabaNeo.Submission
