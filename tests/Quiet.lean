import SigabaNeoStd.Circuit.Interaction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import SigabaNeoDSL.Tests.Submission.Immediate
import SigabaNeoStd.Circuit.Examples.Compose
import SigabaNeoStd.Circuit.Direct.Count

namespace SigabaNeo.Tests.Submission
open SigabaNeo.DSL.Tests Circuit
open Cslib

-- A custom, gate-free implementation of the empty answer. No table is needed.
def silent : Controller 0 where
  width _ := (Encodable.encode (Sum.inl [] : Event 0)).log2 + 1
  logic _ := .bind (.const ⟨BitVec.ofNat _ (Encodable.encode (Sum.inl [] : Event 0))⟩)
    (.ret (.cons (.wire .here) .nil))
  deterministic _ := rfl

theorem silent_ok (k : Nat) (a : Fast.Alg) :
    silent.Implements (Immediate.data.program k a) := by
  intro x
  cases a
  change silent.Executes [x] (.pure [])
  apply Controller.Executes.done
  let u := Encodable.encode (Sum.inl [] : Event 0)
  change (BitVec.ofNat (u.log2 + 1 + 1) u).toNat = u
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

sigaba submission Quiet : Fast where
  implementation := idleCircuit
  controllers := fun _ _ => silent
  Simple assumes nothing
  Other assumes nothing
  proof
    realized := silent_ok
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

example : Quiet.data.Realized := Quiet.1.1.2.2
example (k n : Nat) (a : Fast.Alg) : (Quiet.data.controllers k a).gates n = 0 := rfl

example (k : Nat) (a : Fast.Alg) (x : List Bool) (rs : List (List Bool)) :
    (Quiet.data.controllers k a).traceWork x rs = 0 := by
  change silent.traceWork _ _ = 0
  have zero (n : Nat) : silent.gates n = 0 := rfl
  simp [Controller.traceWork, zero]

-- No alternate terminal output can share the same interaction certificate.
example (h : List (List Bool)) (x y : List Bool)
    (hx : silent.Executes h (.pure x)) (hy : silent.Executes h (.pure y)) : x = y := by
  cases hx.unique hy
  rfl

-- History lengths count the input and replies with framing, never outgoing queries.
example (xs : List (List Bool)) :
    (encodeTuple xs).length = (xs.map fun w => 2 * w.length + 1).sum :=
  Turing.MultiTapeTM.length_encList Turing.MultiTapeTM.encBits xs

example (c : Controller 1) :
    c.traceWork [true, false, true] [[false], [true, true]] =
      c.gates 7 + c.gates 10 + c.gates 15 := by
  rw [Nat.add_assoc]
  change c.gates 7 + (c.gates 10 + (c.gates 15 + 0)) = _
  rfl

-- A concrete controller, independent of the source, is required in the premise.
example (σ : Type) (o : Fin 1 × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) (a : Process 1) (c : Controller 1)
    (hc : c.Implements Examples.advP) (ha : c.Executes [x] a) :
    ProbOracleComp.runWith o a s = Examples.advP.runWith o x s :=
  Controller.joint hc o x s a ha

example (k n : Nat) (a : Fast.Alg) : (Immediate.data.controllers k a).gates n = 0 := rfl

example (k : Nat) (a : Fast.Alg) : Direct.Implements (Immediate.data.program k a) := by
  cases a
  rfl

example : (Direct.Block.add 8).work = 68 := rfl
example : (Direct.Block.add (10^50)).work = 5 + (10^50-1)*9 := by
  rw [Direct.Block.add_work]
  decide

end SigabaNeo.Tests.Submission
