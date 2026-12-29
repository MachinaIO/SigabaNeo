import SigabaNeoStd.Circuit.Interaction
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import SigabaNeoDSL.Tests.Submission.Immediate
import SigabaNeoStd.Circuit.Examples.Compose
import SigabaNeoStd.Tests.Submission.CheckedIdle
import SigabaNeoStd.Circuit.Direct.Basic

namespace SigabaNeo.Tests.Submission
open SigabaNeo.DSL.Tests Circuit
open Cslib

-- A custom, gate-free implementation of the empty answer. No table is needed.
def silent : Controller 0 where
  width _ := (eventCode (Sum.inl [] : Event 0)).log2 + 1
  logic _ := .bind (.const ⟨BitVec.ofNat _ (eventCode (Sum.inl [] : Event 0))⟩)
    (.ret (.cons (.wire .here) .nil))
  deterministic _ := rfl

theorem silent_ok (k : Nat) (a : Fast.Alg) :
    silent.Implements (Immediate.data.program k a) := by
  intro x
  cases a
  change silent.Executes [x] (.pure [])
  apply Controller.Executes.done
  let u := eventCode (Sum.inl [] : Event 0)
  change (BitVec.ofNat (u.log2 + 1 + 1) u).toNat = u
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  exact Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))

-- Two implementations of the very same program have different physical costs.
example : CheckedIdle.data.circuit = Immediate.data.circuit := rfl
example : CheckedIdle.data.Realized := CheckedIdle.1.1.2.2
example (κ : Nat) : (CheckedIdle.data.network κ "Echo").work = 1 := rfl
example (κ : Nat) : (Immediate.data.network κ "Echo").work = 0 := rfl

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

example : (Direct.Block.add 8).work = 68 := rfl
example : (Direct.Block.add (10^50)).work = 5 + (10^50-1)*9 := by
  rw [Direct.Block.add_work]
  decide

end SigabaNeo.Tests.Submission
