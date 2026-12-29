import SigabaNeoStd.Circuit.Direct.Controller
import SigabaNeoDSL.Tests.Submission.Fast

namespace SigabaNeo.Tests.Submission
open SigabaNeo.Circuit Direct

def echoFirst : Implementation where
  name := "first bit"
  buffers := [⟨"x",1,1⟩]
  algorithms := [{name := "Echo", inputs := ["x"], outputs := ["x"], body := .seq []}]

-- A one-bit output has event code 8 or 12. The only varying bit is bit 2.
-- The first data bit sits after the tag in the framed input.
def echoDriver : Driver where
  width _ := 3
  logic _ := .wires fun i => if i = 2 then .input 1 else .lit (i = 3)

theorem echo_ok (k : Nat) (a : Fast.Alg) :
    (echoDriver.controller (ops := 0)).Implements ⟨echoFirst,(Fast.sig a).name,k⟩ := by
  cases a
  intro x
  have h : (⟨echoFirst,"Echo",k⟩ : Program 0).runOracle x = .pure [x.headD false] := by
    have sh : Program.shapes echoFirst k ["x"] = [(1,1)] := rfl
    have input : Program.wordIn [(1,1)] x = [[(x.headD false).toNat]] := by
      cases x with
      | nil => rfl
      | cons b xs => cases b <;> rfl
    have buf : echoFirst.buffer? "x" = some ⟨"x",1,1⟩ := rfl
    have alg : echoFirst.algorithm? "Echo" = some ⟨"Echo",["x"],["x"],.seq []⟩ := rfl
    have size : Size.eval k (echoFirst.sizeEnv k) 1 = 1 := rfl
    have bod : echoFirst.body ⟨"Echo",["x"],["x"],.seq []⟩ = .seq [] := rfl
    simp only [Program.runOracle, alg, sh, input, Implementation.run]
    have bufs : echoFirst.buffers = [⟨"x",1,1⟩] := rfl
    cases x.headD false <;>
      simp [buf, bufs, List.lookup, size, bod, Node.run.eq_2, Node.runAll, Store.get, Store.put,
        Program.wordOf, Component.bitsBE, guardM, List.range_succ, OptionT.run_pure]
  change (echoDriver.controller (ops := 0)).Executes [x] ((⟨echoFirst,"Echo",k⟩ : Program 0).runOracle x)
  rw [h]
  apply Driver.done
  have hs : (encodeTuple [x]).getD 1 false = x.headD false := by cases x <;> rfl
  generalize he : x.headD false = b at *
  constructor
  · change _ < 2^4
    cases b <;> decide
  · intro i hi
    change i < 4 at hi
    interval_cases i <;> cases b <;> first | rfl | exact hs

sigaba submission FirstBit : Fast where
  implementation := echoFirst
  controllers := fun _ _ => echoDriver.controller
  Simple assumes nothing
  Other assumes nothing
  proof
    realized := echo_ok
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

example : FirstBit.data.Realized := FirstBit.1.1.2.2
example (k n : Nat) (a : Fast.Alg) : (FirstBit.data.controllers k a).gates n = 0 :=
  Driver.gates echoDriver n

end SigabaNeo.Tests.Submission
