import SigabaNeoDSL.Tests.Submission.Fast

namespace SigabaNeo.Tests.Submission
open SigabaNeo.Circuit Direct

def echoFirst : Implementation where
  name := "first bit"
  buffers := [⟨"x",1,1⟩]
  algorithms := [{name := "Echo", inputs := ["x"], outputs := ["x"], body := .seq []}]

sigaba submission FirstBit : Fast where
  implementation := echoFirst
  nandCosts := [("Echo", 0)]
  Simple assumes nothing
  Other assumes nothing
  proof
    nandCosts := .single (fun _ ↦ rfl) (fun _ ↦ rfl)
    Simple := fun _ _ _ _ _ => trivial
    Other := fun _ _ _ _ _ => trivial

example : FirstBit.data.Realized := FirstBit.1.1.2.2
example (k : Nat) : (FirstBit.data.network k "Echo").work = 0 := rfl
example (k : Nat) (x : List Bool) :
    (FirstBit.data.network k "Echo").interact (FirstBit.data.program k .Echo) x =
      .pure [x.headD false] := by
  rw [show (FirstBit.data.network k "Echo").interact (FirstBit.data.program k .Echo) =
    (FirstBit.data.program k .Echo).runOracle from FirstBit.1.1.2.2 k "Echo"]
  change (⟨echoFirst,"Echo",k⟩ : Program 0).runOracle x = _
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
      Program.wordOf, Component.bitsBE, guardM, List.range_succ, OptionT.run_pure] <;> rfl

end SigabaNeo.Tests.Submission
