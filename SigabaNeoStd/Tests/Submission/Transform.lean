import SigabaNeoDSL.Tests.Submission.AnyProduct
import SigabaNeoStd.Circuit.Examples.PolyMulCosts

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests
open SigabaNeo.Circuit.Examples.PolyMul
open SigabaNeo.Circuit.Direct

sigaba submission Transform : AnyProduct where
  implementation := ntt
  circuits := Compiler.standard
  nandCosts := [("Mul", nttCost)]
  nandParameters := productParameters
  Trivial assumes nothing
  proof
    nandCosts := .single (fun _ ↦ rfl) ntt_work
    realized := Compiler.standard_correct ntt ntt_supported (by decide)
    Trivial := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
