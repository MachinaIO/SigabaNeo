import SigabaNeoDSL.Tests.Submission.AnyProduct
import SigabaNeoStd.Circuit.Examples.PolyMulCosts

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests
open SigabaNeo.Circuit.Examples.PolyMul
open SigabaNeo.Circuit.Direct

sigaba submission Schoolbook : AnyProduct where
  implementation := schoolbook
  circuits := Compiler.standard
  nandCosts := [("Mul", schoolbookCost)]
  nandParameters := productParameters
  Trivial assumes nothing
  proof
    nandCosts := .single (fun _ ↦ rfl) schoolbook_work
    realized := Compiler.standard_correct schoolbook schoolbook_supported (by decide)
    Trivial := fun _ _ _ _ _ => trivial

end SigabaNeo.Tests.Submission
