import SigabaNeoDSL.Tests.Submission.Sized
import SigabaNeoDSL.Tests.Submission.ItsAlias
import SigabaNeoDSL.Tests.Submission.EchoOracle

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

sigaba problem SizedProblem : Sized where
  payload := fun n => Fin (n+1)
  tag := 2
  implementation := ?
  assumptions
    First := NoSettings
      strength growth(2 ^ κ)
    Second := ItsAlias
      strength growth(2 ^ κ)
  oracles
    FirstOracle := EchoOracle
    Configured := RandomOracle
      ℓ := fun _ => 32
    LastOracle := EchoOracle

end SigabaNeo.Tests.Submission
