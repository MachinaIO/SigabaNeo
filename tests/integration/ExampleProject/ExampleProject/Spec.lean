import SigabaNeoDSL.Tests.Examples
import ExampleProject.Parameters

namespace ExampleProject
open SigabaNeo.DSL.Tests

-- The DSL's teaching primitive has two trivial requirements and one real cost obligation.
sigaba problem Fixed : Example where
  Msg := Message
  implementation := ?
  cost Echo := ?

end ExampleProject
