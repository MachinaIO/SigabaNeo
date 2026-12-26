import SigabaNeoDSL.Tests.Examples

namespace SigabaNeo.Tests.Submission

open SigabaNeo SigabaNeo.DSL SigabaNeo.DSL.Tests

sigaba assumption NoSettings where
  decision (real : Bool) :=
    send real

end SigabaNeo.Tests.Submission
