import SigabaNeoDSL.Tests.ToyLWE

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

sigaba assumption SquareToyLWE where
  slots
    k : ℕ
    q : ℕ
  alias ToyLWE
    k := k
    m := k
    q := q

end SigabaNeo.DSL.Tests
