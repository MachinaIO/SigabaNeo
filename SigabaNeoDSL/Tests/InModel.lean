import SigabaNeoDSL.Tests.KeyedHash
import SigabaNeoDSL.Tests.Consumer

namespace SigabaNeo.DSL.Tests

open SigabaNeo SigabaNeo.DSL

sigaba problem InModel : Consumer where
  implementation := ?
  oracles
    Token := KeyedHash
      δ := 1
      t := growth(κ ^ 2)

example : InModel.oracles = [KeyedHash 1 (growth(κ ^ 2))] := rfl

end SigabaNeo.DSL.Tests
