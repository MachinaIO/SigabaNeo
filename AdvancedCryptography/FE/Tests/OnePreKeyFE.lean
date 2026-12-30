import FE.Tests.Functions

namespace AdvancedCryptography.Tests.FunctionalEncryption

open SigabaNeo SigabaNeo.DSL SigabaNeo.Primitives

sigaba problem OnePreKeyFE : FE where
  publicKey := false
  pre := .aprioriConst 1
  post := .zero
  Msg := Bool
  Out := Bool
  Func := functions κ
  implementation := ?
  correctness.t := growth(2 ^ κ)
  indistinguishability.t := growth(2 ^ κ)
  sublinearCompactness.γ := half
  sublinearCompactness.d := 1

end AdvancedCryptography.Tests.FunctionalEncryption
