import FE.Tests.Functions

namespace AdvancedCryptography.Tests.FunctionalEncryption

open SigabaNeo SigabaNeo.DSL SigabaNeo.Primitives

sigaba problem GrowingPostKeysFE : FE where
  publicKey := true
  pre := .zero
  post := .growth growth(2 ^ κ)
  Msg := Bool
  Out := Bool
  Func := functions κ
  implementation := ?
  correctness.t := growth(2 ^ κ)
  indistinguishability.t := growth(2 ^ κ)
  sublinearCompactness.γ := half
  sublinearCompactness.d := 1

end AdvancedCryptography.Tests.FunctionalEncryption
