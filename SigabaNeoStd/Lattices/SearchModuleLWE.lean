import SigabaNeoStd.Lattices.ModuleLWE.Parameters

namespace SigabaNeo.Lattices

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM

open SigabaNeo.Lattices.ModuleLWE in
open SigabaNeo.DSL in
/-- **Search Module-LWE**: recover the secret `s` (as `encodeSecret s`) from `(A, A·s + e)`. -/
sigaba assumption SearchModuleLWE where
  slots
    p : Params
  search :=
    s ← secretLaw p
    A ← $ Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q)
    e ← errorLaw p
    send (Cslib.Crypto.ModuleLWE.encodeSample (A, Cslib.Crypto.ModuleLWE.sample A s e))
    w ← receive
    return w = encodeSecret s

end SigabaNeo.Lattices
