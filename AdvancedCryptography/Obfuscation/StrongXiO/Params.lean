import SigabaNeoDSL
import SigabaNeoStd.Crypto.BooleanCircuit

/-! Problem parameters for strong XiO. -/

namespace SigabaNeo.Primitives.StrongXiO

open SigabaNeo.Crypto

/-- At each security parameter the problem fixes the source descriptions, the circuits
they represent and the output format. The output encoding can include padding. -/
structure Params where
  n : ℕ
  m : ℕ
  Desc : Type
  [hasBits : DSL.HasBits Desc]
  circuit : Desc → BooleanCircuit n m
  width : ℕ
  width_pos : 0 < width
  decode : BitVec width → Option (BooleanCircuit n m)

attribute [instance] Params.hasBits

end SigabaNeo.Primitives.StrongXiO
