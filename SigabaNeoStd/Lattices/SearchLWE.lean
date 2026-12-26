import SigabaNeoStd.Lattices.LWE.Parameters

namespace SigabaNeo.Lattices

open Cslib Cslib.Crypto Cslib.Probability

open SigabaNeo.Lattices.LWE in
/-- Search LWE: search Module-LWE (`SearchModuleLWE`) at ring degree `1`. -/
sigaba assumption SearchLWE where
  slots
    p : Params
  alias SearchModuleLWE
    p := p.toModule

end SigabaNeo.Lattices
