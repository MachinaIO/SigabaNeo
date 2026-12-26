import SigabaNeoStd.Lattices.RingLWE.Parameters

namespace SigabaNeo.Lattices

open SigabaNeo.Lattices.RingLWE in
/-- Search RingLWE: search Module-LWE (`SearchModuleLWE`) at rank `1`. -/
sigaba assumption SearchRingLWE where
  slots
    p : Params
  alias SearchModuleLWE
    p := p.toModule

end SigabaNeo.Lattices
