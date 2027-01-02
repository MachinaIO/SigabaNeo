import SigabaNeoStd.GPU.PTX.EntryText

/-! # The complete sampler module

The digest makes the module a Lake dependency of all the decoder proofs.
`check_mp12_gpu.py --write-ptx` updates it along with the PTX. The catalog
check separately compares each literal to the entry in the file on disk.

SHA256 a5c929392307dbd8e90d513748d094c6c36e804f6c362c5daa78b19ca89e4eb1
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

macro "mp12_source" : term =>
  return Lean.quote (include_str ".." / "cuda" / "generated" / "mp12.ptx" : String)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled
