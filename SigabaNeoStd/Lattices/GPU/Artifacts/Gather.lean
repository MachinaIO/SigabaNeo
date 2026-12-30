import SigabaNeoStd.GPU.ABI

/-! nvcc output with the native mxx matrix argument layout. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def GatherText : String := include_str ".." / "cuda" / "generated" / "gather.ptx"

def gatherArt : Artifact := ⟨"raw_matrix_column_gather_kernel", GatherText.toUTF8⟩

end SigabaNeo.Lattices.GPU
