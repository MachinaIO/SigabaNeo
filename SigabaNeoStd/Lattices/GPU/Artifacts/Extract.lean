import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def ExtractText : String := include_str ".." / "cuda" / "generated" / "extract.clean.ptx"

def extractArt : Artifact := ⟨"tfhe_extract", ExtractText.toUTF8⟩

end SigabaNeo.Lattices.GPU
