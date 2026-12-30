import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def TransposeText : String := include_str ".." / "cuda" / "generated" / "transpose.clean.ptx"

def transposeArt : Artifact := ⟨"tfhe_transpose", TransposeText.toUTF8⟩

end SigabaNeo.Lattices.GPU
