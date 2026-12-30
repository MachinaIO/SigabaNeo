import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def GadgetDecomposeText : String := include_str ".." / "cuda" / "generated" / "gadget_decompose.clean.ptx"

def gadgetDecomposeArt : Artifact := ⟨"tfhe_gadget_decompose", GadgetDecomposeText.toUTF8⟩

end SigabaNeo.Lattices.GPU
