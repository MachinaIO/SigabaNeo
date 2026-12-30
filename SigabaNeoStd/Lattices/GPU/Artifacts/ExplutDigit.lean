import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def ExplutDigitText : String := include_str ".." / "cuda" / "generated" / "explut_digit.ptx"

def explutDigitArt : Artifact := ⟨"explut_digit_mul", ExplutDigitText.toUTF8⟩

end SigabaNeo.Lattices.GPU
