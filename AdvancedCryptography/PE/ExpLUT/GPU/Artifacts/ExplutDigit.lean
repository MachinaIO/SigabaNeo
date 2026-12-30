import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_explut_gpu.py --rebuild` to reproduce. -/
namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo.Hardware

def ExplutDigitText : String := include_str ".." / "cuda" / "generated" / "explut_digit.ptx"

def explutDigitArt : Artifact := ⟨"explut_digit_mul", ExplutDigitText.toUTF8⟩

end AdvancedCryptography.ExpLUT.GPU
