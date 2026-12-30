import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_explut_gpu.py --rebuild` to reproduce. -/
namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo.Hardware

def ExplutCoinText : String := include_str ".." / "cuda" / "generated" / "explut_coin.ptx"

def explutCoinArt : Artifact := ⟨"explut_coin_tile", ExplutCoinText.toUTF8⟩

end AdvancedCryptography.ExpLUT.GPU
