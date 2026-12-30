import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RowSelectSumText : String := include_str ".." / "cuda" / "generated" / "row_select_sum.clean.ptx"

def rowSelectSumArt : Artifact := ⟨"tfhe_row_select_sum", RowSelectSumText.toUTF8⟩

end SigabaNeo.Lattices.GPU
