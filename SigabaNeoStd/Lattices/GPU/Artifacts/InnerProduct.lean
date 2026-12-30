import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def InnerProductText : String := include_str ".." / "cuda" / "generated" / "inner_product.clean.ptx"

def innerProductArt : Artifact := ⟨"tfhe_inner_product", InnerProductText.toUTF8⟩

end SigabaNeo.Lattices.GPU
