import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def MultiplyMonomialText : String := include_str ".." / "cuda" / "generated" / "multiply_monomial.clean.ptx"

def multiplyMonomialArt : Artifact := ⟨"tfhe_multiply_monomial", MultiplyMonomialText.toUTF8⟩

end SigabaNeo.Lattices.GPU
