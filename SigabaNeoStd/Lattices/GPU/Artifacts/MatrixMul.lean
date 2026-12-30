import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def MatrixMulText : String := include_str ".." / "cuda" / "generated" / "matrix_mul.clean.ptx"

def matrixMulArt : Artifact := ⟨"tfhe_matrix_mul", MatrixMulText.toUTF8⟩

end SigabaNeo.Lattices.GPU
