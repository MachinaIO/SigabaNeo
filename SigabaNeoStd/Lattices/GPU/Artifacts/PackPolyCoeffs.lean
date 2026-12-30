import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def PackPolyCoeffsText : String := include_str ".." / "cuda" / "generated" / "pack_poly_coeffs.clean.ptx"

def packPolyCoeffsArt : Artifact := ⟨"tfhe_pack_poly_coeffs", PackPolyCoeffsText.toUTF8⟩

end SigabaNeo.Lattices.GPU
