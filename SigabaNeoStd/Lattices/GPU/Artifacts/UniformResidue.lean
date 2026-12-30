import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def UniformResidueText : String := include_str ".." / "cuda" / "generated" / "tfhe_uniform_residue.ptx"

def uniformResidueArt : Artifact := ⟨"tfhe_uniform_residue", UniformResidueText.toUTF8⟩

end SigabaNeo.Lattices.GPU
