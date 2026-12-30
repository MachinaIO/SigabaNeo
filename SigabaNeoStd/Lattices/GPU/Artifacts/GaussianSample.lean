import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def GaussianSampleText : String := include_str ".." / "cuda" / "generated" / "gaussian_sample.clean.ptx"

def gaussianSampleArt : Artifact := ⟨"tfhe_gaussian_sample", GaussianSampleText.toUTF8⟩

end SigabaNeo.Lattices.GPU
