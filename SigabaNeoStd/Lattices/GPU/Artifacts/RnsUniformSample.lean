import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsUniformSampleText : String := include_str ".." / "cuda" / "generated" / "rns_uniform_sample.clean.ptx"

def rnsUniformSampleArt : Artifact := ⟨"bgv_rns_uniform_sample", RnsUniformSampleText.toUTF8⟩

end SigabaNeo.Lattices.GPU
