import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsScaleText : String := include_str ".." / "cuda" / "generated" / "rns_scale.clean.ptx"

def rnsScaleArt : Artifact := ⟨"bgv_rns_scale", RnsScaleText.toUTF8⟩

end SigabaNeo.Lattices.GPU
