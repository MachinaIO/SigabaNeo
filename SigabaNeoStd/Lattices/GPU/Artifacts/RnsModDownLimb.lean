import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsModDownLimbText : String := include_str ".." / "cuda" / "generated" / "rns_mod_down_limb.clean.ptx"

def rnsModDownLimbArt : Artifact := ⟨"bgv_rns_mod_down_limb", RnsModDownLimbText.toUTF8⟩

end SigabaNeo.Lattices.GPU
