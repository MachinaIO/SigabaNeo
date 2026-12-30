import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsBaseLiftText : String := include_str ".." / "cuda" / "generated" / "rns_base_lift.clean.ptx"

def rnsBaseLiftArt : Artifact := ⟨"bgv_rns_base_lift", RnsBaseLiftText.toUTF8⟩

end SigabaNeo.Lattices.GPU
