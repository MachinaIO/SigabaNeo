import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsCenteredLiftModText : String := include_str ".." / "cuda" / "generated" / "rns_centered_lift_mod.clean.ptx"

def rnsCenteredLiftModArt : Artifact := ⟨"bgv_rns_centered_lift_mod", RnsCenteredLiftModText.toUTF8⟩

end SigabaNeo.Lattices.GPU
