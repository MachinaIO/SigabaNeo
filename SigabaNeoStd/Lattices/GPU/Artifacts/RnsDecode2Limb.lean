import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsDecode2LimbText : String := include_str ".." / "cuda" / "generated" / "rns_decode_2limb.clean.ptx"

def rnsDecode2LimbArt : Artifact := ⟨"bgv_rns_decode_2limb", RnsDecode2LimbText.toUTF8⟩

end SigabaNeo.Lattices.GPU
