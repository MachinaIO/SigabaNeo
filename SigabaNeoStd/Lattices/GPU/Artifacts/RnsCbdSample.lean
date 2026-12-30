import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsCbdSampleText : String := include_str ".." / "cuda" / "generated" / "rns_cbd_sample.clean.ptx"

def rnsCbdSampleArt : Artifact := ⟨"bgv_rns_cbd_sample", RnsCbdSampleText.toUTF8⟩

end SigabaNeo.Lattices.GPU
