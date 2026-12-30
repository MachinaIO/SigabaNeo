import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsSelectText : String := include_str ".." / "cuda" / "generated" / "rns_select.clean.ptx"

def rnsSelectArt : Artifact := ⟨"bgv_rns_select", RnsSelectText.toUTF8⟩

end SigabaNeo.Lattices.GPU
