import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def ModulusSwitchText : String := include_str ".." / "cuda" / "generated" / "modulus_switch.clean.ptx"

def modulusSwitchArt : Artifact := ⟨"tfhe_modulus_switch", ModulusSwitchText.toUTF8⟩

end SigabaNeo.Lattices.GPU
