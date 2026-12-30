import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RnsNegacyclicMulText : String := include_str ".." / "cuda" / "generated" / "rns_negacyclic_mul.clean.ptx"

def rnsNegacyclicMulArt : Artifact := ⟨"bgv_rns_negacyclic_mul", RnsNegacyclicMulText.toUTF8⟩

end SigabaNeo.Lattices.GPU
