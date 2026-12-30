import SigabaNeoStd.GPU.ABI

/-! nvcc output of the ABI adapter for the mxx evaluation-slot permutation. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def AutomorphismText : String := include_str ".." / "cuda" / "generated" / "automorphism.ptx"

def automorphismArt : Artifact := ⟨"mxx_ring_automorphism", AutomorphismText.toUTF8⟩

end SigabaNeo.Lattices.GPU
