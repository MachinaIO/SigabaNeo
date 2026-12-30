import SigabaNeoStd.GPU.PTX.EntryText

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def LiftText : String :=
  ptx_entry "tfhe_lift" from (include_str ".." / "cuda" / "generated" / "tfhe_words.ptx")

def liftArt : Artifact := ⟨"tfhe_lift", LiftText.toUTF8⟩

end SigabaNeo.Lattices.GPU
