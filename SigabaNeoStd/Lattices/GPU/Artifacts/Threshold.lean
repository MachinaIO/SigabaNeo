import SigabaNeoStd.GPU.PTX.EntryText

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def ThresholdText : String :=
  ptx_entry "tfhe_threshold" from (include_str ".." / "cuda" / "generated" / "tfhe_words.ptx")

def thresholdArt : Artifact := ⟨"tfhe_threshold", ThresholdText.toUTF8⟩

end SigabaNeo.Lattices.GPU
