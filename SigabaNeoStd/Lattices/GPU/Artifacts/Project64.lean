import SigabaNeoStd.GPU.ABI

/-! nvcc output with the native mxx matrix argument layout. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def Project64Text : String := include_str ".." / "cuda" / "generated" / "project64.ptx"

def project64Art : Artifact := ⟨"_Z34raw_modulus_conversion_rows_kernelImEv13RawCrtSourcesS0_PK25ModulusConversionMetadatammmmb", Project64Text.toUTF8⟩

end SigabaNeo.Lattices.GPU
