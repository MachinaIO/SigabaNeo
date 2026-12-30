import SigabaNeoStd.GPU.ABI

/-! nvcc output with the native mxx matrix argument layout. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def Project32Text : String := include_str ".." / "cuda" / "generated" / "project32.ptx"

def project32Art : Artifact := ⟨"_Z34raw_modulus_conversion_rows_kernelIjEv13RawCrtSourcesS0_PK25ModulusConversionMetadatammmmb", Project32Text.toUTF8⟩

end SigabaNeo.Lattices.GPU
