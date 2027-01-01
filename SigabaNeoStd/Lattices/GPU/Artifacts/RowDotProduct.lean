import SigabaNeoStd.GPU.PTX.EntryText

/-! Verbatim entry of the original multi-entry module with its original target header. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def RowDotProductText : String :=
  ptx_entry "lattice_bgv_ks_mul_rns64" from (include_str ".." / "cuda" / "generated" / "lattice_ir_abi_v1.ptx")

def rowDotProductArt : Artifact := ⟨"lattice_bgv_ks_mul_rns64", RowDotProductText.toUTF8⟩

end SigabaNeo.Lattices.GPU
