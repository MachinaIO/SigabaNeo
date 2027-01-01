import SigabaNeoStd.GPU.PTX.EntryText

/-! Verbatim entry of the original multi-entry module with its original target header. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def MatrixAddText : String :=
  ptx_entry "lattice_matrix_add_rns64" from (include_str ".." / "cuda" / "generated" / "lattice_ir_abi_v1.ptx")

def matrixAddArt : Artifact := ⟨"lattice_matrix_add_rns64", MatrixAddText.toUTF8⟩

end SigabaNeo.Lattices.GPU
