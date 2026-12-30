import SigabaNeoStd.GPU.PTX.EntryText

/-! Verbatim entry of the original multi-entry module with its original target header. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def MatrixNegText : String :=
  ptx_entry "mxx_matrix_neg_rns64" from (include_str ".." / "cuda" / "generated" / "lattice_ir_abi_v1.ptx")

def matrixNegArt : Artifact := ⟨"mxx_matrix_neg_rns64", MatrixNegText.toUTF8⟩

end SigabaNeo.Lattices.GPU
