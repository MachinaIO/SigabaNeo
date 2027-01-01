import SigabaNeoStd.GPU.PTX.EntryText

/-! Verbatim entry of the original multi-entry module with the original target header and shared declaration. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def TableModUpText : String :=
  ptx_entry "lattice_rns_mod_up_64" from (include_str ".." / "cuda" / "generated" / "lattice_ir_abi_v1.ptx")

def tableModUpArt : Artifact := ⟨"lattice_rns_mod_up_64", TableModUpText.toUTF8⟩

end SigabaNeo.Lattices.GPU
