import SigabaNeoStd.GPU.ABI

/-! nvcc output with the native mxx matrix argument layout. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def CopyBatchText : String := include_str ".." / "cuda" / "generated" / "copy.ptx"

def copyBatchArt : Artifact := ⟨"raw_matrix_copy_batch_kernel", CopyBatchText.toUTF8⟩

end SigabaNeo.Lattices.GPU
