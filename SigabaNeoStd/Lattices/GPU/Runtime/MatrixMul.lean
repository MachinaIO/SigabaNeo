import SigabaNeoStd.Lattices.GPU.Runtime.Dense
import SigabaNeoStd.Lattices.GPU.Runtime.Strided
import SigabaNeoStd.Lattices.GPU.Runtime.GadgetColumn

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

/-- Output of the requested product in row-major CRT order. -/
def value (v : Input) : Form → ℕ → ℕ
  | .dense f => f.value v
  | .strided f => f.value v
  | .gadget f => f.value v

/-- All layouts of the same `matrix_mul` binary, including both dense modes. -/
theorem correct (v : Input) (f : Form) (h : Valid v f) (fit : (v.call f).Fits) :
    (v.call f).Correct matrixMulArt (value v f) := by
  cases f with
  | dense _ => exact Dense.correct h fit
  | strided _ => exact Strided.correct h fit
  | gadget _ => exact Gadget.correct h fit

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul
