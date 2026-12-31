import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBarrier
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixHeaderLaunch

/-!
# The two parameter loads before the barrier at the launch

Instruction 1274 reads argument 8 of the launch, the constant 1024, and instruction
1275 reads argument 7, the row count.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {rows inner cols count : ℕ} {acc : Bool} {left right dst add : ℕ}
  {heap : List Alloc} {R : WriteSet}

/-- The word count that instruction 1274 reads. -/
theorem wordsLoad (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R
      ((launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel)
      (.sp .param) 8 2359296 1024 :=
  scalar ro t (k := 8) (by decide) rfl (by decide)

/-- The row count that instruction 1275 reads. -/
theorem rowsLoad (ro : ∀ n j, R (.byte n none j)) (t : Id rows cols count)
    (hr : rows < 2^64) :
    Load ((machine rows inner cols count acc left right dst add heap).env t) R
      ((launch rows inner cols count acc left right dst add heap).init raw_matrix_mul_kernel)
      (.sp .param) 8 2097152 rows :=
  scalar ro t (k := 7) (by decide) rfl hr

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product
