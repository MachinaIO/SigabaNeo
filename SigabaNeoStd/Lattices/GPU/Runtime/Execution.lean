import SigabaNeoStd.Lattices.GPU.Runtime.ArithmeticCircuits
import SigabaNeoStd.Lattices.GPU.Runtime.ConversionCircuits
import SigabaNeoStd.Lattices.GPU.Runtime.Distributions
import SigabaNeoStd.Lattices.GPU.Runtime.Tile

/-! # Certified entries of runtime.ptx

For each runtime operation, `correct` gives the bytes returned by the
decoded entry. Its `kernel_correct` theorem proves execution and refinement
of one fixed circuit for all input data and all random tapes at that shape.
The four samplers also prove `distribution` for observations of the tape and
the complete PTX reply. `Tile` supplies the five array launches used by the
submission controller. See `docs/GPU.md` for details. -/
