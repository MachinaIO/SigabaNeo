import SigabaNeoStd.GPU.Family
import SigabaNeoStd.Lattices.GPU.Runtime.Gaussian
import SigabaNeoStd.Lattices.GPU.Runtime.Execution
import SigabaNeoStd.Lattices.GPU.Runtime.Components
import SigabaNeoStd.Lattices.GPU.Runtime.CUDA
import SigabaNeoStd.GPU.Staged.Wiring
import SigabaNeoStd.Lattices.GPU.Trapdoor

/-! # Lattice CUDA implementations

Runtime and Trapdoor certify the fixed subcircuits. A submission claim
requires a separate certificate for all indices of the selected submission
and the current runtime images. See `docs/GPU.md` for the audit interface. -/
