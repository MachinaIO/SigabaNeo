import SigabaNeoStd.Lattices.GPU.Trapdoor.Accumulator
import SigabaNeoStd.Lattices.GPU.Trapdoor.Ballot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Assess
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Law
import SigabaNeoStd.Lattices.GPU.Trapdoor.Decision
import SigabaNeoStd.Lattices.GPU.Trapdoor.Reduction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Dot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Wide
import SigabaNeoStd.Lattices.Trapdoor.MP12.DoubleCRT

/-!
# Gaussian gadget trapdoors on finite CUDA word tapes

`Shape` describes the ordered double-CRT basis and the sampling budgets.
`Compiled.Launch` builds the key, proposal, refinement and correction launches.
All entries come from one module. The same NTT and matrix kernels serve both
controllers. `trapdoorSample_device` and `preimageSample_device` certify
the complete host schedules against the corresponding fixed subcircuits.
The centre, cutoff and reduction lemmas are independent of the
choice of public primes.
-/
