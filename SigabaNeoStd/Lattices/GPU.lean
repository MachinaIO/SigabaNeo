import SigabaNeoStd.Lattices.GPU.Circuit.Arithmetic
import SigabaNeoStd.Lattices.GPU.Circuit.Automorphism
import SigabaNeoStd.Lattices.GPU.Circuit.Basis
import SigabaNeoStd.Lattices.GPU.Circuit.Binomial
import SigabaNeoStd.Lattices.GPU.Circuit.BinomialLaw
import SigabaNeoStd.Lattices.GPU.Circuit.ByteViews
import SigabaNeoStd.Lattices.GPU.Circuit.Concat
import SigabaNeoStd.Lattices.GPU.Circuit.Gadget
import SigabaNeoStd.Lattices.GPU.Circuit.Gather
import SigabaNeoStd.Lattices.GPU.Circuit.Matrix
import SigabaNeoStd.Lattices.GPU.Circuit.MatrixProduct
import SigabaNeoStd.Lattices.GPU.Circuit.Negacyclic
import SigabaNeoStd.Lattices.GPU.Circuit.Project
import SigabaNeoStd.Lattices.GPU.Circuit.Residue
import SigabaNeoStd.Lattices.GPU.Circuit.RowDotProduct
import SigabaNeoStd.Lattices.GPU.Circuit.Select
import SigabaNeoStd.Lattices.GPU.Circuit.Strided
import SigabaNeoStd.Lattices.GPU.Circuit.Switching
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Binary
import SigabaNeoStd.Lattices.GPU.Circuit.Tiles.Preimage
import SigabaNeoStd.Lattices.GPU.Circuit.Uniform
import SigabaNeoStd.Lattices.GPU.Circuit.UniformLaw
import SigabaNeoStd.Lattices.GPU.Circuit.WordOps

/-! # CUDA implementations of lattice primitives

Import an individual circuit module for a smaller proof closure. The
CUDA catalog maps each shared IR identifier to the public certificate
and, for randomized primitives, the equality of output distributions.
See `docs/GPU.md` for the launch models, codecs and replay procedure. -/
