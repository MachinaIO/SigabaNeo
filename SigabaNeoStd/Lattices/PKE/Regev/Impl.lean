import SigabaNeoStd.Graph.Ops.Uniform
import SigabaNeoStd.Lattices.PKE.Regev.Impl.CBD
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MatVec
import SigabaNeoStd.Lattices.PKE.Regev.Impl.TMatVec
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MaskDot
import SigabaNeoStd.Lattices.PKE.Regev.Impl.Decrypt
import SigabaNeoStd.Graph.Ops.Pack
import SigabaNeoStd.Graph.Ops.Unpack
import SigabaNeoStd.Graph.Ops.Frame
import SigabaNeoStd.Graph.Ops.Const
import SigabaNeoStd.Graph.Ops.PortRead
import SigabaNeoStd.Graph.Ops.PortWrite
import SigabaNeoStd.Lattices.PKE.Regev.Impl.DecodeLR
import SigabaNeoStd.Lattices.PKE.Regev.Impl.ParseSample
import SigabaNeoStd.Graph.Ops.QueryRead
import SigabaNeoStd.Graph.Ops.LenRegion
import SigabaNeoStd.Graph.Ops.KeyEq
import SigabaNeoStd.Graph.Ops.Logic
import SigabaNeoStd.Graph.Ops.Compare
import SigabaNeoStd.Graph.Ops.Mux

/-!
# Turing-machine implementations of the Regev IRs

One `Impl` per IR of `SigabaNeoStd.Lattices.PKE.Regev.IR` and the shared operations in `SigabaNeoStd.Graph.Ops`,
named `<IR>.tm`: a real multi-tape machine compiled from a program of the tape language, with its
correctness (`Implements`) and two-sided time bound (`tight`) proved. Each module of
`SigabaNeoStd.Lattices.PKE.Regev.Impl` holds one or a few of them.
-/
