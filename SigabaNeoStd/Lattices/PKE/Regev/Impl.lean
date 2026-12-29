import SigabaNeoStd.Circuit.Ops.Uniform
import SigabaNeoStd.Lattices.PKE.Regev.Impl.CBD
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MatVec
import SigabaNeoStd.Lattices.PKE.Regev.Impl.TMatVec
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MaskDot
import SigabaNeoStd.Lattices.PKE.Regev.Impl.Decrypt
import SigabaNeoStd.Circuit.Ops.Pack
import SigabaNeoStd.Circuit.Ops.Unpack
import SigabaNeoStd.Circuit.Ops.Frame
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.PortRead
import SigabaNeoStd.Circuit.Ops.PortWrite
import SigabaNeoStd.Lattices.PKE.Regev.Impl.DecodeLR
import SigabaNeoStd.Lattices.PKE.Regev.Impl.ParseSample
import SigabaNeoStd.Circuit.Ops.QueryRead
import SigabaNeoStd.Circuit.Ops.LenRegion
import SigabaNeoStd.Circuit.Ops.KeyEq
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Circuit.Ops.Compare
import SigabaNeoStd.Circuit.Ops.Mux

/-!
# Turing-machine implementations of the Regev Components

One `Impl` per Component of `SigabaNeoStd.Lattices.PKE.Regev.Component` and the shared operations in `SigabaNeoStd.Circuit.Ops`,
named `<Component>.tm`: a real multi-tape machine compiled from a program of the tape language, with its
correctness (`Implements`) and two-sided time bound (`tight`) proved. Each module of
`SigabaNeoStd.Lattices.PKE.Regev.Impl` holds one or a few of them.
-/
