import SigabaNeoStd.Examples.Regev.Impl.Uniform
import SigabaNeoStd.Examples.Regev.Impl.CBD
import SigabaNeoStd.Examples.Regev.Impl.MatVec
import SigabaNeoStd.Examples.Regev.Impl.TMatVec
import SigabaNeoStd.Examples.Regev.Impl.MaskDot
import SigabaNeoStd.Examples.Regev.Impl.Decrypt
import SigabaNeoStd.Examples.Regev.Impl.Pack
import SigabaNeoStd.Examples.Regev.Impl.Unpack
import SigabaNeoStd.Examples.Regev.Impl.Frame
import SigabaNeoStd.Examples.Regev.Impl.Const
import SigabaNeoStd.Examples.Regev.Impl.PortRead
import SigabaNeoStd.Examples.Regev.Impl.PortWrite
import SigabaNeoStd.Examples.Regev.Impl.DecodeLR
import SigabaNeoStd.Examples.Regev.Impl.ParseSample
import SigabaNeoStd.Examples.Regev.Impl.QueryRead
import SigabaNeoStd.Examples.Regev.Impl.FillChunks
import SigabaNeoStd.Examples.Regev.Impl.LenRegion
import SigabaNeoStd.Examples.Regev.Impl.KeyEq
import SigabaNeoStd.Examples.Regev.Impl.Logic
import SigabaNeoStd.Examples.Regev.Impl.Compare
import SigabaNeoStd.Examples.Regev.Impl.Mux

/-!
# Turing-machine implementations of the Regev IRs

One `Impl` per IR of `SigabaNeoStd.Examples.Regev.IR` and `SigabaNeoStd.Examples.Regev.ReductionIR`,
named `<IR>.tm`: a real multi-tape machine compiled from a program of the tape language, with its
correctness (`Implements`) and two-sided time bound (`tight`) proved. Each module of
`SigabaNeoStd.Examples.Regev.Impl` holds one or a few of them.
-/
