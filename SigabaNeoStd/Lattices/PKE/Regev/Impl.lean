import SigabaNeoStd.Circuit.Ops.Uniform
import SigabaNeoStd.Circuit.PowerOfTwo.CBD
import SigabaNeoStd.Circuit.PowerOfTwo.MatVec
import SigabaNeoStd.Circuit.PowerOfTwo.TMatVec
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MaskDot
import SigabaNeoStd.Lattices.PKE.Regev.Impl.Decrypt
import SigabaNeoStd.Circuit.Ops.Pack
import SigabaNeoStd.Circuit.Ops.Unpack
import SigabaNeoStd.Circuit.Ops.Frame
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.PortRead
import SigabaNeoStd.Circuit.Ops.PortWrite
import SigabaNeoStd.Circuit.Ops.DecodeLR
import SigabaNeoStd.Circuit.PowerOfTwo.ParseSample
import SigabaNeoStd.Circuit.Ops.QueryRead
import SigabaNeoStd.Circuit.Ops.LenRegion
import SigabaNeoStd.Circuit.Ops.KeyEq
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Circuit.Ops.Compare
import SigabaNeoStd.Circuit.Ops.Mux

/-!
# Turing-machine implementations of the Regev Components

The word and matrix machines come from `SigabaNeoStd.Circuit.Ops` and
`SigabaNeoStd.Circuit.PowerOfTwo`. The Regev modules implement `MaskDot` and `Decrypt`.
Each `<Component>.tm` contains a multi-tape machine, a correctness proof (`Implements`)
and a two-sided time bound (`tight`).
-/
