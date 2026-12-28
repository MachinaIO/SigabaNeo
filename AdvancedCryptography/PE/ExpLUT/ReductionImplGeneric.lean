import SigabaNeoStd.Graph.Ops.QueryRead
import SigabaNeoStd.Graph.Ops.PortWrite
import SigabaNeoStd.Graph.Ops.LenRegion
import SigabaNeoStd.Graph.Ops.Uniform
import SigabaNeoStd.Graph.Ops.Const
import SigabaNeoStd.Graph.Ops.Logic
import SigabaNeoStd.Graph.Ops.Mux
import SigabaNeoStd.Graph.Ops.Compare

/-!
# The generic operations of the reduction: real machines

The graph uses the certified port and logic operations from `SigabaNeoStd.Graph.Ops`.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Graph

def tmQR : Impl SigabaNeo.Graph.Ops.QueryRead := SigabaNeo.Graph.Ops.QueryRead.tm
def tmPW : Impl SigabaNeo.Graph.Ops.PortWrite := SigabaNeo.Graph.Ops.PortWrite.tm
def tmLR : Impl SigabaNeo.Graph.Ops.LenRegion := SigabaNeo.Graph.Ops.LenRegion.tm
def tmUnif : Impl SigabaNeo.Graph.Ops.Uniform := SigabaNeo.Graph.Ops.Uniform.tm
def tmConst : Impl SigabaNeo.Graph.Ops.Const := SigabaNeo.Graph.Ops.Const.tm
def tmAnd : Impl SigabaNeo.Graph.Ops.And := SigabaNeo.Graph.Ops.And.tm
def tmOr : Impl SigabaNeo.Graph.Ops.Or := SigabaNeo.Graph.Ops.Or.tm
def tmAndNot : Impl SigabaNeo.Graph.Ops.AndNot := SigabaNeo.Graph.Ops.AndNot.tm
def tmMux : Impl SigabaNeo.Graph.Ops.Mux := SigabaNeo.Graph.Ops.Mux.tm
def tmEqW : Impl SigabaNeo.Graph.Ops.EqW := SigabaNeo.Graph.Ops.EqW.tm

end AdvancedCryptography.ExpLUT.Red
