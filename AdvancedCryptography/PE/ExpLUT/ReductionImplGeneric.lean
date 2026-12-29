import SigabaNeoStd.Circuit.Ops.QueryRead
import SigabaNeoStd.Circuit.Ops.PortWrite
import SigabaNeoStd.Circuit.Ops.LenRegion
import SigabaNeoStd.Circuit.Ops.Uniform
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Circuit.Ops.Mux
import SigabaNeoStd.Circuit.Ops.Compare

/-!
# The generic operations of the reduction: real machines

The circuit uses the certified port and logic operations from `SigabaNeoStd.Circuit.Ops`.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit

def tmQR : Impl SigabaNeo.Circuit.Ops.QueryRead := SigabaNeo.Circuit.Ops.QueryRead.tm
def tmPW : Impl SigabaNeo.Circuit.Ops.PortWrite := SigabaNeo.Circuit.Ops.PortWrite.tm
def tmLR : Impl SigabaNeo.Circuit.Ops.LenRegion := SigabaNeo.Circuit.Ops.LenRegion.tm
def tmUnif : Impl SigabaNeo.Circuit.Ops.Uniform := SigabaNeo.Circuit.Ops.Uniform.tm
def tmConst : Impl SigabaNeo.Circuit.Ops.Const := SigabaNeo.Circuit.Ops.Const.tm
def tmAnd : Impl SigabaNeo.Circuit.Ops.And := SigabaNeo.Circuit.Ops.And.tm
def tmOr : Impl SigabaNeo.Circuit.Ops.Or := SigabaNeo.Circuit.Ops.Or.tm
def tmAndNot : Impl SigabaNeo.Circuit.Ops.AndNot := SigabaNeo.Circuit.Ops.AndNot.tm
def tmMux : Impl SigabaNeo.Circuit.Ops.Mux := SigabaNeo.Circuit.Ops.Mux.tm
def tmEqW : Impl SigabaNeo.Circuit.Ops.EqW := SigabaNeo.Circuit.Ops.EqW.tm

end AdvancedCryptography.ExpLUT.Red
