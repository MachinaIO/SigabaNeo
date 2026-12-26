import SigabaNeoStd.Examples.Regev.Impl.QueryRead
import SigabaNeoStd.Examples.Regev.Impl.PortWrite
import SigabaNeoStd.Examples.Regev.Impl.LenRegion
import SigabaNeoStd.Examples.Regev.Impl.FillChunks
import SigabaNeoStd.Examples.Regev.Impl.Uniform
import SigabaNeoStd.Examples.Regev.Impl.Const
import SigabaNeoStd.Examples.Regev.Impl.Logic
import SigabaNeoStd.Examples.Regev.Impl.Mux
import SigabaNeoStd.Examples.Regev.Impl.Compare

/-!
# The generic operations of the reduction: real machines

The reduction of `PE.ExpLUT.ReductionGraph` reads queries and writes answers with the IRs of the
Regev reduction, whose meanings are exactly what it needs. These are their real machines
(`SigabaNeoStd.Examples.Regev.Impl`), under the names the reduction's graph uses.
-/

namespace AdvancedEncryption.ExpLUT.Red

open SigabaNeo.Graph

def tmQR : Impl SigabaNeo.Examples.Regev.QueryRead := SigabaNeo.Examples.Regev.QueryRead.tm
def tmPW : Impl SigabaNeo.Examples.Regev.PortWrite := SigabaNeo.Examples.Regev.PortWrite.tm
def tmLR : Impl SigabaNeo.Examples.Regev.LenRegion := SigabaNeo.Examples.Regev.LenRegion.tm
def tmFC : Impl SigabaNeo.Examples.Regev.FillChunks := SigabaNeo.Examples.Regev.FillChunks.tm
def tmUnif : Impl SigabaNeo.Examples.Regev.Uniform := SigabaNeo.Examples.Regev.Uniform.tm
def tmConst : Impl SigabaNeo.Examples.Regev.Const := SigabaNeo.Examples.Regev.Const.tm
def tmAnd : Impl SigabaNeo.Examples.Regev.And := SigabaNeo.Examples.Regev.And.tm
def tmOr : Impl SigabaNeo.Examples.Regev.Or := SigabaNeo.Examples.Regev.Or.tm
def tmAndNot : Impl SigabaNeo.Examples.Regev.AndNot := SigabaNeo.Examples.Regev.AndNot.tm
def tmMux : Impl SigabaNeo.Examples.Regev.Mux := SigabaNeo.Examples.Regev.Mux.tm
def tmEqW : Impl SigabaNeo.Examples.Regev.EqW := SigabaNeo.Examples.Regev.EqW.tm

end AdvancedEncryption.ExpLUT.Red
