import SigabaNeoStd.Circuit.Ops.QueryRead
import SigabaNeoStd.Circuit.Ops.LenRegion
import SigabaNeoStd.Circuit.Ops.Logic

/-! # Certified operations for reading and writing circuit ports -/

namespace SigabaNeo.Circuit.Ports

open SigabaNeo.Circuit.Ops

def oQR : Op := ⟨QueryRead, QueryRead.tm⟩
def oPW : Op := ⟨PortWrite, PortWrite.tm⟩
def oLR : Op := ⟨LenRegion, LenRegion.tm⟩
def oConst : Op := ⟨Const, Const.tm⟩
def oAndNot : Op := ⟨AndNot, AndNot.tm⟩

end SigabaNeo.Circuit.Ports
