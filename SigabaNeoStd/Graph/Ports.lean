import SigabaNeoStd.Graph.Ops.QueryRead
import SigabaNeoStd.Graph.Ops.LenRegion
import SigabaNeoStd.Graph.Ops.Logic

/-! # Certified operations for reading and writing graph ports -/

namespace SigabaNeo.Graph.Ports

open SigabaNeo.Graph.Ops

def oQR : Op := ⟨QueryRead, QueryRead.tm⟩
def oPW : Op := ⟨PortWrite, PortWrite.tm⟩
def oLR : Op := ⟨LenRegion, LenRegion.tm⟩
def oConst : Op := ⟨Const, Const.tm⟩
def oAndNot : Op := ⟨AndNot, AndNot.tm⟩

end SigabaNeo.Graph.Ports
