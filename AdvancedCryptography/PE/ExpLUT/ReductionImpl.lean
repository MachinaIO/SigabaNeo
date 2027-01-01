import SigabaNeoStd.Circuit.Ops.QueryRead
import SigabaNeoStd.Circuit.Ops.PortWrite
import SigabaNeoStd.Circuit.Ops.LenRegion
import SigabaNeoStd.Circuit.Ops.Uniform
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Circuit.Ops.Mux
import SigabaNeoStd.Circuit.Ops.Compare
import PE.ExpLUT.Impl.RedDecodeAttr
import PE.ExpLUT.Impl.RedParseInst
import PE.ExpLUT.Impl.RedBPRun
/-! The real Turing-machine implementations of the reduction's own Components (`PE.ExpLUT.ReductionComponent`);
the standard machines come from `SigabaNeoStd.Circuit.Ops`. -/
