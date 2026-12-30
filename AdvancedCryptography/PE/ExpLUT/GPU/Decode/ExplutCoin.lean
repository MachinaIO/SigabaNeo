import SigabaNeoStd.GPU.PTX.DecodeGen
import PE.ExpLUT.GPU.Artifacts.ExplutCoin

namespace AdvancedCryptography.ExpLUT.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

set_option maxHeartbeats 24000000
set_option maxRecDepth 200000
set_option cbv.maxSteps 30000000
attribute [local cbv_eval] commasStep

certify_ptx explutCoin from ExplutCoinText entry "explut_coin_tile" stage "all" 1

end AdvancedCryptography.ExpLUT.GPU
