import SigabaNeoStd.Lattices.GPU.Circuit.ByteViews
import PE.ExpLUT.GPU.Decode.ExplutCoin

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU
open Fixed Hardware PtxSym

private theorem coinOk : KernelOk explutCoin_prog.decoded coinTile_kernel.body
    "explut_coin_tile_param_0" "explut_coin_tile_param_1" "explut_coin_tile_param_2"
    "explut_coin_tile_param_3" "explut_coin_tile_param_4" "explut_coin_tile_param_5" := by
  check_abi explutCoin_prog explutCoin_kernel

def coinGPU := WordOps.byteTileGPU explutCoinArt

theorem coin_correct : coinGPU.Correct WordOps.uniformIntervalSample :=
  WordOps.byteTile_correct explutCoin_ptx_decoded coinOk

theorem coin_distribution (x : Env []) :
    (uniformCoinBytes 1).map (coinGPU.run x) = WordOps.uniformIntervalSample.circuit.law x :=
  coin_correct.distribution x

end AdvancedCryptography.ExpLUT.GPU
