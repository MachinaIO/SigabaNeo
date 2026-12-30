import SigabaNeoStd.GPU.ABI

/-! Generated from the pinned mxx CUDA sources. Run `cuda/check_gpu.py --rebuild` to reproduce. -/
namespace SigabaNeo.Lattices.GPU
open SigabaNeo.Hardware

def CoinTileText : String := include_str ".." / "cuda" / "generated" / "coin_tile.ptx"

def coinTileArt : Artifact := ⟨"tfhe_coin_tile", CoinTileText.toUTF8⟩

end SigabaNeo.Lattices.GPU
