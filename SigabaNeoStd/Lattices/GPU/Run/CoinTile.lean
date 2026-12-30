import SigabaNeoStd.Lattices.GPU.Run.Bytes
import SigabaNeoStd.Lattices.GPU.Decode.CoinTile

namespace SigabaNeo.Lattices.GPU
open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

theorem coinTileOk : KernelOk coinTile_prog.decoded coinTile_kernel.body
    "tfhe_coin_tile_param_0" "tfhe_coin_tile_param_1" "tfhe_coin_tile_param_2"
    "tfhe_coin_tile_param_3" "tfhe_coin_tile_param_4" "tfhe_coin_tile_param_5" := by
  check_abi coinTile_prog coinTile_kernel

theorem coinTile_run {prog : PtxProgram} {a b c d e f : String}
    (ok : KernelOk prog.decoded coinTile_kernel.body a b c d e f)
    (coins : ByteArray) (hs : coins.size = 1) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig) [] 0 1 Fin.elim0
      (fun _ => 8) coins (fun _ => 1) (fun _ => 8) 0 [] 0
      (fun _ => oneByte (byteAt coins 0)) := by
  refine terminates_of_bytes ok (N := 0) (size := 1) (by decide)
    [] Fin.elim0 Fin.elim0 (fun i => i.elim0) coins 0 false (fun _ => byteAt coins 0) _
    rfl (oneByte_eq _) ?_
  intro T _ _ P WL pA iD oD inA outA cA sA X B st h
  have hr : RdB P WL cA (byteWord (byteAt coins 0)) := by
    simpa [byteAt] using X.coinB 0 (by omega)
  have hw : WritableSlice P WL outA 0 1 := by
    simpa using B.put 0 1 (by decide) (by decide)
      (by decide) (by decide)
  obtain ⟨s₁, r₁, h₁⟩ := h.block X.code 7 [oD,cA,byteWord (byteAt coins 0),outA]
    [(6,outA),(4,byteWord (byteAt coins 0))] rfl
    ⟨X.p2,X.p4,hr,X.outD,rfl,rfl,trivial⟩
  obtain ⟨s₂, r₂, h₂⟩ := h₁.putByte X.code (fun _ => byteAt coins 0) rfl rfl rfl hw
  exact ⟨s₂, 8, _, r₂.first.before r₁, h₂, .inl ⟨rfl,rfl,rfl⟩⟩

end SigabaNeo.Lattices.GPU
