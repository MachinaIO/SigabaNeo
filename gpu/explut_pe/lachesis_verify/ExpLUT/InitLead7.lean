import ExpLUT.InitHead
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem lead7 {p : Args} {w : World} {i : Nat} (r : RF)
    (abi : ABI ⟨.key,true⟩ p w) (hi : i < 2^31) :
    Block w (seeded r i) (Mode.prologue ⟨.key,true⟩) (Mode.after ⟨.key,true⟩ p i r) := by
  have mul : AluOp.apply (.mulLo 32) [i/32,32] = i/32*32 := Nat.mod_eq_of_lt (by omega)
  have add : AluOp.apply (.add 32) [i/32*32,i%32] = i :=
    (Nat.mod_eq_of_lt (by omega : i/32*32+i%32 < 2^32)).trans (by omega)
  unfold Mode.prologue
  refine Block.cons (alu [786432] (786432) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [786432,0] (786432) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [786432,16777216] (1) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [786432,2147483648,1] (786432) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [786432,17592186044416] (17592186830848) rfl rfl rfl rfl) ?_
  refine Block.cons (abi.count.cycle _ _) ?_
  refine Block.cons (abi.third.cycle _ _) ?_
  refine Block.cons (abi.pk.cycle _ _) ?_
  refine Block.cons (abi.cfg.cycle _ _) ?_
  refine Block.cons (alu [786432,1792] (788224) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [17592186830848,5504] (17592186836352) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [786432,5504] (791936) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.cfg] (p.cfg) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.pk] (p.pk) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.third] (p.third) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [32] (32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i/32] (i/32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i/32,32] (i/32*32) rfl rfl rfl mul) ?_
  refine Block.cons (alu [i%32] (i%32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i/32*32,i%32] (i) rfl rfl rfl add) ?_
  refine Block.cons (alu [i,(Mode.n ⟨.key,true⟩)] ((decide ((Mode.n ⟨.key,true⟩) ≤ i)).toNat) rfl rfl rfl (compareIndex hi (Mode.size ⟨.key,true⟩).2)) ?_
  exact Block.nil
end ExpLUT.InitPTX
