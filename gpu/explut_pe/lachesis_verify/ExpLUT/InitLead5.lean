import ExpLUT.InitHead
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

theorem lead5 {p : Args} {w : World} {i : Nat} (r : RF)
    (abi : ABI ⟨.enc,true⟩ p w) (hi : i < 2^31) :
    Block w (seeded r i) (Mode.prologue ⟨.enc,true⟩) (Mode.after ⟨.enc,true⟩ p i r) := by
  have mad : AluOp.apply (.madLo 32) [i/32,32,i%32] = i :=
    (Nat.mod_eq_of_lt (by omega : i/32*32+i%32 < 2^32)).trans (by omega)
  unfold Mode.prologue
  refine Block.cons (alu [786432] (786432) rfl rfl rfl rfl) ?_
  obtain ⟨l₂,x,y,l₄,msg,z,u,v⟩ := abi.bits rfl
  refine Block.cons (pair l₂ x y) ?_
  refine Block.cons (quad l₄ msg z u v) ?_
  refine Block.cons (abi.count.cycle _ _) ?_
  refine Block.cons (abi.fourth.cycle _ _) ?_
  refine Block.cons (abi.third.cycle _ _) ?_
  refine Block.cons (abi.pk.cycle _ _) ?_
  refine Block.cons (abi.cfg.cycle _ _) ?_
  refine Block.cons (alu [786432,1792] (788224) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.cfg] (p.cfg) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.pk] (p.pk) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.third] (p.third) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [p.fourth] (p.fourth) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [32] (32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i/32] (i/32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i%32] (i%32) rfl rfl rfl rfl) ?_
  refine Block.cons (alu [i/32,32,i%32] (i) rfl rfl rfl mad) ?_
  refine Block.cons (alu [i,(Mode.n ⟨.enc,true⟩)] ((decide ((Mode.n ⟨.enc,true⟩) ≤ i)).toNat) rfl rfl rfl (compareIndex hi (Mode.size ⟨.enc,true⟩).2)) ?_
  exact Block.nil
end ExpLUT.InitPTX
