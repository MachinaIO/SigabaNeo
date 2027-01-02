import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ports
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Scratch

/-!
# The PTX intervals around the block-wide rendezvous
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

def Ports.bar (p : Ports) := p.partialSum.pc+p.testLen+6
def Ports.skip (p : Ports) := if p.result.high.isSome then 3 else 2
def Ports.load (p : Ports) := p.bar+1+p.skip+1

def gt (i n : ℕ) : UInt64 :=
  if (u n).toNat % 2^32 < (u i).toNat % 2^32 then 1 else 0

/-- A straight-line interval in the decoder output. Both the end address
and the live registers are checked before each branch. -/
def Pure (C : List PInstr) (pc count : ℕ) (r s : SymRegs) :=
  ((C.drop pc).take count).length = count ∧
  ∀ e M N R, Block.check e R M N ((C.drop pc).take count) r [] [] (fun z => Live z s)

theorem path {C : List PInstr} {ρ : Bank} {a b : Stage} {ss : List Stage}
    (h : Tree C ρ b (a::ss)) : Path C ρ a b (ss.length+1) := ⟨ss,rfl,h⟩

structure Scatter (C : List PInstr) (p : Ports) (rs : SymRegs) : Prop where
  source : p.input.saved = []
  sink : p.partialSum.saved = []
  tree : ∀ w, Path C (bank p.early w rs) p.input p.partialSum 5
  test : ∀ i x, i < 256 → Pure C p.partialSum.pc p.testLen (regs p.early p.partialSum i x rs)
    ((p.storeFlag,valueTest i)::regs p p.partialSum i x rs)
  branch : C[p.partialSum.pc+p.testLen]? = some (some (p.storeFlag,true),.bra p.bar)
  skip : ∀ i x v, Live ((p.storeFlag,v)::regs p p.partialSum i x rs) (pins p i rs)
  len : ((C.drop (p.partialSum.pc+p.testLen+1)).take 5).length = 5
  save : ∀ e M N w x W, WriteVector e N (.sp .shared) 8 (putAt (32*w)).toNat
      [u (lo x),u (hi x)] W →
    Block.check e blank M N ((C.drop (p.partialSum.pc+p.testLen+1)).take 5)
      ((p.storeFlag,0)::regs p p.partialSum (32*w) x rs) [] [W] (fun z => Live z (pins p (32*w) rs))
  sync : C[p.bar]? = some (none,.bar (.imm 0) (.imm 0) .sync)

structure Gather (C : List PInstr) (p : Ports) (rs : SymRegs) : Prop where
  source : p.reload.saved = []
  sink : p.result.saved = []
  tree : Path C (bank p 0 rs) p.reload p.result 3
  warp : ∀ i, Pure C (p.bar+1) p.skip (pins p i rs)
      ((p.warpFlag,gt i 31)::regs p p.result i 0 rs)
  done : C[p.bar+1+p.skip]? = some (some (p.warpFlag,true),.bra p.result.pc)
  target : ∀ i v, Live ((p.warpFlag,v)::regs p p.result i 0 rs) (regs p p.result i 0 rs)
  lane : ∀ i, Pure C p.load 3 ((p.warpFlag,0)::regs p p.result i 0 rs)
      ((p.laneFlag,gt i 7)::regs p p.reload i 0 rs)
  zero : C[p.load+3]? = some (some (p.laneFlag,true),.bra p.reload.pc)
  empty : ∀ i v, Live ((p.laneFlag,v)::regs p p.reload i 0 rs) (regs p p.reload i 0 rs)
  len : ((C.drop (p.load+3+1)).take 4).length = 4
  next : p.load+3+1+4 = p.reload.pc
  fetch : ∀ e R M N i x, ReadVector e R M (.sp .shared) 8 (readAt i).toNat [u (lo x),u (hi x)] →
    Block.check e R M N ((C.drop (p.load+3+1)).take 4)
      ((p.laneFlag,0)::regs p p.reload i 0 rs) [u (lo x),u (hi x)] []
      (fun z => Live z (regs p p.reload i x rs))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
