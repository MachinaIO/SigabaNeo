import SigabaNeoStd.Lattices.GPU.Circuit.Automorphism.Gather
import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Execution

namespace SigabaNeo.Lattices.GPU.Automorphism
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 1800000

/-! The first port is the runtime automorphism index. Rows of the
second port are consecutive degree-sized blocks in evaluation form. -/

def call (p : Param) (k x : ByteArray) : Call 2 :=
  ⟨Grid.config (Grid.blocksFor p.count),p.params,![k,x],Pointwise.sizes p.count,0⟩

def ringAutomorphism (p : Param) :=
  binaryCircuit ⟨"RingAutomorphism",by decide⟩ (by decide : 0 < 1) p.pos p.pos (selectSlot p)

def ringAutomorphismGPU (p : Param) :=
  binaryWith (by decide : 0 < 1) p.pos p.pos automorphismArt (call p) p.output

theorem ringAutomorphism_correct (p : Param) :
    (ringAutomorphismGPU p).Correct (ringAutomorphism p) .interleaved := by
  unfold ringAutomorphismGPU ringAutomorphism
  refine binary_with_correct automorphism_ptx_decoded ?_
    (fun k x hk hx => terminates p k x hk hx)
    (fun k x r i _ => selectSlot_value p k x r i)
  intro k x hk hx
  have lim : p.count ≤ (2^31-1)*256 := p.limit
  simp [call,Call.Fits,Param.params,Pointwise.sizes,Fin.sum_univ_two,hk,hx]
  omega

end SigabaNeo.Lattices.GPU.Automorphism
