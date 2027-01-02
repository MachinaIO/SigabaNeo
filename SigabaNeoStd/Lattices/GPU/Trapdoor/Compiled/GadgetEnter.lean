import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetInitial

/-! # Starting the positional sampler at the first digit -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Octet

set_option maxRecDepth 76000
set_option maxHeartbeats 12000000


namespace Plan
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}

theorem enter (f : Source p heap tape (p.prog heap).init) (u : p.Id) (hk : k < p.s.n)
    (hx : x < p.prime)
    (data : Word.At (p.prog heap).init 3 (p.s.ap+8*p.slot k) 8 y) (hi : i < 8) :
    let P := p.prog heap
    Through P u p.common blank P.init (p.ready k i x) P.init ((p.initial k x y).enter i 0) := by
  have h := f.valid
  have args := arguments h f.placed f.regions u
  have allow : ∀ l, Word.Param l → p.common l := fun _ l => .inl l
  have hd : p.digits < 2^32 := by have := h.digits;omega
  have nonempty := (isZero32_eq hd).trans (decide_eq_false (Nat.ne_of_gt h.digits.1))
  obtain ⟨_,r,_⟩ := Hint.cast (show p.s.g < 2^64 by have := h.shape.g_bound;omega)
  have cast := Screen.cvt_defined r
  have val := h.firstValues k x y
  refine through (C:=gadget_kernel.body)
    (path:=.block 6 [.vector [p.s.base,p.s.n],
          .load p.s.g] (.branch false
        (.block 97 [.load y,
          .load p.s.digitHalf] .stop))) rfl ?_
  exact path%[1,rfl,Word.vector_param args.baseN allow [],1,Word.load_param args.g allow [],2,congrArg some nonempty,
    loadAP f u hk data,71,Word.load_param args.half allow [],12,⟨rfl,cast⟩,11,rfl,rfl,rfl,congrArg some val.1,
    congrArg some (congrArg (·%2^64) val.2),congrArg some (congrArg (·/2^64) val.2),rfl,
    congrArg some (show 0=0/2^64 by decide),
    congrArg some (h.scale k x y),congrArg some (Subtract.subCode_word (hx.trans h.prime.2) data.1 p.prime),rfl,rfl,rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (extend_eq h.shape.base.2),rfl,rfl,congrArg some h.radius,
    congrArg some h.negative,congrArg some (inOctet_eq k hi),congrArg some (groupBit_eq k hi),
    congrArg some (initialMask k hi),rfl,congrArg some (step_eq h),congrArg some (half_eq h),rfl,rfl,rfl,rfl,
    rfl,rfl,rfl,rfl,rfl,True.intro]

def sample (p : Plan) (tape : WordTape) (k x y : ℕ) :=
  Stage.run tape p.digits (p.initial k x y) 0 (fun _ => 0)

theorem sampleFrom {g : Goal p k} (access : Access g)
    (f : Source p g.heap tape (p.prog g.heap).init) (hk : k < p.s.n)
    (hx : x < p.prime)
    (data : Word.At (p.prog g.heap).init 3 (p.s.ap+8*p.slot k) 8 y)
    (endPath : Tail g (p.prog g.heap).init (p.sample tape k x y)) :
    Complete g (p.prog g.heap).init (Octet.At p (fun i => p.ready k i x)) := by
  have h := f.valid.stage hk x y
  have recd : (p.initial k x y).Recorded (p.prog g.heap).init (fun _ => 0) := by
    intro j _ w
    change Stage.written p 0 j at w
    unfold Stage.written at w
    split at w <;> omega
  have all := Stage.execute access f (b:=p.initial k x y) rfl hk (Nat.zero_add p.digits)
    (fun _ => h) h.height (by decide : 0 < 2^38) recd endPath
  have here : (p.initial k x y).location 0 = fun i => (p.initial k x y).enter i 0 := by
    funext i;exact ite_eq_left h.stage
  rw [here] at all
  exact all.read access.toAllows fun t => enter f t hk hx data (lane_lt t)

end Plan

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
