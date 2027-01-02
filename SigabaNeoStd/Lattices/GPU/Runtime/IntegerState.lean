import SigabaNeoStd.Lattices.GPU.Runtime.IntegerMemory

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout v.arity 1) (i : ℕ)
def exitRow := point 985 (v.regs L i)
def dest : Bindings := [(44,L.outAddrs 0),(46,L.outAddrs 0),(47,v.out i)] ++ v.regs L i
def cleared := point 53 (v.dest L i)
def zeroHead (j : ℕ) :=
  if j ≤ v.words then point 46 ([(48,j),(45,0)] ++ v.dest L i) else v.cleared L i
def positioned :=
  point 69 ([(65,v.pos i),(55,DoubleWord.high i (inverse v.length)),
    (57,residual i v.length (inverse v.length))] ++ v.dest L i)
def frame : Bindings :=
  [(67,low i v.s.limbs),(68,L.inAddrs 0),(72,low (v.poly i) v.s.limbs),(65,v.pos i)] ++
    v.dest L i
def converting := point 78 (v.frame L i)
def converted := point 675 (v.frame L i)
def ptr := plus (L.outAddrs 0) (scaled (v.out i+1) 3)
def scratch (k : ℕ) := Storage.slot (v.buf i) 1 k
def saved (k : ℕ) := Storage.saved (v.stream i) (v.buf i) 1 k
end Input

theorem finish (d : Device v.call P L code) :
    Through P t R W M (v.exitRow L i) M ((v.cycle L).test v.call (plus i v.call.step)) := by
  refine through (path:=.block 2 [] .stop) (d.code t) ?_
  exact path%[2,rfl,rfl,kept% 21]

theorem records (v : Input) (i j : ℕ) :
    v.scratch i j = v.buf i+j := by simp [Input.scratch,Storage.slot]


end SigabaNeo.Lattices.GPU.Runtime.Integers
