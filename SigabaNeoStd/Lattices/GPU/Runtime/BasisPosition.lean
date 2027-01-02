import SigabaNeoStd.Lattices.GPU.Runtime.BasisMemory
import SigabaNeoStd.Lattices.GPU.Runtime.BasisTables

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ)
def rowWord := divWord i v.length (inverse v.length)
def polyWord := modWord (v.rowWord i) v.s.polys (inverse v.s.polys)
def groupWord := divWord (v.rowWord i) v.s.polys (inverse v.s.polys)
def firstWord := low (v.groupWord i) v.chunk
def posWord := modWord i v.length (inverse v.length)
def tempWord := plus (low (plus (low (v.polyWord i) v.sources) (v.firstWord i)) v.length)
    (v.posWord i)
def bufPtr := plus L.scratchAddr (scaled (v.buf i) 3)
def workPtr := if v.weighted then 0 else v.bufPtr L i
def frame : Bindings :=
  [(57,v.row i),(67,v.first i),(69,v.size i),(75,v.baseAt i),(83,v.workPtr L i),
    (85,v.origin i)] ++ v.regs L i
def positioned := point 84 ([(82,IntOp.bit v.weighted),(86,0)] ++ v.frame L i)
def signedResult := !v.weighted && v.negative i (v.size i)
def converted := point 734 ((86,IntOp.bit (v.signedResult i))::v.frame L i)
def exitRow := point 1651 (v.regs L i)
end Input

theorem row_eq (h : Valid v) (hi : i < v.work) : v.rowWord i = v.row i :=
  div_eq (h.i64 hi) h.length h.fields.2.2.1

theorem row64 (h : Valid v) (hi : i < v.work) : v.row i < B :=
  (Nat.div_le_self ..).trans_lt (h.i64 hi)

theorem poly_eq (h : Valid v) (hi : i < v.work) : v.polyWord i = v.poly i := by
  rw [Input.polyWord,row_eq h hi]
  exact mod_eq (row64 h hi) h.shape.polys h.shape.small.2.2.2.2.2

theorem first_eq (h : Valid v) (hi : i < v.work) : v.firstWord i = v.first i := by
  rw [Input.firstWord,Input.groupWord,row_eq h hi,
    div_eq (row64 h hi) h.shape.polys h.shape.small.2.2.2.2.2,low_eq]
  exact Nat.mod_eq_of_lt ((h.first hi).trans h.srcLimit)

theorem size_eq_at (h : Valid v) (hi : i < v.work) :
    min64 (minus v.sources (v.firstWord i)) v.chunk = v.size i := by
  have := h.first hi
  have := h.srcLimit
  have eq : minus v.sources (v.first i) = v.sources-v.first i := by
    rw [minus_eq _ _ (by omega),base];omega
  rw [first_eq h hi,eq,min64_eq (by omega) h.chunkLimit];rfl

theorem pos_eq (h : Valid v) (hi : i < v.work) : v.posWord i = v.pos i :=
  mod_eq (h.i64 hi) h.length h.fields.2.2.1

theorem base_eq (h : Valid v) (hi : i < v.work) :
    plus (plus (v.posWord i) v.start) (low v.s.stride (v.polyWord i)) = v.baseAt i := by
  rw [pos_eq h hi,poly_eq h hi,plus_eq,plus_eq,low_eq,Nat.mod_add_mod,Nat.add_mod_mod,
    add_comm,mul_comm v.s.stride]
  exact Nat.mod_eq_of_lt (h.base64 i)

theorem workPtr_eq (h : Valid v) (hi : i < v.work) (L : PtxHeapLayout 1 1) :
    IntOp.choose 0 (plus L.scratchAddr (scaled (v.tempWord i) 3))
      (AluOp.apply (.setp .ne 64 true) [v.weighted.toNat,0]) = v.workPtr L i := by
  rw [nzFlag,choose_eq,Input.workPtr,Input.tempWord,pos_eq h hi,poly_eq h hi,first_eq h hi]
  simp only [Input.bufPtr,Input.buf,plus_eq,low_eq,scaled_eq (by decide : 3 ≤ 64),
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]

theorem position (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) :
    Through P t R W M ((v.cycle L).body i) M (v.positioned L i) := by
  have ready := congrArg some (nzFlag v.weighted)
  have row := congrArg some (row_eq h hi)
  have first := congrArg some (first_eq h hi)
  have size := congrArg some (size_eq_at h hi)
  have baseAt := congrArg some (base_eq h hi)
  have buf := congrArg some (workPtr_eq h hi L)
  have origin := congrArg (fun a => some (plus v.sourceOrigin (low a 3))) (first_eq h hi)
  refine through (path:=.block 35 [] .stop) (d.code t) ?_
  exact path%[35,rfl,rfl,ready,rfl,row,first,size,baseAt,buf,origin,kept% 26]

theorem finish (d : Device v.call P L code) :
    Through P t R W M (v.exitRow L i) M ((v.cycle L).test v.call (plus i v.call.step)) := by
  refine through (path:=.block 2 [] .stop) (d.code t) ?_
  exact path%[2,rfl,rfl,kept% 27]


end SigabaNeo.Lattices.GPU.Runtime.Basis
