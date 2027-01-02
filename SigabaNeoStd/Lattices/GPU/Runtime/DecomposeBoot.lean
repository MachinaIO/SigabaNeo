import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeRound
import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeDigit
import SigabaNeoStd.Lattices.GPU.Runtime.DecomposeLayout

namespace SigabaNeo.Lattices.GPU.Runtime.Decompose
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5100000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {d k j z : ℕ}

namespace Input
def regs (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(23,i),(30,v.work),(45,v.call.step),
   (7,L.paramsAddr),(8,v.s.limbs),(13,v.radixWord),(14,v.digits),(15,v.shiftWord),(16,v.limbs),
   (24,v.s.cols),(27,v.s.degree),(29,v.retained),(32,inverse v.s.cols),(33,inverse v.s.degree),
   (34,inverse v.radixWord),(35,inverse v.retained),(36,v.small.toNat),(37,v.compact.toNat),
   (38,v.width),(39,v.balanced.toNat),(40,v.s.width),(41,L.inViewsDescAddr),
   (42,plus (low v.s.limbs 3) 20),(47,plus (plus v.retained (low v.s.limbs 3)) 20),
   (48,L.outViewsDescAddr)]

def cycle (v : Input) (L : PtxHeapLayout 1 1) : Cycle :=
  ⟨46,257,256,223,v.regs L⟩

end Input

theorem size_eq (h : Valid v) :
    low (low (low v.s.cols v.s.rows) v.s.degree) v.retained = v.work := by
  simp only [low_eq,Nat.mod_mul_mod,base]
  rw [Nat.mul_comm v.s.cols,mul_right_comm _ v.s.degree]
  exact Nat.mod_eq_of_lt (h.limit.trans (by decide : 2^62 < B))

theorem valid (v : Input) (L : PtxHeapLayout 1 1) :
    (v.cycle L).Valid v.call code := by
  rw [Input.cycle]
  exact ⟨rfl,rfl,.inl rfl,fun _ => kept% 25⟩

theorem boot (h : Valid v) (d : Device v.call P L code) (r : Accesses P.init P.init R) :
    Through P t R W P.init (v.call.start t) P.init ((v.cycle L).head v.call (v.call.index t)) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have p0 := r.get (d.io t).params
  have p1 := r.get (d.io t).inputs
  have p2 := r.get (d.io t).outputs
  have limbs := u.header (j:=3) args rfl h.shape.small.2.2.2.1
  have cols := u.header (j:=1) args rfl h.shape.small.2.1
  have rows := u.header (j:=0) args rfl h.shape.small.1
  have degree := u.header (j:=2) args rfl h.shape.small.2.2.1
  have word := u.header (j:=4) args rfl h.shape.width_lt
  have ic := u.header (j:=5) args rfl (inverse_lt v.s.cols)
  have idg := u.header (j:=6) args rfl (inverse_lt v.s.degree)
  have radix := u.byScale (j:=0) args rfl (radix_lt v)
  have digits := u.byScale (j:=1) args rfl h.fields.2.1
  have shift := u.byScale (j:=3) args rfl (shift_lt v)
  have retained := u.byScale (j:=4) args rfl h.fields.1
  have dst := u.byScale (j:=5) args rfl h.fields.2.2.1
  have bal := u.byOffset (j:=2) args rfl (bool_lt v.balanced)
  have width := u.byOffset (j:=6) args rfl h.fields.2.2.2
  have cmpct := u.byOffset (j:=7) args rfl (bool_lt v.compact)
  have sm := u.byOffset (j:=8) args rfl (bool_lt v.small)
  have ir := u.byOffset (j:=9) args rfl (inverse_lt v.radixWord)
  have ik := u.byOffset (j:=10) args rfl (inverse_lt v.retained)
  have cmp := Regs.guard t (size_eq h) h.limit
  have ix := congrArg some (Regs.index t)
  have count := congrArg some (size_eq h)
  have stride := congrArg some (Regs.step v.call)
  let reads : List Scalar.Access :=
    [.load L.paramsAddr,.load L.inViewsDescAddr,.load L.outViewsDescAddr,.load v.s.limbs,
     .load v.radixWord,.load v.digits,.load v.shiftWord,.load v.limbs,.load v.s.cols,
     .load v.s.rows,.load v.s.degree,.load v.retained]
  rw [Cycle.head]
  split
  · rename_i active
    have enter := congrArg some (cmp.trans (decide_eq_false (Nat.not_le.mpr active)))
    rw [Input.cycle]
    refine through (path:=.block 28 reads (.branch false
      (.block 17 [.load (inverse v.s.cols),.load (inverse v.s.degree),.load (inverse v.radixWord),.load (inverse v.retained),.load v.small.toNat,.load v.compact.toNat,.load v.width,.load v.balanced.toNat,.load v.s.width]
      .stop))) (d.code t) ?_
    exact path%[p0,p1,p2,1,limbs,4,radix,digits,shift,dst,7,cols,rows,1,degree,1,retained,2,enter,
      ic,idg,ir,ik,sm,cmpct,width,bal,word,8,rfl,rfl,ix,count,stride,kept% 22]
  · rename_i idle
    have leave := congrArg some (cmp.trans (decide_eq_true (Nat.le_of_not_gt idle)))
    rw [show (v.cycle L).last = 257 by unfold Input.cycle;rfl]
    refine through (path:=.block 28 reads (.branch true .stop)) (d.code t) ?_
    exact path%[p0,p1,p2,1,limbs,4,radix,digits,shift,dst,7,cols,rows,1,degree,1,retained,2,leave,
      rfl,rfl,True.intro]

namespace Input

def start (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  point 86 ([(82,v.s.atWord v.x (v.src i)),(73,v.q i%B),(70,v.l i),
    (60,v.poly i),(63,v.r i),(66,v.s.j i),(65,Mod64.cut i v.s.degree)] ++ v.regs L i)

def origin (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(60,v.poly i),(63,v.r i),(66,v.s.j i),(65,Mod64.cut i v.s.degree)] ++ v.regs L i

def centered (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  point 106 ([(104,v.magnitude i),(102,IntOp.bit (v.negative i))] ++ v.origin L i)

def roundedAt (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) :=
  point 121 ([(104,v.seed i),(102,IntOp.bit (v.negative i))] ++ v.origin L i)

def fixed (v : Input) (L : PtxHeapLayout 1 1) (i : ℕ) : Bindings :=
  [(131,low (v.group i) v.digits),(134,v.col i),(135,v.first i),(137,v.stop i),
    (138,DoubleWord.minus i (Mod64.cut i v.s.degree)),(66,v.s.j i),
    (102,IntOp.bit (v.negative i))] ++ v.regs L i

def digitAt (v : Input) (L : PtxHeapLayout 1 1) (i d : ℕ) :=
  point 143 ([(104,v.remaining i d),(121,d)] ++ v.fixed L i)

def between (v : Input) (L : PtxHeapLayout 1 1) (i d : ℕ) :=
  point 251 ((121,d)::(104,v.remaining i (d+1))::v.fixed L i)
end Input

end SigabaNeo.Lattices.GPU.Runtime.Decompose
