import SigabaNeoStd.Lattices.GPU.Runtime.IntegerState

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
variable (v : Input) (L : PtxHeapLayout v.arity 1) (i k : ℕ)
def current :=
  if k < v.s.limbs then
    if v.s.width = 4 then point 82 ((74,k)::v.frame L i)
    else point 376 ((309,k)::v.frame L i)
  else v.converted L i
def colRegs : Bindings :=
  let f := (v.src k).factor%B
  let a := v.raw i k
  let u := Wide.mu (v.q k)
  let loc := Mixed.slot L.paramsAddr v.origin k
  if v.s.width = 4 then
    [(95,low f a),(94,DoubleWord.high f a),(96,u.2),(97,u.1),(98,v.q k%B),
      (79,loc),(74,k)] ++ v.frame L i
  else
    [(329,low f a),(328,DoubleWord.high f a),(330,u.2),(331,u.1),(332,v.q k%B),
      (313,loc),(309,k)] ++ v.frame L i
def collected :=
  if v.s.width = 4 then point 106 ((75,0)::v.colRegs L i k)
  else point 399 (v.colRegs L i k)
def evaluated (x : ℕ) :=
  if v.s.width = 4 then point 216 ((75,x)::v.colRegs L i k)
  else point 513 ((342,x)::v.colRegs L i k)
def inner (j x : ℕ) :=
  if j = 0 then v.evaluated L i k x
  else if v.s.width = 4 then point 110 ([(100,j),(75,x)] ++ v.colRegs L i k)
  else point 411 ([(343,j),(342,x),(338,plus L.scratchAddr (scaled (v.scratch i (j-1)) 3)),
    (341,Mixed.slot L.paramsAddr v.origin (j-1))] ++ v.colRegs L i k)
end Input

theorem origin_eq (v : Input) :
    v.origin = (9+3*v.s.limbs+v.header.length+3*0)%B := by
  simp only [Input.origin,low_eq,plus_eq,base,Nat.mod_add_mod,show v.header.length=7 from rfl]
  congr 1;ring

theorem address (h : Valid v) (hi : i < v.work) (ok : v.pos i < v.s.degree)
    (hk : k < v.s.limbs) :
    plus (low (plus (v.src k).index (low (v.poly i) v.s.limbs)) v.s.degree) (v.pos i) =
      (v.src k).index*v.s.degree+v.baseAt i := by
  simp only [plus_eq,low_eq,base,Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  rw [show ((v.src k).index+v.poly i*v.s.limbs)*v.s.degree+v.pos i =
    (v.src k).index*v.s.degree+v.baseAt i by unfold Input.baseAt Shape.stride;ring]
  exact Nat.mod_eq_of_lt ((h.src hi ok hk).trans (h.shape.bound.trans (by decide)))

theorem beginConvert (h : Valid v) (d : Device v.call P L code) :
    Through P t R W M (v.converting L i) M (v.current L i 0) := by
  have w := isFour h.shape.width_lt
  rw [Input.current,ite_eq_left h.shape.limbs]
  split
  · rename_i yes
    have take := congrArg some (w.trans (decide_eq_true yes))
    refine through (path:=.block 1 [] (.branch true (.block 1 [] .stop))) (d.code t) ?_
    exact path%[1,take,1,rfl,rfl,kept% 28]
  · rename_i no
    have take := congrArg some (w.trans (decide_eq_false no))
    refine through (path:=.block 1 [] (.branch false (.branch true (.block 1 []
      .stop)))) (d.code t) ?_
    exact path%[1,take,rfl,1,rfl,rfl,kept% 28]

theorem loadColumn (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (ok : v.pos i < v.s.degree) (hk : k < v.s.limbs) (r : Accesses P.init M R) :
    Through P t R W M (v.current L i k) M (v.collected L i k) := by
  have u := Regs.source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have idx := Mixed.lookup (b:=0) (i:=k) (j:=0) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) hk (by decide)
    ((h.index k hk).trans h.shape.small.2.2.2.1)
  have factor := Mixed.lookup (b:=0) (i:=k) (j:=1) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) hk (by decide)
    (show (v.src k).factor%B < B from Nat.mod_lt _ (by decide))
  have modulus := u.field args (h.index k hk) rfl
  have mu := u.pair args (h.index k hk) rfl
  rw [Input.current,ite_eq_left hk,Input.collected,Input.colRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    have data := u.genericAt (v:=v.s.matrix v.x) 0 rfl (h.src hi ok hk) (j:=2) hw (by decide)
    have read := move data (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 2) (address h hi ok hk))
    refine through (path:=
      .block 24 [.load ((v.src k).index),.load (v.raw i k),.load ((v.src k).factor%B),.load ((Wide.mu (v.q k)).2),.load ((Wide.mu (v.q k)).1),.load (v.q k%B)]
      .stop) (d.code t) ?_
    exact path%[5,idx,11,read,factor,2,mu.2,mu.1,modulus,rfl,rfl,kept% 35]
  · simp only [hw,ite_false]
    have data := u.genericAt (v:=v.s.matrix v.x) 0 rfl (h.src hi ok hk) (j:=3)
      (h.shape.width.resolve_left hw) (by decide)
    have read := move data (congrArg (fun z => IntOp.ptr (L.inAddrs 0) z 3) (address h hi ok hk))
    refine through (path:=
      .block 23 [.load ((v.src k).index),.load (v.raw i k),.load ((v.src k).factor%B),.load ((Wide.mu (v.q k)).2),.load ((Wide.mu (v.q k)).1),.load (v.q k%B)]
      .stop) (d.code t) ?_
    exact path%[4,idx,11,read,factor,2,mu.2,mu.1,modulus,rfl,rfl,kept% 34]


end SigabaNeo.Lattices.GPU.Runtime.Integers
