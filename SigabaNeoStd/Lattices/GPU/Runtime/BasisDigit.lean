import SigabaNeoStd.Lattices.GPU.Runtime.BasisLoad

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 11800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout 1 1) (i k : ℕ)
def delta := (v.stream i).diff k ((v.stream i).value k%v.q i k)
def difference :=
  if v.s.width = 4 then point 303 ((261,v.delta i k)::v.colRegs L i k)
  else point 627 ((518,v.delta i k)::v.colRegs L i k)
def recovered :=
  if v.s.width = 4 then point 381 ([(323,v.digit i k),(322,v.slotAt L i k),(114,v.q i k%B)]
    ++ v.digitRegs L i k)
  else point 705 ([(580,v.digit i k),(579,v.slotAt L i k),(369,v.q i k%B)]
    ++ v.digitRegs L i k)
end Input

theorem subtractColumn (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.size i) :
    Through P t R W M (v.evaluated L i k ((v.stream i).value k%v.q i k)) M
      (v.difference L i k) := by
  have diff := congrArg some (Mixed.delta (s:=v.stream i) (k:=k) (h.q hi hk).1 (h.q hi hk).2
    (Nat.mod_lt (v.atSource i k).factor (by decide))
    (h.shape.at_lt v.x ((v.atSource i k).index*v.s.degree+v.baseAt i)))
  rw [Input.evaluated,Input.difference,Input.colRegs,Input.digitRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    refine through (path:=.block 76 [] .stop) (d.code t) ?_
    exact path%[76,rfl,rfl,diff,kept% 42]
  · simp only [hw,ite_false]
    refine through (path:=.block 76 [] .stop) (d.code t) ?_
    exact path%[76,rfl,rfl,diff,kept% 43]

theorem recoverColumn (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.size i) (r : Accesses P.init M R) :
    Through P t R W M (v.difference L i k) M (v.recovered L i k) := by
  have u := Regs.source (d.io t) r
  have inv := sourceLoad (l:=2) h u hi hk (by decide)
  have val := congrArg some (Mixed.recovered (s:=v.stream i) (k:=k) (h.q hi hk).1 (h.q hi hk).2
    (Nat.mod_lt (v.atSource i k).inverse (by decide)))
  rw [Input.difference,Input.recovered,Input.colRegs,Input.digitRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    refine through (path:=.block 78 [.load ((v.atSource i k).inverse%B)] .stop) (d.code t) ?_
    exact path%[inv,77,rfl,rfl,val,kept% 38]
  · simp only [hw,ite_false]
    refine through (path:=.block 78 [.load ((v.atSource i k).inverse%B)] .stop) (d.code t) ?_
    exact path%[inv,77,rfl,rfl,val,kept% 39]


end SigabaNeo.Lattices.GPU.Runtime.Basis
