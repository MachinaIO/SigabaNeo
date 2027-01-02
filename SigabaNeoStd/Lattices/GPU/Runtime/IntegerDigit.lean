import SigabaNeoStd.Lattices.GPU.Runtime.IntegerLoad
import SigabaNeoStd.Lattices.GPU.Runtime.MixedTraverse

namespace SigabaNeo.Lattices.GPU.Runtime.Integers
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 10300000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout v.arity 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r : ℕ}

namespace Input
variable (v : Input) (L : PtxHeapLayout v.arity 1) (i k : ℕ)
def delta := (v.stream i).diff k ((v.stream i).value k%v.q k)
def difference :=
  if v.s.width = 4 then point 292 ((245,v.delta i k)::v.colRegs L i k)
  else point 593 ([(483,v.delta i k),(423,Mixed.slot L.paramsAddr v.origin k)] ++ v.colRegs L i k)
def recovered :=
  if v.s.width = 4 then point 367 ([(304,v.digit i k),(74,k)] ++ v.frame L i)
  else point 668 ([(542,v.digit i k),(309,k)] ++ v.frame L i)
end Input

theorem subtractColumn (h : Valid v) (d : Device v.call P L code) (hk : k < v.s.limbs) :
    Through P t R W M (v.evaluated L i k ((v.stream i).value k%v.q k)) M
      (v.difference L i k) := by
  have diff := congrArg some (Mixed.delta (s:=v.stream i) (k:=k) (h.q hk).1 (h.q hk).2
    (Nat.mod_lt (v.src k).factor (by decide))
    (h.shape.at_lt v.x ((v.src k).index*v.s.degree+v.baseAt i)))
  rw [Input.evaluated,Input.difference,Input.colRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    refine through (path:=.block 76 [] .stop) (d.code t) ?_
    exact path%[76,rfl,rfl,diff,kept% 34]
  · simp only [hw,ite_false]
    refine through (path:=.block 80 [] .stop) (d.code t) ?_
    exact path%[80,rfl,rfl,diff,kept% 35]

theorem recoverColumn (h : Valid v) (d : Device v.call P L code) (hk : k < v.s.limbs)
    (r : Accesses P.init M R) :
    Through P t R W M (v.difference L i k) M (v.recovered L i k) := by
  have u := Regs.source (d.io t) r
  have inv := Mixed.lookup (b:=0) (i:=k) (j:=2) (head:=v.header) (tail:=v.multiplier)
    (m:=v.s.limbs) (src:=v.src) u (s:=v.s) rfl (origin_eq v) hk (by decide)
    (show (v.src k).inverse%B < B from Nat.mod_lt _ (by decide))
  have val := congrArg some (Mixed.recovered (s:=v.stream i) (k:=k) (h.q hk).1 (h.q hk).2
    (Nat.mod_lt (v.src k).inverse (by decide)))
  rw [Input.difference,Input.recovered,Input.colRegs]
  by_cases hw : v.s.width = 4
  · simp only [hw,ite_true]
    refine through (path:=.block 75 [.load ((v.src k).inverse%B)] .stop) (d.code t) ?_
    exact path%[inv,74,rfl,rfl,val,kept% 28]
  · simp only [hw,ite_false]
    refine through (path:=.block 75 [.load ((v.src k).inverse%B)] .stop) (d.code t) ?_
    exact path%[inv,74,rfl,rfl,val,kept% 28]


end SigabaNeo.Lattices.GPU.Runtime.Integers
