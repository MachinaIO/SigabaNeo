import SigabaNeoStd.Lattices.GPU.Runtime.MonomialArgs

namespace SigabaNeo.Lattices.GPU.Runtime.Monomial
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! Each active lane first reads the modulus and mode. The evaluation branch
also reads the per-limb root, in the same order as the NTT. -/

def modes (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  let rs := [(134,v.s.j i),(146,v.s.q i%B),(151,(Wide.mu (v.s.q i)).2)] ++ v.regs L i
  if v.eval then
    point 179 ([(143,v.s.limb i),(150,pairAddr L.paramsAddr v.s.limbs (v.s.limb i))] ++ rs)
  else point 272 rs

def finalValue (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  point 552 ((433,v.value i)::v.regs L i)

def powers (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  [(227,v.s.atWord v.x i),(146,v.s.q i%B),(151,(Wide.mu (v.s.q i)).2),
   (158,(Wide.mu (v.s.q i)).1)] ++ v.regs L i

def evaluate (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  point 298 ([(222,v.e i),(157,v.root i)] ++ powers v L i)

theorem select (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) :
    Through P t R W M ((v.cycle L).body i) M (modes v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have b : i < B := hi.trans (h.limit.trans (by decide))
  have l := Regs.limb h.shape b
  have q := u.modulus args h.shape b
  have pair := u.pair args (h.shape.limb i) l
  have mode := u.byScale (j:=0) args rfl (bool_lt v.eval)
  have j := congrArg some (mod_eq b h.shape.degree h.shape.small.2.2.1)
  cases ev : v.eval
  · have take := congrArg some ((flag v.eval).trans (decide_eq_true ev))
    simp only [modes,ev,Bool.false_eq_true,ite_false]
    refine through (path:=
      .block 25 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).2),.load v.eval.toNat] (.branch true
      .stop)) (d.code t) ?_
    exact path%[17,q,4,pair.2,mode,1,take,rfl,rfl,j,kept% 23]
  · have take := congrArg some ((flag v.eval).trans (decide_eq_false (by simp [ev])))
    have addr := congrArg some (congrArg (pairAddr L.paramsAddr v.s.limbs) l)
    simp only [modes,ev,ite_true]
    refine through (path:=
      .block 25 [.load (v.s.q i%B),.load ((Wide.mu (v.s.q i)).2),.load v.eval.toNat]
      (.branch false .stop)) (d.code t) ?_
    exact path%[17,q,4,pair.2,mode,1,take,rfl,rfl,congrArg some l,addr,j,kept% 23]

theorem rootAddress (p n k : ℕ) :
    offset (plus p (scaled (plus (plus (low n 3) 13) k) 3)) 0 =
      offset p (8*(9+3*n+(4+k))) := by
  simp only [offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,base,Nat.mod_add_mod,
    Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_zero,Nat.mod_mod]
  congr 1
  ring

theorem rootAt (h : Valid v) (ev : v.eval = true) (i : ℕ) :
    v.args[4+v.s.limb i]? = some (v.roots (v.s.limb i)) := by
  rw [Input.args,ite_eq_left ev,List.getElem?_append_right (by simp)]
  simp [h.shape.limb i]

theorem exponent (h : Valid v) (ev : v.eval = true) (i : ℕ) :
    Wide.product (BitReverse.order v.s.degree (v.s.j i)) v.k v.s.period = v.e i := by
  rw [h.shape.order (h.radix ev),Wide.product_eq
    ((Shape.exponent_lt (h.radix ev) i).trans h.shape.period.2)
    (h.k.trans h.shape.period.2) h.shape.period.1 h.shape.period.2.le]
  rfl

theorem rootLoad (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (ev : v.eval = true) :
    Through P t R W M (modes v L i) M (evaluate v L i) := by
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have pair := u.pair args (h.shape.limb i) rfl
  have root := move (u.scalar args (v.s.has_arg (rootAt h ev i))) (rootAddress ..)
  have e := exponent h ev i
  rw [Wide.product,Wide.reduce,Nat.mod_eq_of_lt h.shape.period.2] at e
  have w := isFour h.shape.width_lt
  simp only [modes,ev,ite_true]
  rcases h.shape.width with width|width
  · have take := congrArg some (w.trans (decide_eq_true width))
    have read := u.genericAt (v:=v.s.matrix v.x) 1 rfl hi (j:=2) width (by decide)
    refine through (path:=
      .block 87 [.load (v.root i),.load ((Wide.mu (v.s.q i)).1),.load (L.inAddrs 1)] (.branch true
      (.block 3 [.load (v.s.atWord v.x i)] (.branch true .stop)))) (d.code t) ?_
    exact path%[3,root,pair.1,80,u.input 1,1,take,2,read,rfl,rfl,rfl,congrArg some e,kept% 26]
  · have take := congrArg some (w.trans (decide_eq_false (by omega)))
    have read := u.genericAt (v:=v.s.matrix v.x) 1 rfl hi (j:=3) width (by decide)
    refine through (path:=
      .block 87 [.load (v.root i),.load ((Wide.mu (v.s.q i)).1),.load (L.inAddrs 1)]
      (.branch false (.branch true (.block 3 [.load (v.s.atWord v.x i)] .stop)))) (d.code t) ?_
    exact path%[3,root,pair.1,80,u.input 1,1,take,rfl,2,read,rfl,rfl,congrArg some e,kept% 26]

end SigabaNeo.Lattices.GPU.Runtime.Monomial
