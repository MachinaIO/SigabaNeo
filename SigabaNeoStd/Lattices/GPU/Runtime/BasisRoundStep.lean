import SigabaNeoStd.Lattices.GPU.Runtime.BasisRoundState

namespace SigabaNeo.Lattices.GPU.Runtime.Basis
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 13000000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M N A : Mem} {t : v.call.Id} {i j k m n a b x y z r l u : ℕ}

theorem roundStart (h : Valid v) (d : Device v.call P L code) (hi : i < v.work) :
    Through P t R W M (v.rounding L i k) M (v.roundHead i k 0 L) := by
  have take := congrArg some ((zero64 (h.size64 hi)).trans (decide_eq_false (h.size hi).1.ne'))
  have init := (v.stream i).initial (v.p k)
  have q := congrArg some init.1.symm
  have half := congrArg some (congrArg Bool.toNat init.2.symm)
  rw [Input.roundHead,ite_eq_left (h.size hi).1]
  refine through (path:=.block 3 [] (.branch false (.block 6 [] .stop))) (d.code t) ?_
  exact path%[3,take,6,rfl,rfl,q,rfl,half,kept% 41]

theorem roundProduct (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (hj : j < v.size i) (no : v.weighted = false) (r : Ready v P i M) :
    Through P t (v.access i) W M (v.roundHead i k j L) M (v.dividing i k j L) := by
  have u := Regs.source (d.io t) r.source
  have args : v.call.params = v.s.params v.args := rfl
  have data := savedLoad h d t hi no (r.saved no) le_rfl hj
  have idx := sourceLoad (l:=0) h u hi hj (by decide)
  have modulus := u.field args (h.atIndex hi hj) rfl
  have eq := numerator_eq h hi hk hj
  have lo := congrArg some (congrArg Prod.fst eq)
  have top := congrArg some (congrArg Prod.snd eq)
  rw [Input.roundHead,ite_eq_left hj]
  refine through (path:=
    .block 27 [.load (v.digit i j),.load ((v.atSource i j).index),.load (v.q i j%B)]
    .stop) (d.code t) ?_
  exact path%[3,data,19,idx,2,modulus,rfl,rfl,lo,top,kept% 45]

theorem roundDivide (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hk : k < v.limbs) (hj : j < v.size i) (r : Accesses P.init M R) :
    Through P t R W M (v.dividing i k j L) M (v.divided i k j L) := by
  obtain ⟨pos,lim⟩ := h.q hi hj
  have test := zero64 (Nat.mod_lt (v.q i j) (by decide : 0 < B))
  rcases Nat.eq_or_lt_of_le lim with e|lt
  · have zero : v.q i j%B = 0 := by rw [e,Nat.mod_self]
    have take := congrArg some (test.trans (decide_eq_true zero))
    have rem := congrArg some (fullBase h hi k hj e).2
    have q := congrArg some (fullBase h hi k hj e).1
    refine through (path:=.block 1 [] (.branch true (.block 1 [] .stop))) (d.code t) ?_
    exact path%[1,take,1,rfl,rfl,rem,q,congrArg some zero.symm,kept% 44]
  · have take := congrArg some (test.trans (decide_eq_false (by
      rw [Nat.mod_eq_of_lt lt];exact pos.ne')))
    have args : v.call.params = v.s.params v.args := rfl
    have mu := (Regs.source (d.io t) r).pair args (h.atIndex hi hj) rfl
    rw [Input.dividing,Input.divided,Nat.mod_eq_of_lt lt]
    rw [Nat.mod_eq_of_lt lt] at take
    have val := quotient_eq h hi hk hj lt
    have q := congrArg some (congrArg Prod.fst val)
    have rem := congrArg some (congrArg Prod.snd val)
    refine through (path:=.block 1 [] (.branch false
      (.block 80 [.load ((Wide.mu (v.q i j)).2),.load ((Wide.mu (v.q i j)).1)] (.branch true
      .stop)))) (d.code t) ?_
    exact path%[1,take,4,mu.2,2,mu.1,72,rfl,rfl,rfl,rem,q,kept% 45]

theorem roundNext (h : Valid v) (d : Device v.call P L code) (hi : i < v.work)
    (hj : j < v.size i) :
    Through P t R W M (v.divided i k j L) M (v.roundHead i k (j+1) L) := by
  have flag := congrArg some (half_eq h hi k hj)
  have test := Mixed.next (h.size64 hi) hj
  rw [Input.roundHead]
  split
  · rename_i more
    have take := congrArg some (test.trans (decide_eq_true more))
    have next := congrArg some (inc (more.trans (h.size64 hi)))
    refine through (path:=.block 26 [] (.branch true .stop)) (d.code t) ?_
    exact path%[26,take,rfl,rfl,rfl,next,flag,kept% 41]
  · rename_i last
    have e : j+1 = v.size i := by omega
    have take := congrArg some (test.trans (decide_eq_false last))
    have q := congrArg (fun z => some (v.quot i k z)) e
    have finalCarry := flag.trans (congrArg (fun z => some (v.half i k z).toNat) e)
    refine through (path:=.block 26 [] (.branch false .stop)) (d.code t) ?_
    exact path%[26,take,rfl,rfl,finalCarry,q,kept% 39]


end SigabaNeo.Lattices.GPU.Runtime.Basis
