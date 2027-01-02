import SigabaNeoStd.Lattices.GPU.Runtime.GaussianOne

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7800000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! Range checks before computing the acceptance probability. A zero
center word selects the full unsigned word range. -/
open IntOp
variable {z on : Bool}

def checkRegs (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ)
    (z : Bool) (c : Cursor) (on : Bool) :=
  [(251,on.toNat),(248,c.left v.words),(138,k)] ++ tapeRegs v L i c ++
    propRegs x z ++ outerRegs v L i j

def rangeStart (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ)
    (z : Bool) (c : Cursor) (on : Bool) :=
  point 400 (checkRegs v L i j k x z c on)

def ratioStart (v : Input) (L : PtxHeapLayout 0 1) (i j k x : ℕ) (z : Bool) (c : Cursor) :=
  point 427 (checkRegs v L i j k x z c true)

def outsideTest (x sign : ℕ) :=
  let neg := AluOp.apply (.setp .ne 64 true) [sign,0]
  let limit := IntOp.choose (2^63) (2^63-1) neg
  either (both (AluOp.apply (.setp .eq 64 true) [x,0]) neg)
    (AluOp.apply (.setp .gt 64 false) [x,limit])

theorem outside_eq (hx : x < B) (hy : y < B) :
    IntOp.taken (outsideTest x y) = Input.outside x (decide (y ≠ 0)) := by
  rw [outsideTest,ne64 hy (by decide),eq64 hx (by decide),both_eq,choose_eq,
    gtU_eq hx (by split <;> decide),either_eq,taken_bit]
  rfl

theorem checkOutside (d : Device v.call P L code) (i j k : ℕ) (hx : x < B)
    (on : Bool) (r : Draw) (b : r.value < B) :
    let z := decide (r.value ≠ 0)
    let good := on && r.ok
    Through P t R W M (oneEnd v L i j (.sign k x) on r) M
      (if Input.outside x z then rejected v L i j r.cur good else rangeStart v L i j k x z r.cur good) := by
  dsimp only
  have cmp := outside_eq hx b
  split
  · rename_i stop
    have take := congrArg some (cmp.trans stop)
    refine through (path:=.block 8 [] (.branch true .stop)) (d.code t) ?_
    exact path%[8,take,rfl,rfl,kept% 31]
  · rename_i go
    have take := congrArg some (cmp.trans (Bool.eq_false_iff.mpr go))
    have neg := congrArg some (ne64 b (by decide : 0 < B))
    refine through (path:=.block 8 [] (.branch false .stop)) (d.code t) ?_
    exact path%[8,take,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,neg,kept% 27]

def centered (v : Input) (x : ℕ) := modWord x (v.center%B) (inverse v.center)

theorem centered_eq (h : Valid v) (hx : x < B) : centered v x = x%v.center := by
  rw [centered,← upper,reduce_eq hx h.center h.centerMax]

theorem secondTest (h : Valid v) (hx : x < B) (nz : v.center%B ≠ 0) (on : Bool) :
    IntOp.taken (either (dead on.toNat)
      (AluOp.apply (.setp .gt 64 false) [minus (v.center%B) (centered v x),v.bound])) =
      (!on || decide (v.bound < v.center-x%v.center)) := by
  have := h.bound
  have l := (h.centerMax.lt_of_ne (fun e => nz (by rw [e,Nat.mod_self])))
  have := Nat.mod_lt x h.center
  rw [centered_eq h hx,Nat.mod_eq_of_lt l,Sample.diff_eq l (by omega),
    gtU_eq (by omega) (by omega),dead_eq,either_eq,taken_bit]

theorem rangeRun (h : Valid v) (d : Device v.call P L code) (access : Accesses P.init M R)
    (i j k : ℕ) (hx : x < B) (z : Bool) (c : Cursor) (on : Bool) :
    Through P t R W M (rangeStart v L i j k x z c on) M
      (if v.far x || !on then rejected v L i j c on else ratioStart v L i j k x z c) := by
  have u := source (d.io t) access
  have args : v.call.params = v.s.params v.args := rfl
  have mu := u.fixed (j:=10) args rfl (inverse_lt v.center)
  have small := h.bound
  have cmp : IntOp.taken (AluOp.apply (.setp .gt 64 false) [centered v x,v.bound]) =
      decide (v.bound < x%v.center) := by
    rw [centered_eq h hx,gtU_eq ((Nat.mod_lt _ h.center).trans_le h.centerMax) (by omega),taken_bit]
  by_cases far : v.bound < x%v.center
  · have take := congrArg some (cmp.trans (decide_eq_true far))
    have zero := taken_bit (decide (v.center%B = 0))
    by_cases full : v.center%B = 0
    · have plain := congrArg some (zero.trans (decide_eq_true full))
      simp only [Input.far,far,full,decide_true,Bool.true_or,Bool.true_and,ite_true]
      refine through (path:=.block 8 [.load (inverse v.center)] (.branch true (.block 2 []
        (.branch true .stop)))) (d.code t) ?_
      exact path%[mu,7,take,2,plain,rfl,rfl,kept% 31]
    have plain := congrArg some (zero.trans (decide_eq_false full))
    have test := secondTest h hx full on
    simp only [Input.far,decide_eq_true far,decide_eq_false full,Bool.false_or,Bool.true_and]
    rw [Bool.or_comm]
    split
    · rename_i yes
      have skip := congrArg some (test.trans yes)
      refine through (path:=.block 8 [.load (inverse v.center)] (.branch true (.block 2 []
        (.branch false (.block 7 [] (.branch true .stop)))))) (d.code t) ?_
      exact path%[mu,7,take,2,plain,7,skip,rfl,rfl,kept% 31]
    · rename_i no
      have skip := congrArg some (test.trans (Bool.eq_false_iff.mpr no))
      have live : on = true := by cases on <;> simp_all
      have bit := congrArg some (congrArg Bool.toNat live)
      refine through (path:=.block 8 [.load (inverse v.center)] (.branch true (.block 2 []
        (.branch false (.block 7 [] (.branch false (.branch true .stop))))))) (d.code t) ?_
      exact path%[mu,7,take,2,plain,7,skip,rfl,rfl,rfl,bit,kept% 34]
  · have take := congrArg some (cmp.trans (decide_eq_false far))
    cases on
    · simp only [Input.far,decide_eq_false far,Bool.false_and,Bool.false_or,Bool.not_false,ite_true]
      refine through (path:=.block 8 [.load (inverse v.center)] (.branch false (.branch true
        (.block 4 [] (.branch true .stop))))) (d.code t) ?_
      exact path%[mu,7,take,rfl,4,rfl,rfl,rfl,kept% 31]
    · simp only [Input.far,decide_eq_false far,Bool.false_and,Bool.false_or,Bool.not_true,
        Bool.false_eq_true,ite_false]
      refine through (path:=.block 8 [.load (inverse v.center)] (.branch false (.branch true
        (.block 4 [] (.branch false .stop))))) (d.code t) ?_
      exact path%[mu,7,take,rfl,4,rfl,rfl,rfl,kept% 35]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
