import SigabaNeoStd.Lattices.GPU.Runtime.GaussianFraction

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 6500000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
def expEnd (v : Input) (L : PtxHeapLayout 0 1) (i j x : ℕ) (z : Bool) (r : Draw) :=
  point 969 ([(463,r.value),(135,r.ok.toNat),(136,r.cur.left v.words)] ++
    tapeRegs v L i r.cur ++ propRegs x z ++ outerRegs v L i j)

theorem belowLimit (i : ℕ) (ok : c.Valid v.words) (pos : 0 < n) (l : n < B) :
    let r := v.below i n c
    r.cur.Valid v.words ∧ v.budget r.cur ≤ v.budget c ∧ r.value < n := by
  by_cases z : n = 1
  · rw [Input.below,ite_eq_left z];exact ⟨ok,le_rfl,pos⟩
  obtain ⟨a,b⟩ := below_ok i ok (by omega : 2 ≤ n) l
  exact ⟨a.valid,a.le,b⟩

/-- Execution of the exponential test for a proper fraction. The returned
bit is the parity of the first failed continuation. -/
theorem expRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j x : ℕ) (z : Bool) (b : a < v.denom)
    (ok : c.Valid v.words) (pos : 0 < n) (l : n+v.budget c < B) (fuel : v.budget c < f) :
    Through P t R W M (beginBelow v L i j (.frac a x z) n c) M
      (expEnd v L i j x z (v.expFrom i a n c f)) := by
  induction f generalizing n c with
  | zero => omega
  | succ f ih =>
    have m : n < B := by omega
    refine (belowRun h d hi access j ok (.frac a x z) pos m).chain ?_
    obtain ⟨valid,le,lt⟩ := belowLimit i ok pos m
    have test := nonzero (lt.trans m)
    rw [Input.expFrom];split
    · rename_i nz
      have take := congrArg some (test.trans (decide_eq_true nz))
      refine through (path:=.block 1 [] (.branch true (.block 3 [] .stop))) (d.code t) ?_
      exact path%[1,take,3,rfl,rfl,congrArg some (parity_eq n),kept% 34]
    rename_i nz
    have take := congrArg some (test.trans (decide_eq_false nz))
    have diff := congrArg some ((congrArg IntOp.taken (pair_same
      (b.trans (denLimit h)) (denLimit h))).trans ((taken_bit _).trans (decide_eq_false b.ne)))
    let r := v.below i n c
    have start : Through P t R W M (endBelow v L i j (some (.frac a x z)) n r) M
        (fracHead v L i j a x z n a r.cur r.ok) := by
      refine through (path:=.block 1 [] (.branch false (.block 5 [] (.branch false (.block 2 []
        .stop))))) (d.code t) ?_
      exact path%[1,take,5,diff,2,rfl,rfl,kept% 40]
    have bits := fractionRun (t:=t) (W:=W) h d hi access j a x z n valid b (on:=r.ok)
      (f:=v.budget r.cur+2) (by unfold r;split <;> omega)
    refine (start.chain bits).chain ?_
    obtain ⟨valid₂,_,bound,spent⟩ := fraction_ok h i valid a (v.budget r.cur+2) r.ok
    have test₂ := (congrArg IntOp.taken (zero16_eq bound)).trans (taken_bit _)
    dsimp only
    split
    · rename_i stop
      have done := congrArg some (test₂.trans (decide_eq_true stop))
      refine through (path:=.block 1 [] (.branch true (.block 3 [] .stop))) (d.code t) ?_
      exact path%[1,done,3,rfl,rfl,congrArg some (parity_eq n),kept% 34]
    rename_i more
    have done := congrArg some (test₂.trans (decide_eq_false more))
    split
    · rename_i good
      have strict := (spent more good).trans_le le
      unfold r at strict
      have add := inc (by omega : n+1 < B)
      refine Through.chain ?_ (ih valid₂ (by omega : 0 < n+1) (by omega) (by omega))
      unfold fracEnd
      simp only [r,good]
      refine through (path:=.block 1 [] (.branch false (.block 6 [] (.branch false (.branch true
        .stop))))) (d.code t) ?_
      exact path%[1,done,6,rfl,rfl,rfl,rfl,congrArg some add,kept% 39]
    · rename_i failed
      have e := Bool.eq_false_iff.mpr failed
      unfold fracEnd
      simp only [r,e]
      refine through (path:=.block 1 [] (.branch false (.block 6 [] (.branch true
        .stop)))) (d.code t) ?_
      exact path%[1,done,6,rfl,rfl,rfl,kept% 35]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
