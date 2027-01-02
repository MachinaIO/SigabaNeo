import SigabaNeoStd.Lattices.GPU.Runtime.GaussianReadRun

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

open IntOp
variable {s : Site}

theorem retryRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (ok : c.Valid v.words)
    (boxOnly : s = none → n = v.bound+1) (b : 2 ≤ n) (l : n < B) (fuel : v.budget c < f) :
    Through P t R W M (beforeRead v L i j s n c) M
      (endBelow v L i j s n (v.retry i n c f)) := by
  induction f generalizing c with
  | zero => omega
  | succ f ih =>
    refine (readRun h d hi access j ok boxOnly b l).chain ?_
    obtain ⟨pos,le⟩ := length_width b l
    have u := read_spent v i ok pos le
    have lb := ((read_ok v i ok le).2.2.2.2).trans_le (Cursor.lower _ le)
    have cmp := reject_eq lb l (v.read i c (length (n-1))).ok
    rw [Input.retry]
    split
    · rename_i more
      have live := (Bool.and_eq_true _ _ |>.mp more).1
      have success := congrArg some (congrArg Bool.toNat live)
      have take := congrArg some (cmp.trans more)
      have := u.strict live
      refine Through.chain ?_ (ih u.valid (by omega))
      cases s with
      | none =>
        refine through (path:=.block 6 [] (.branch true .stop)) (d.code t) ?_
        exact path%[6,take,rfl,rfl,rfl,success,kept% 33]
      | some phase =>
        cases phase with
        | geo k =>
          refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
          exact path%[4,take,rfl,rfl,rfl,success,kept% 35]
        | whole k q a x z =>
          refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
          exact path%[4,take,rfl,rfl,rfl,success,kept% 43]
        | frac a x z =>
          refine through (path:=.block 4 [] (.branch true .stop)) (d.code t) ?_
          exact path%[4,take,rfl,rfl,rfl,success,kept% 38]
    · rename_i last
      have take := congrArg some (cmp.trans (Bool.eq_false_iff.mpr last))
      cases s with
      | none =>
        refine through (path:=.block 6 [] (.branch false (.branch true .stop))) (d.code t) ?_
        exact path%[6,take,rfl,rfl,rfl,kept% 34]
      | some phase =>
        cases phase with
        | geo k =>
          refine through (path:=.block 4 [] (.branch false (.branch true .stop))) (d.code t) ?_
          exact path%[4,take,rfl,rfl,rfl,kept% 36]
        | whole k q a x z =>
          refine through (path:=.block 4 [] (.branch false (.branch true .stop))) (d.code t) ?_
          exact path%[4,take,rfl,rfl,rfl,kept% 44]
        | frac a x z =>
          refine through (path:=.block 4 [] (.branch false (.branch true .stop))) (d.code t) ?_
          exact path%[4,take,rfl,rfl,rfl,kept% 39]

theorem prepare (b : 2 ≤ n) (l : n < B) :
    let a := leading (plus n 18446744073709551615)
    shr 18446744073709551615 a = 2^length (n-1)-1 ∧
      ext (sub32 64 a) = length (n-1) := by
  have m : n-1 < B := by omega
  have e : plus n 18446744073709551615 = n-1 := by rw [plus_eq];unfold base;omega
  rw [e]
  exact ⟨by rw [leading_eq m,shrMask (length_lt m)],(leadWords m).2⟩

theorem belowRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (ok : c.Valid v.words)
    (p : Phase) (b : 0 < n) (l : n < B) :
    Through P t R W M (beginBelow v L i j p n c) M
      (endBelow v L i j (some p) n (v.below i n c)) := by
  have cmp := congrArg IntOp.taken (eq64 l (by decide : 1 < B)) |>.trans (taken_bit _)
  rw [Input.below]
  split
  · rename_i one
    have take := congrArg some (cmp.trans (decide_eq_true one))
    cases p with
    | geo k =>
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 36]
    | whole k q a x z =>
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 44]
    | frac a x z =>
      refine through (path:=.block 2 [] (.branch true .stop)) (d.code t) ?_
      exact path%[2,take,rfl,rfl,kept% 39]
  · rename_i many
    have b2 : 2 ≤ n := by omega
    have take := congrArg some (cmp.trans (decide_eq_false many))
    have pos := congrArg some ((zero64 l).trans (decide_eq_false b.ne'))
    obtain ⟨msk,width⟩ := prepare b2 l
    refine Through.chain ?_ (retryRun h d hi access j ok (s:=some p)
      (fun e => nomatch e) b2 l (Nat.lt_succ_self _))
    cases p with
    | geo k =>
      refine through (path:=.block 2 [] (.branch false (.block 1 [] (.branch false (.block 9 []
        .stop))))) (d.code t) ?_
      exact path%[2,take,1,pos,9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some msk,congrArg some width,kept% 30]
    | whole k q a x z =>
      refine through (path:=.block 2 [] (.branch false (.block 1 [] (.branch false (.block 9 []
        .stop))))) (d.code t) ?_
      exact path%[2,take,1,pos,9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some msk,congrArg some width,kept% 38]
    | frac a x z =>
      refine through (path:=.block 2 [] (.branch false (.block 1 [] (.branch false (.block 9 []
        .stop))))) (d.code t) ?_
      exact path%[2,take,1,pos,9,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some msk,congrArg some width,kept% 33]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
