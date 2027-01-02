import SigabaNeoStd.Lattices.GPU.Runtime.GaussianRetry

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! Shared Bernoulli exp(-1) loop. The first comparison, with bound one,
returns zero without advancing the tape. Each later continuation spends bits. -/
inductive UnitSite where
  | geo
  | whole (q a x : ℕ) (z : Bool)

def UnitSite.phase (u : UnitSite) (k : ℕ) :=
  match u with
  | .geo => Phase.geo k
  | .whole q a x z => Phase.whole k q a x z

def unitStart (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (u : UnitSite) (k : ℕ) (c : Cursor) :=
  let tail := (136,c.left v.words) :: tapeRegs v L i c
  let out := outerRegs v L i j
  match u with
  | .geo => point 208 ([(166,1)] ++ tail ++ [(138,k)] ++ out)
  | .whole q a x z => point 664 ([(251,1)] ++ tail ++ wholeRegs k q a x z ++ out)

def unitEnd (v : Input) (L : PtxHeapLayout 0 1) (i j : ℕ) (u : UnitSite) (k : ℕ) (r : Draw) :=
  let tail := [(135,r.ok.toNat),(136,r.cur.left v.words)] ++ tapeRegs v L i r.cur
  let out := outerRegs v L i j
  match u with
  | .geo => point 308 ([(169,r.value)] ++ tail ++ [(138,k)] ++ out)
  | .whole q a x z => point 766 ([(466,r.value)] ++ tail ++ [(463,0)] ++ wholeRegs k q a x z ++ out)

theorem unitFromRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (u : UnitSite) (k : ℕ)
    (ok : c.Valid v.words) (b : 2 ≤ n) (l : n+v.budget c < B) (fuel : v.budget c < f) :
    Through P t R W M (beginBelow v L i j (u.phase k) n c) M
      (unitEnd v L i j u k (v.unitFrom i n c f)) := by
  induction f generalizing c n with
  | zero => omega
  | succ f ih =>
    refine (belowRun h d hi access j ok (u.phase k) (by omega : 0 < n) (by omega)).chain ?_
    obtain ⟨r,m⟩ := below_ok i ok b (by omega)
    have cmp := zero64 (m.trans (by omega : n < B))
    rw [Input.unitFrom]
    split
    · rename_i nz
      have take := congrArg some (cmp.trans (decide_eq_false nz))
      cases u with
      | geo =>
        refine through (path:=.block 1 [] (.branch false (.branch true (.block 3 []
          .stop)))) (d.code t) ?_
        exact path%[1,take,rfl,3,rfl,rfl,congrArg some (parity_eq n),kept% 33]
      | whole q a x z =>
        refine through (path:=.block 1 [] (.branch false (.branch true (.block 3 []
          .stop)))) (d.code t) ?_
        exact path%[1,take,rfl,3,rfl,rfl,congrArg some (parity_eq n),kept% 41]
    rename_i nz
    have take := congrArg some (cmp.trans (decide_eq_true (not_not.mp nz)))
    unfold endBelow
    cases on : (v.below i n c).ok with
    | false =>
      simp only [Bool.false_eq_true,ite_false]
      have live : some (IntOp.taken (alive 0)) = some false := rfl
      cases u with
      | geo =>
        refine through (path:=.block 1 [] (.branch true (.block 6 [] (.branch false (.branch true
          .stop))))) (d.code t) ?_
        exact path%[1,take,6,live,rfl,rfl,rfl,kept% 34]
      | whole q a x z =>
        refine through (path:=.block 1 [] (.branch true (.block 7 [] (.branch false (.branch true
          .stop))))) (d.code t) ?_
        exact path%[1,take,7,live,rfl,rfl,rfl,kept% 42]
    | true =>
      simp only [ite_true]
      have := r.strict on
      have add := inc (by omega : n+1 < B)
      refine Through.chain ?_ (ih r.valid (by omega : 2 ≤ n+1) (by omega) (by omega))
      have live : some (IntOp.taken (alive 1)) = some true := rfl
      cases u with
      | geo =>
        refine through (path:=.block 1 [] (.branch true (.block 6 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[1,take,6,live,rfl,rfl,congrArg some add,kept% 36]
      | whole q a x z =>
        refine through (path:=.block 1 [] (.branch true (.block 7 [] (.branch true
          .stop)))) (d.code t) ?_
        exact path%[1,take,7,live,rfl,rfl,congrArg some add,kept% 44]

theorem unitRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (u : UnitSite) (k : ℕ) (ok : c.Valid v.words) :
    Through P t R W M (unitStart v L i j u k c) M (unitEnd v L i j u k (v.unit i c)) := by
  refine Through.chain ?_ (unitFromRun h d hi access j u k ok (le_refl 2)
    (by have := h.budget ok;omega) (Nat.lt_succ_self _))
  refine Through.chain (N:=M) (z:=beginBelow v L i j (u.phase k) 1 c) ?_ ?_
  · cases u with
    | geo =>
      refine through (path:=.block 4 [] (.branch false (.block 3 [] .stop))) (d.code t) ?_
      exact path%[4,rfl,3,rfl,rfl,kept% 37]
    | whole q a x z =>
      refine through (path:=.block 5 [] (.branch false (.block 3 [] .stop))) (d.code t) ?_
      exact path%[5,rfl,3,rfl,rfl,kept% 45]
  cases u with
  | geo =>
    refine through (path:=.block 2 [] (.branch true (.block 1 [] (.branch true (.block 6 []
      (.branch true .stop)))))) (d.code t) ?_
    exact path%[2,rfl,1,rfl,6,rfl,rfl,rfl,kept% 37]
  | whole q a x z =>
    refine through (path:=.block 2 [] (.branch true (.block 1 [] (.branch true (.block 7 []
      (.branch true .stop)))))) (d.code t) ?_
    exact path%[2,rfl,1,rfl,7,rfl,rfl,rfl,kept% 45]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
