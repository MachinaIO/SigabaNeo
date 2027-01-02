import SigabaNeoStd.Lattices.GPU.Runtime.GaussianShift
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianExp

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 8300000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
variable {cap q : ℕ}

def minPair (x y : Pair) : Pair :=
  let lo := IntOp.choose x.1 y.1 (ltU 64 x.2 y.2)
  let eq := AluOp.apply (.setp .eq 64 true) [x.2,y.2]
  (IntOp.choose (min64 x.1 y.1) lo eq,min64 x.2 y.2)

def tooSmall (u : Pair) (k : ℕ) :=
  both (AluOp.apply (.setp .eq 64 true) [u.2,0]) (ltU 64 u.1 k)

theorem minPair_eq (a : x < D) (b : y < B) :
    minPair (limbs x) (limbs y) = (min x y,0) := by
  rw [minPair,ltU_eq (hi_lt a) (hi_lt (by omega : y < D)),eq64 (hi_lt a) (hi_lt (by omega : y < D)),
    min64_eq (lo_lt x) (lo_lt y),min64_eq (hi_lt a) (hi_lt (by omega : y < D)),choose_eq,choose_eq]
  simp only [decide_eq_true_eq,Prod.mk.injEq]
  simp only [limbs,base,Nat.mod_eq_of_lt b,Nat.div_eq_of_lt b,min_def]
  split_ifs <;> omega

theorem bumpCap (b : cap+1 < B) :
    Wide.bump (limbs cap) 1 = limbs (cap+1) := by
  rw [Wide.bump_eq,addWord_eq (by decide) (by unfold base;omega) (by unfold base;omega)]

theorem clip (a : x < D) (b : cap+1 < B) (l : k < B) :
    let r := minPair (limbs x) (Wide.bump (limbs cap) 1)
    r = (min x (cap+1),0) ∧ IntOp.taken (tooSmall r k) = decide (min x (cap+1) < k) := by
  dsimp only
  rw [bumpCap b,minPair_eq a b,tooSmall]
  dsimp only
  rw [eq64 (by decide) (by decide),ltU_eq ((min_le_right ..).trans_lt b) l,both_eq,taken_bit]
  simp

def testStart (v : Input) (L : PtxHeapLayout 0 1) (i j k q a x : ℕ) (z : Bool) (c : Cursor) :=
  if q < k then beginBelow v L i j (.frac a x z) 1 c
  else unitStart v L i j (.whole q a x z) k c

theorem startTests (h : Valid v) (d : Device v.call P L code) (i j x : ℕ) (z : Bool)
    (ok : c.Valid v.words) (l : k ≤ 2^63) {r : Ratio} (a : r.Valid v) :
    Through P t R W M (point 633 (shiftRegs v L i j k x z c r)) M
      (testStart v L i j k (min r.whole (v.budget c+k+1)) r.rem x z c) := by
  obtain ⟨m,cmp⟩ := clip a.1 (capBound h ok l) (by omega : k < B)
  rw [testStart];split
  · rename_i done
    have take := congrArg some (cmp.trans (decide_eq_true done))
    refine through (path:=.block 24 [] (.branch true (.block 4 [] (.branch false (.block 3 []
      (.branch false (.block 3 [] .stop))))))) (d.code t) ?_
    exact path%[24,take,4,rfl,3,rfl,3,rfl,rfl,kept% 40]
  · rename_i more
    have take := congrArg some (cmp.trans (decide_eq_false more))
    have lo := congrArg some (congrArg Prod.fst m)
    have high := congrArg some (congrArg Prod.snd m)
    refine through (path:=.block 24 [] (.branch false (.block 5 [] (.branch false
      .stop)))) (d.code t) ?_
    exact path%[24,take,5,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,lo,high,kept% 31]

theorem bumpK (l : k+1 < B) : Wide.bump (k,0) 1 = (k+1,0) := by
  have one (n : ℕ) (hn : n < B) : limbs n = (n,0) :=
    Prod.ext (Nat.mod_eq_of_lt hn) (Nat.div_eq_of_lt hn)
  rw [← one k (by omega),bumpCap l,one _ l]

theorem unitAgain (l : k+1 < B) (b : q < B) :
    IntOp.taken (asPred (pairTest .le (Wide.bump (k,0) 1) (q,0))) = decide (k+1 ≤ q) := by
  have u : (q,0) = limbs q :=
    (Prod.ext (Nat.mod_eq_of_lt b) (Nat.div_eq_of_lt b) : limbs q = (q,0)).symm
  have e : (k,0) = limbs k :=
    (Prod.ext (Nat.mod_eq_of_lt (by omega : k < B)) (Nat.div_eq_of_lt (by omega : k < B)) :
      limbs k = (k,0)).symm
  rw [e,bumpCap l,u,pair_le (by omega) (by omega),pred_mask,taken_bit]

theorem unitPassed (d : Device v.call P L code) (i j a x : ℕ) (z : Bool) (b : q+1 < B)
    (le : k ≤ q) (lt : r.value < 2) (nz : r.value ≠ 0) (on : r.ok = true) :
    Through P t R W M (unitEnd v L i j (.whole q a x z) k r) M
      (testStart v L i j (k+1) q a x z r.cur) := by
  have take := congrArg some ((congrArg IntOp.taken (zero16_eq lt)).trans
    ((taken_bit _).trans (decide_eq_false nz)))
  have l : k+1 < B := by omega
  have cmp := unitAgain l (by omega : q < B)
  simp only [unitEnd,on,testStart]
  split
  · rename_i last
    have repeatTest := congrArg some (cmp.trans (decide_eq_false (by omega)))
    refine through (path:=.block 12 [] (.branch false (.block 11 [] (.branch false (.block 4 []
      (.branch false (.block 3 [] (.branch false (.block 3 [] .stop))))))))) (d.code t) ?_
    exact path%[12,take,11,repeatTest,4,rfl,3,rfl,3,rfl,rfl,kept% 40]
  · rename_i more
    have repeatTest := congrArg some (cmp.trans (decide_eq_true (by omega)))
    have lo := congrArg some (congrArg Prod.fst (bumpK l))
    have high := congrArg some (congrArg Prod.snd (bumpK l))
    refine through (path:=.block 12 [] (.branch false (.block 11 [] (.branch true (.block 3 []
      (.branch false .stop)))))) (d.code t) ?_
    exact path%[12,take,11,repeatTest,3,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,lo,high,kept% 33]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
