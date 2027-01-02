import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttSteps

/-! # The two loop nests that process butterfly pairs -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform SigabaNeo.Lattices.NTT

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Lanes}
  {i j k : ℕ} {M N : Mem} {e : Env Reg Loc} {R : Loc → Prop}


def Frame.pairTest (b : Plan) (d : Job) (t : b.Lanes) (j : ℕ) :=
  point 159 ((121,b.gap j)::Frame.ladder b d t (2^j))

theorem setGap (h : b.Valid) (hj : j < b.n.log2) :
    Through (b.prog heap) t blank blank M (Frame.beginStep b d t (2^j)) M
      (Frame.pairTest b d t j) := by
  have branch := nonzero_inv b
  by_cases inv : b.inv = true
  · have eq : 2^j = b.gap j := by simp [Plan.gap,half,inv]
    refine through (C:=transform_kernel.body)
      (path:=.block 2 [] (.branch true .stop)) rfl ?_
    exact path%[2,congrArg some (branch.trans inv),rfl,rfl,congrArg some eq,kept% 19]
  · have lim := h.doubled hj
    have lt : twice (2^j) < 2^32 := (twice_eq lim).trans_lt lim
    have pos : 0 < twice (2^j) := by rw [twice_eq lim]; positivity
    have eq : quot 32 b.n (twice (2^j)) = b.gap j := by
      rw [quot_eq h.n32 lt,twice_eq lim,Plan.gap,half,ite_eq_right inv]
    refine through (C:=transform_kernel.body)
      (path:=.block 2 [] (.branch false (.block 2 [] .stop))) rfl ?_
    exact path%[2,congrArg some (branch.trans (by simpa using inv)),1,
      exact_div 32 _ pos lt,rfl,rfl,congrArg some eq,kept% 19]

theorem enterPairs (h : b.Valid) (hj : j < b.n.log2) :
    Through (b.prog heap) t blank blank M (Frame.beginStep b d t (2^j)) M
      (Frame.pass b d t (2^j) t.2) := by
  refine (setGap h hj).chain ?_
  have ge := outside_eq (show t.2.val < 2^32 by omega) ((Nat.div_le_self b.n 2).trans_lt h.n32)
  rw [Frame.pass]
  split
  · rename_i hi
    rw [decide_eq_false (by omega)] at ge
    have ok := exact_div 32 b.n (h.split hj).pos (h.gap32 hj)
    have eq := quot_eq h.n32 (h.gap32 hj)
    split
    · rename_i inv
      have g := (zero_inv b).trans (show (!b.inv) = false by simp [inv])
      refine through (C:=transform_kernel.body)
        (path:=.block 1 [] (.branch false (.block 2 [] (.branch false (.block 1 [] .stop))))) rfl ?_
      exact path%[1,congrArg some ge,1,ok,congrArg some g,1,rfl,rfl,rfl,rfl,
        congrArg some eq,kept% 19]
    · rename_i fwd
      have g := (zero_inv b).trans (show (!b.inv) = true by simp [fwd])
      refine through (C:=transform_kernel.body)
        (path:=.block 1 [] (.branch false (.block 2 [] (.branch true (.block 1 [] .stop))))) rfl ?_
      exact path%[1,congrArg some ge,1,ok,congrArg some g,1,rfl,rfl,rfl,rfl,
        congrArg some eq,kept% 19]
  · refine through (C:=transform_kernel.body)
      (path:=.block 1 [] (.branch true .stop)) rfl ?_
    exact path%[1,congrArg some (ge.trans (decide_eq_true (by omega))),rfl,rfl,kept% 19]

def Frame.next (b : Plan) (d : Job) (t : b.Lanes) (j i : ℕ) :=
  if b.inv then point 262 ((126,i)::Frame.common b d t (2^j))
  else point 364 ((196,i)::Frame.common b d t (2^j))

theorem nextPair (h : b.Valid) (hi : i < b.n/2) :
    Through (b.prog heap) t blank blank M (Frame.next b d t j i) M
      (Frame.pass b d t (2^j) (i+256)) := by
  have := h.size
  have lim : i+256 < 2^32 := by omega
  have eq := Nat.mod_eq_of_lt lim
  have g : taken (ltU 32 ((i+256)%2^32) (b.n/2)) = decide (i+256 < b.n/2) := by
    rw [eq,lt_branch lim (by omega)]
  rw [Frame.next,Frame.pass]
  split
  · rename_i inv
    split
    · rename_i lt
      refine through (C:=transform_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
      exact path%[2,congrArg some (g.trans (decide_eq_true lt)),rfl,rfl,congrArg some eq,kept% 21]
    · rename_i ge
      refine through (C:=transform_kernel.body)
        (path:=.block 2 [] (.branch false (.branch true .stop))) rfl ?_
      exact path%[2,congrArg some (g.trans (decide_eq_false ge)),rfl,rfl,rfl,kept% 19]
  · split
    · rename_i lt
      refine through (C:=transform_kernel.body) (path:=.block 2 [] (.branch true .stop)) rfl ?_
      exact path%[2,congrArg some (g.trans (decide_eq_true lt)),rfl,rfl,congrArg some eq,kept% 21]
    · rename_i ge
      refine through (C:=transform_kernel.body) (path:=.block 2 [] (.branch false .stop)) rfl ?_
      exact path%[2,congrArg some (g.trans (decide_eq_false ge)),rfl,rfl,kept% 19]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
