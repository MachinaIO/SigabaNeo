import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.FilterSite

/-! # Branches that skip polynomial evaluation -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open Lachesis.Float

set_option maxRecDepth 32000
set_option maxHeartbeats 6100000


variable {T : Type} {P : Machine T} {t : T} {a : Site} {p : PrefixBits}
  {l h b v z : ℕ} {M N : Mem}


def rejecting (a : Site) (l b : ℕ) :=
  match a with
  | .white | .gadget => (AluOp.or 1).apply [(AluOp.setp .eq 32 true).apply [b,16],ge64 l]
  | .first | .refill => ge64 l

theorem reject_eq (a : Site) (hb : b ≤ 16) :
    taken (rejecting a l b) = decide (a.index b = 16 ∨ ge64 l = 1) := by
  have left : taken ((AluOp.or 1).apply [(AluOp.setp .eq 32 true).apply [b,16],ge64 l]) =
      decide (b = 16 ∨ ge64 l = 1) := by
    rw [eqTest (by omega) (by decide),orFlag]
    split
    · rename_i e; rw [decide_eq_true e];rfl
    · rename_i e; rw [decide_eq_false e];rfl
  have right : taken (ge64 l) = decide ((0:ℕ) = 16 ∨ ge64 l = 1) := by
    simp only [show ((0:ℕ) = 16) = False by decide,false_or]
    exact flag_test ..
  cases a <;> first | exact left | exact right

theorem zeroTest (p : PrefixBits) :
    AluOp.apply .selp [2,0,(AluOp.setp .eq 32 true).apply [p.val,0]] =
      code (if p.val = 0 then none else some false) := by
  rw [eqTest (p.isLt.trans (by decide)) (by decide)]
  split <;> rfl

theorem early (u : At a P t) (stop : taken (rejecting a l b) = true) :
    Step a P t M N (a.start l h b v p) (a.result b v p (some false)) := by
  cases a
  · refine protectedPath (path:=.read (.block 3 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,congrArg some stop,rfl,rfl,kept% 4]
  · refine protectedPath (path:=.read (.block 4 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,4,congrArg some stop,rfl,rfl,kept% 4]
  · refine protectedPath (path:=.read (.block 2 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,2,congrArg some stop,rfl,rfl,kept% 2]
  · refine protectedPath (path:=.read (.block 2 []
          (.branch true .stop)) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,2,congrArg some stop,rfl,rfl,kept% 2]

theorem high (u : At a P t) (ok : taken (rejecting a l b) = false) (large : lt64 h = 0) :
    Step a P t M N (a.start l h b v p)
      (a.result b v p (if p.val = 0 then none else some false)) := by
  have jump : taken (lt64 h) = false := by rw [large]; rfl
  cases a
  · refine protectedPath (path:=.read (.block 3 []
          (.branch false (.block 1 []
          (.branch false
          (.branch true (.block 2 [] .stop)))))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,2,rfl,rfl,congrArg some ((zeroTest p)),kept% 3]
  · refine protectedPath (path:=.read (.block 4 []
          (.branch false (.block 1 []
          (.branch false
          (.branch true (.block 2 [] .stop)))))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,4,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,2,rfl,rfl,congrArg some ((zeroTest p)),kept% 3]
  · refine protectedPath (path:=.read (.block 2 []
          (.branch false (.block 1 []
          (.branch false
          (.branch true (.block 2 [] .stop)))))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,2,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,2,rfl,rfl,congrArg some ((zeroTest p)),kept% 1]
  · refine protectedPath (path:=.read (.block 2 []
          (.branch false (.block 1 []
          (.branch false
          (.branch true (.block 2 [] .stop)))))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,2,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,2,rfl,rfl,congrArg some ((zeroTest p)),kept% 1]

theorem enter (u : At a P t) (ok : taken (rejecting a l b) = false) (small : lt64 h ≠ 0) :
    Step a P t M N (a.start l h b v p) (a.polynomial l h b v p) := by
  have jump : taken (lt64 h) = true := by simp [taken,small]
  cases a
  · refine protectedPath (path:=.read (.block 3 []
          (.branch false (.block 1 []
          (.branch true .stop)))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,3,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,kept% 6]
  · refine protectedPath (path:=.read (.block 4 []
          (.branch false (.block 1 []
          (.branch true .stop)))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,4,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,kept% 6]
  · refine protectedPath (path:=.read (.block 2 []
          (.branch false (.block 1 []
          (.branch true .stop)))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,2,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,kept% 4]
  · refine protectedPath (path:=.read (.block 2 []
          (.branch false (.block 1 []
          (.branch true .stop)))) .stop) u (fun _ => Iff.rfl) ?_
    intro saved
    exact path%[rfl,2,congrArg some ok,rfl,1,congrArg some jump,rfl,rfl,kept% 4]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Screen
