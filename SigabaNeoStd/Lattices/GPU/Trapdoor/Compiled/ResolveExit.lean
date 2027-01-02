import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePoints

/-! # Returning the quotient and the saturating value -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


theorem enter (u : Ready a P t) :
    Step a P t blank blank M N (point (a.pc 907) (numerator a x ++ normalized a y))
      (loopAt a x y 229) := by
  refine preserves (path:=.read (.block 13 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,13,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some (extend_eq (Fixed.word_lt y 0)),congrArg some (extend_eq (Fixed.word_lt y 1)),
      congrArg some (extend_eq (Fixed.word_lt y 2)),congrArg some (extend_eq (Fixed.word_lt y 3)),
      congrArg some (extend_eq (Fixed.word_lt y 4)),congrArg some (extend_eq (Fixed.word_lt y 5)),
      congrArg some (extend_eq (Fixed.word_lt y 6)),congrArg some (extend_eq (Fixed.word_lt y 7)),
      congrArg some (extend_eq (Fixed.word_lt y 8)),congrArg some (extend_eq (Fixed.word_lt y 9)),
      congrArg some (extend_eq (Fixed.word_lt y 10)),congrArg some (extend_eq (Fixed.word_lt y 11)),kept% 4]

theorem returnBits (u : Ready a P t) (src : has a t 30 8 q M) :
    Step a P t (acc a t) blank M N (finish a) (quotient a q) := by
  refine preserves (path:=.read (.block 8 [.load (Fixed.word q 7),
        .load (Fixed.word q 6),
        .load (Fixed.word q 5),
        .load (Fixed.word q 4),
        .load (Fixed.word q 3),
        .load (Fixed.word q 2),
        .load (Fixed.word q 1),
        .load (Fixed.word q 0)]
        (.branch true .stop)) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,u.get src (by decide) (by decide : 7 < 8),u.get src (by decide) (by decide : 6 < 8),
      u.get src (by decide) (by decide : 5 < 8),u.get src (by decide) (by decide : 4 < 8),
      u.get src (by decide) (by decide : 3 < 8),u.get src (by decide) (by decide : 2 < 8),
      u.get src (by decide) (by decide : 1 < 8),u.get src (by decide) (by decide : 0 < 8),rfl,rfl,rfl,kept% 9]

def cap : ℕ := 64*2^224

theorem capped (u : Ready a P t) (out : has a t 30 8 cap N) :
    Step a P t blank (cell a t (30+7)) M N (point (a.pc 1078) (pointers a))
      (quotient a cap) := by
  refine preserves (path:=.read (.block 1 [] .stop)
      (.send (cell a t (30+7)) false
      (.read (.block 7 [] .stop) .stop))) u.code (fun _ => ⟨fun h => h.elim id False.elim,Or.inl⟩) ?_
  intro saved
  cases a <;> exact path%[rfl,1,rfl,u.put out (by decide) (by decide : 7 < 8) rfl,True.intro,rfl,7,rfl,rfl,kept% 9]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
