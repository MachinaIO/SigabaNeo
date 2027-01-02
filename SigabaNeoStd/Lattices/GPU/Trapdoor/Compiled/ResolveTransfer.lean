import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePoints

/-! # The remainder update in the division loop -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024

theorem descending (l : Loc) :
    cell a t (0+11) l ∨ cell a t (0+10) l ∨ cell a t (0+9) l ∨ cell a t (0+8) l ∨
    cell a t (0+7) l ∨ cell a t (0+6) l ∨ cell a t (0+5) l ∨ cell a t (0+4) l ∨
    cell a t (0+3) l ∨ cell a t (0+2) l ∨ cell a t (0+1) l ∨ cell a t (0+0) l ∨ blank l ↔ writes a t 0 12 l := by
  constructor
  · rintro (h|h|h|h|h|h|h|h|h|h|h|h|h)
    · exact ⟨11,by decide,h⟩
    · exact ⟨10,by decide,h⟩
    · exact ⟨9,by decide,h⟩
    · exact ⟨8,by decide,h⟩
    · exact ⟨7,by decide,h⟩
    · exact ⟨6,by decide,h⟩
    · exact ⟨5,by decide,h⟩
    · exact ⟨4,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨0,by decide,h⟩
    · exact h.elim
  · rintro ⟨k,hk,h⟩
    interval_cases k <;> tauto

theorem ascending (l : Loc) :
    cell a t (0+0) l ∨ cell a t (0+1) l ∨ cell a t (0+2) l ∨ cell a t (0+3) l ∨
    cell a t (0+4) l ∨ cell a t (0+5) l ∨ cell a t (0+6) l ∨ cell a t (0+7) l ∨
    cell a t (0+8) l ∨ cell a t (0+9) l ∨ cell a t (0+10) l ∨ cell a t (0+11) l ∨ blank l ↔ writes a t 0 12 l := by
  constructor
  · rintro (h|h|h|h|h|h|h|h|h|h|h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩
    · exact ⟨5,by decide,h⟩
    · exact ⟨6,by decide,h⟩
    · exact ⟨7,by decide,h⟩
    · exact ⟨8,by decide,h⟩
    · exact ⟨9,by decide,h⟩
    · exact ⟨10,by decide,h⟩
    · exact ⟨11,by decide,h⟩
    · exact h.elim
  · rintro ⟨k,hk,h⟩
    interval_cases k <;> tauto


theorem double (u : Ready a P t) (out : has a t 0 12 (Fixed.shl 12 x) N) :
    Step a P t blank (num a t) M N (loopAt a x y i) (shifted a (Fixed.shl 12 x) y i 967) := by
  refine preserves (path:=.read (.block 4 [] .stop)
      (.send (cell a t (0+11)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+10)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+9)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+8)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+7)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+6)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+5)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+4)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+3)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+2)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (0+1)) false
      (.read (.block 1 [] .stop)
      (.send (cell a t (0+0)) false .stop)))))))))))))))))))))))) u.code descending ?_
  intro saved
  cases a <;> exact path%[rfl,4,rfl,u.put out (by decide) (by decide : 11 < 12) (Shift.high_eq x 10 0 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 10 < 12) (Shift.high_eq x 9 0 (by decide) (by decide)),True.intro,rfl,3,
      rfl,u.put out (by decide) (by decide : 9 < 12) (Shift.high_eq x 8 0 (by decide) (by decide)),True.intro,
      rfl,3,rfl,u.put out (by decide) (by decide : 8 < 12) (Shift.high_eq x 7 0 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 7 < 12) (Shift.high_eq x 6 0 (by decide) (by decide)),True.intro,rfl,3,
      rfl,u.put out (by decide) (by decide : 6 < 12) (Shift.high_eq x 5 0 (by decide) (by decide)),True.intro,
      rfl,3,rfl,u.put out (by decide) (by decide : 5 < 12) (Shift.high_eq x 4 0 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 4 < 12) (Shift.high_eq x 3 0 (by decide) (by decide)),True.intro,rfl,3,
      rfl,u.put out (by decide) (by decide : 3 < 12) (Shift.high_eq x 2 0 (by decide) (by decide)),True.intro,
      rfl,3,rfl,u.put out (by decide) (by decide : 2 < 12) (Shift.high_eq x 1 0 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 1 < 12) (Shift.high_eq x 0 0 (by decide) (by decide)),True.intro,rfl,1,
      rfl,u.put out (by decide) (by decide : 0 < 12) (Shift.low_eq x 1 (by decide)),True.intro,rfl,rfl,
      congrArg some ((Shift.low_eq x 1 (by decide))),
      congrArg some ((Shift.high_eq x 0 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 1 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 2 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 3 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 4 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 5 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 6 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 7 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 8 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 9 0 (by decide) (by decide))),
      congrArg some ((Shift.high_eq x 10 0 (by decide) (by decide))),kept% 16]

theorem subtract (u : Ready a P t) (ge : y ≤ x) (out : has a t 0 12 (x-y) N) :
    Step a P t blank (num a t) M N (shifted a x y i 984) (shifted a (x-y) y i 1054) := by
  refine preserves (path:=.read (.block 3 [] .stop)
      (.send (cell a t (0+0)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+1)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+2)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+3)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+4)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+5)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+6)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+7)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+8)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+9)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+10)) false
      (.read (.block 5 [] .stop)
      (.send (cell a t (0+11)) false .stop)))))))))))))))))))))))) u.code ascending ?_
  intro saved
  cases a <;> exact path%[rfl,3,rfl,u.put out (by decide) (by decide : 0 < 12) (Sub.borrow ge 0),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 1 < 12) (Sub.borrow ge 1),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 2 < 12) (Sub.borrow ge 2),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 3 < 12) (Sub.borrow ge 3),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 4 < 12) (Sub.borrow ge 4),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 5 < 12) (Sub.borrow ge 5),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 6 < 12) (Sub.borrow ge 6),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 7 < 12) (Sub.borrow ge 7),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 8 < 12) (Sub.borrow ge 8),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 9 < 12) (Sub.borrow ge 9),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 10 < 12) (Sub.borrow ge 10),True.intro,rfl,5,rfl,
      u.put out (by decide) (by decide : 11 < 12) (Sub.borrow ge 11),True.intro,rfl,rfl,
      congrArg some ((Sub.borrow ge 0)),congrArg some ((Sub.borrow ge 1)),congrArg some ((Sub.borrow ge 2)),
      congrArg some ((Sub.borrow ge 3)),congrArg some ((Sub.borrow ge 4)),congrArg some ((Sub.borrow ge 5)),
      congrArg some ((Sub.borrow ge 6)),congrArg some ((Sub.borrow ge 7)),congrArg some ((Sub.borrow ge 8)),
      congrArg some ((Sub.borrow ge 9)),congrArg some ((Sub.borrow ge 10)),congrArg some ((Sub.borrow ge 11)),
      kept% 16]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
