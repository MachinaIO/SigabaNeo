import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveTransfer

/-! # Loading the remainder and clearing the quotient -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024

theorem clearMask (l : Loc) :
    cell a t (30+0) l ∨ cell a t (30+1) l ∨ cell a t (30+2) l ∨ cell a t (30+3) l ∨
    cell a t (30+4) l ∨ cell a t (30+5) l ∨ cell a t (30+6) l ∨ cell a t (30+7) l ∨ blank l ↔ writes a t 30 8 l := by
  constructor
  · rintro (h|h|h|h|h|h|h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩
    · exact ⟨5,by decide,h⟩
    · exact ⟨6,by decide,h⟩
    · exact ⟨7,by decide,h⟩
    · exact h.elim
  · rintro ⟨k,hk,h⟩
    interval_cases k <;> tauto


def prepared (a : Site) (x y : ℕ) :=
  point (a.pc 662) ((a.r 605,0)::numerator a x ++ divisor a y ++ pointers a)

def withZero (a : Site) (x y : ℕ) :=
  point (a.pc 674) ((a.r 605,0)::numerator a x ++ divisor a y ++ pointers a)

def normalize (a : Site) (x y : ℕ) :=
  point (a.pc 682) (numerator a x ++ divisor a y ++ pointers a)

theorem storeNumerator (u : Ready a P t) (out : has a t 0 12 x N) :
    Step a P t blank (num a t) M N (prepared a x y) (withZero a x y) := by
  refine preserves (path:=.send (cell a t (0+0)) false
      (.send (cell a t (0+1)) false
      (.send (cell a t (0+2)) false
      (.send (cell a t (0+3)) false
      (.send (cell a t (0+4)) false
      (.send (cell a t (0+5)) false
      (.send (cell a t (0+6)) false
      (.send (cell a t (0+7)) false
      (.send (cell a t (0+8)) false
      (.send (cell a t (0+9)) false
      (.send (cell a t (0+10)) false
      (.send (cell a t (0+11)) false .stop)))))))))))) u.code ascending ?_
  intro saved
  cases a <;> exact path%[u.put out (by decide) (by decide : 0 < 12) rfl,True.intro,u.put out (by decide) (by decide : 1 < 12) rfl,
      True.intro,u.put out (by decide) (by decide : 2 < 12) rfl,True.intro,
      u.put out (by decide) (by decide : 3 < 12) rfl,True.intro,u.put out (by decide) (by decide : 4 < 12) rfl,
      True.intro,u.put out (by decide) (by decide : 5 < 12) rfl,True.intro,
      u.put out (by decide) (by decide : 6 < 12) rfl,True.intro,u.put out (by decide) (by decide : 7 < 12) rfl,
      True.intro,u.put out (by decide) (by decide : 8 < 12) rfl,True.intro,
      u.put out (by decide) (by decide : 9 < 12) rfl,True.intro,u.put out (by decide) (by decide : 10 < 12) rfl,
      True.intro,u.put out (by decide) (by decide : 11 < 12) rfl,True.intro,rfl,kept% 29]

theorem storeZero (u : Ready a P t) (out : has a t 30 8 0 N) :
    Step a P t blank (acc a t) M N (withZero a x y) (normalize a x y) := by
  refine preserves (path:=.send (cell a t (30+0)) false
      (.send (cell a t (30+1)) false
      (.send (cell a t (30+2)) false
      (.send (cell a t (30+3)) false
      (.send (cell a t (30+4)) false
      (.send (cell a t (30+5)) false
      (.send (cell a t (30+6)) false
      (.send (cell a t (30+7)) false .stop)))))))) u.code clearMask ?_
  intro saved
  cases a <;> exact path%[u.put out (by decide) (by decide : 0 < 8) rfl,True.intro,u.put out (by decide) (by decide : 1 < 8) rfl,
      True.intro,u.put out (by decide) (by decide : 2 < 8) rfl,True.intro,
      u.put out (by decide) (by decide : 3 < 8) rfl,True.intro,u.put out (by decide) (by decide : 4 < 8) rfl,
      True.intro,u.put out (by decide) (by decide : 5 < 8) rfl,True.intro,
      u.put out (by decide) (by decide : 6 < 8) rfl,True.intro,u.put out (by decide) (by decide : 7 < 8) rfl,
      True.intro,rfl,kept% 28]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
