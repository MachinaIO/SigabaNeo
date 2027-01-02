import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePrepare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveDivision

/-! # Six-bit normalization of a 384-bit denominator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 16000000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024

theorem denMask (l : Loc) :
    cell a t (18+11) l ∨ cell a t (18+10) l ∨ cell a t (18+9) l ∨ cell a t (18+8) l ∨
    cell a t (18+7) l ∨ cell a t (18+6) l ∨ cell a t (18+5) l ∨ cell a t (18+4) l ∨
    cell a t (18+3) l ∨ cell a t (18+2) l ∨ cell a t (18+1) l ∨ cell a t (18+0) l ∨ blank l ↔ writes a t 18 12 l := by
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


theorem storeDivisor (u : Ready a P t) (out : has a t 18 12 (Shift.shift 6 y) N) :
    Step a P t blank (den a t) M N (normalize a x y) (before a x (Shift.shift 6 y)) := by
  refine preserves (path:=.read (.block 168 [] .stop)
      (.send (cell a t (18+11)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+10)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+9)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+8)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+7)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+6)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+5)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+4)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+3)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+2)) false
      (.read (.block 3 [] .stop)
      (.send (cell a t (18+1)) false
      (.read (.block 1 [] .stop)
      (.send (cell a t (18+0)) false .stop)))))))))))))))))))))))) u.code denMask ?_
  intro saved
  cases a <;> exact path%[rfl,168,rfl,u.put out (by decide) (by decide : 11 < 12) (Shift.high_eq y 10 5 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 10 < 12) (Shift.high_eq y 9 5 (by decide) (by decide)),True.intro,rfl,3,
      rfl,u.put out (by decide) (by decide : 9 < 12) (Shift.high_eq y 8 5 (by decide) (by decide)),True.intro,
      rfl,3,rfl,u.put out (by decide) (by decide : 8 < 12) (Shift.high_eq y 7 5 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 7 < 12) (Shift.high_eq y 6 5 (by decide) (by decide)),True.intro,rfl,3,
      rfl,u.put out (by decide) (by decide : 6 < 12) (Shift.high_eq y 5 5 (by decide) (by decide)),True.intro,
      rfl,3,rfl,u.put out (by decide) (by decide : 5 < 12) (Shift.high_eq y 4 5 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 4 < 12) (Shift.high_eq y 3 5 (by decide) (by decide)),True.intro,rfl,3,
      rfl,u.put out (by decide) (by decide : 3 < 12) (Shift.high_eq y 2 5 (by decide) (by decide)),True.intro,
      rfl,3,rfl,u.put out (by decide) (by decide : 2 < 12) (Shift.high_eq y 1 5 (by decide) (by decide)),
      True.intro,rfl,3,rfl,
      u.put out (by decide) (by decide : 1 < 12) (Shift.high_eq y 0 5 (by decide) (by decide)),True.intro,rfl,1,
      rfl,u.put out (by decide) (by decide : 0 < 12) (Shift.low_eq y 6 (by decide)),True.intro,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some ((Shift.low_eq y 6 (by decide))),
      congrArg some ((Shift.high_eq y 0 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 1 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 2 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 3 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 4 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 5 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 6 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 7 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 8 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 9 5 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 10 5 (by decide) (by decide))),kept% 4]

theorem prepare (u : Ready a P t) (out : Registers a t N x (Shift.shift 6 y) 0) :
    Step a P t blank (inputs a t) M N (prepared a x y) (before a x (Shift.shift 6 y)) := by
  have init := (storeZero (x:=x) (y:=y) (M:=M) u out.bits).append (storeDivisor u out.divisor)
    (fun _ => id) (fun _ _ h => h.elim)
  refine ((storeNumerator u out.rem).append init (fun _ => id) (fun _ _ h => h.elim)).cast ?_
  intro l
  exact or_congr Iff.rfl or_comm

theorem compute (u : Ready a P t) (hx : x < 2^384) (M : Mem) (y : ℕ) :
    ∃ N r, Registers a t N r (Shift.shift 6 y) (Fixed.quotient x y) ∧
      Step a P t (inputs a t) (inputs a t) M N (prepared a x y) (quotient a (Fixed.quotient x y)) := by
  have start := snapshot a t x (Shift.shift 6 y) 0 M
  obtain ⟨N,r,final,go⟩ := divide u hx start
  refine ⟨_,_,final,?_⟩
  intro s live
  obtain ⟨v,l,h,f⟩ := prepare u start s live
  obtain ⟨z,w,g,k⟩ := go _ h
  have both := Spec.seq l w (fun _ h n => (n h).elim) (unchanged start final)
  have eq : (fun l => inputs a t l ∨ changes a t l) = inputs a t :=
    funext fun l => propext ⟨fun h => h.elim id (within _),Or.inl⟩
  rw [eq] at both
  exact ⟨_,both.inputs (fun _ r => r.elim False.elim id),g,f.trans k⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
