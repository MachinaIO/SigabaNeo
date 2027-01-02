import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePack

/-! # Comparison operands in the thread's local memory -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


variable {c : Test} {r v w : ℕ}

def returned (a : Site) (c : Test) (r v w : ℕ) := point (a.stop 2558)
  ((a.r 349,c.high)::(a.r 358,atWord a 12)::(a.r 522,atWord a 38)::
   (a.r 991,v)::(a.r 992,w)::(a.r 993,r)::
   (a.r 2337,Fixed.word c.threshold 0)::(a.r 2338,Fixed.word c.threshold 1)::
    (a.r 2339,Fixed.word c.threshold 2)::(a.r 2340,Fixed.word c.threshold 3)::
    (a.r 2341,Fixed.word c.threshold 4)::(a.r 2342,Fixed.word c.threshold 5)::[])

theorem fromCall (hc : Live s (c.call a r v w)) (o : a.call.Output s c.ratio c.bucket z) :
    Live z (returned a c r v w) := by
  refine (Live.refl o.1).cut (o.2.1.trans (by cases a <;> rfl)) ?_
  have get (i : ℕ) (hi : i < 6) :
      z.regs (a.r (2337+i)) = some (Fixed.word c.threshold i) := by
    rw [show a.r (2337+i) = a.call.outReg i by interval_cases i <;> cases a <;> rfl]
    exact o.2.2.2 i hi
  exact ⟨(o.2.2.1 (a.r 349) (by cases a <;> decide) (by cases a <;> decide)).trans
      (hc.reg _ _ (by cases a <;> rfl)),
    (o.2.2.1 (a.r 358) (by cases a <;> decide) (by cases a <;> decide)).trans
      (hc.reg _ _ (by cases a <;> rfl)),
    (o.2.2.1 (a.r 522) (by cases a <;> decide) (by cases a <;> decide)).trans
      (hc.reg _ _ (by cases a <;> rfl)),
    (o.2.2.1 (a.r 991) (by cases a <;> decide) (by cases a <;> decide)).trans
      (hc.reg _ _ (by cases a <;> rfl)),
    (o.2.2.1 (a.r 992) (by cases a <;> decide) (by cases a <;> decide)).trans
      (hc.reg _ _ (by cases a <;> rfl)),
    (o.2.2.1 (a.r 993) (by cases a <;> decide) (by cases a <;> decide)).trans
      (hc.reg _ _ (by cases a <;> rfl)),
    get 0 (by decide),get 1 (by decide),get 2 (by decide),
    get 3 (by decide),get 4 (by decide),get 5 (by decide),True.intro⟩

def compareAt (a : Site) := point (a.stop 2577) [(a.r 358,atWord a 12),(a.r 522,atWord a 38)]

def pair (a : Site) (t : Threads n m) (l : Loc) :=
  writes a t 38 6 l ∨ writes a t 12 6 l

theorem six (k : ℕ) (l : Loc) :
    cell a t (k+0) l ∨ cell a t (k+1) l ∨ cell a t (k+2) l ∨
      cell a t (k+3) l ∨ cell a t (k+4) l ∨ cell a t (k+5) l ↔ writes a t k 6 l := by
  constructor
  · rintro (h|h|h|h|h|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
    · exact ⟨3,by decide,h⟩
    · exact ⟨4,by decide,h⟩
    · exact ⟨5,by decide,h⟩
  · rintro ⟨j,hj,h⟩
    interval_cases j <;> tauto

theorem coinWord (u : Ready a P t) (dst : has a t 12 6 x N)
    (hi : i < 6) (eq : Fixed.word x i % 2^(8*4) = y % 2^(8*4)) :
    Store (P.env t) N (.sp .local) 4 (ofInt 64 ((atWord a 12 : ℤ) + ↑(4*i : ℕ))) y
      (cell a t (12+i)) := by
  rw [dispField _ (by omega)]
  exact dst.store u.mem (by decide : 12+6 ≤ 44) hi
    (eq.symm.trans (Nat.mod_eq_of_lt (Fixed.word_lt ..)))

theorem publish (u : Ready a P t)
    (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64)
    (out : has a t 38 6 c.threshold N) (dst : has a t 12 6 (c.draw r v w) N) :
    Preserves P t (a.r 349) blank (pair a t) M N (returned a c r v w) (compareAt a) := by
  have mask : ∀ l, cell a t (38+0) l ∨ cell a t (38+1) l ∨ cell a t (38+2) l ∨ cell a t (38+3) l ∨ cell a t (38+4) l ∨ cell a t (38+5) l ∨
    cell a t (12+0) l ∨ cell a t (12+1) l ∨ cell a t (12+2) l ∨ cell a t (12+3) l ∨ cell a t (12+4) l ∨ cell a t (12+5) l ∨ blank l ↔ pair a t l := by
    intro l
    rw [pair,← six 38,← six 12]
    simp only [blank,or_false,or_assoc]
  refine preserves (path:=.send (cell a t (38+0)) false
      (.send (cell a t (38+1)) false
      (.send (cell a t (38+2)) false
      (.send (cell a t (38+3)) false
      (.send (cell a t (38+4)) false
      (.send (cell a t (38+5)) false
      (.read (.block 7 [] .stop)
      (.send (cell a t (12+0)) false
      (.send (cell a t (12+1)) false
      (.send (cell a t (12+2)) false
      (.send (cell a t (12+3)) false
      (.send (cell a t (12+4)) false
      (.send (cell a t (12+5)) false .stop))))))))))))) u.code mask ?_
  intro saved
  cases a <;> exact path%[u.put out (by decide) (by decide : 0 < 6) rfl,True.intro,u.put out (by decide) (by decide : 1 < 6) rfl,
      True.intro,u.put out (by decide) (by decide : 2 < 6) rfl,True.intro,
      u.put out (by decide) (by decide : 3 < 6) rfl,True.intro,u.put out (by decide) (by decide : 4 < 6) rfl,
      True.intro,u.put out (by decide) (by decide : 5 < 6) rfl,True.intro,rfl,7,rfl,
      coinWord u dst (by decide : 0 < 6) (Coin.word0),True.intro,
      coinWord u dst (by decide : 1 < 6) (Coin.word1 hw),True.intro,
      coinWord u dst (by decide : 2 < 6) (Coin.word2 hw),True.intro,
      coinWord u dst (by decide : 3 < 6) (Coin.word3 hv hw),True.intro,
      coinWord u dst (by decide : 4 < 6) (Coin.word4 hr hv hw),True.intro,
      coinWord u dst (by decide : 5 < 6) (Coin.word5 hr hv hw),True.intro,rfl,kept% 2]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
