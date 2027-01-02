import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveMultiply
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveNormalize
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveCoin

/-! # From packed distance and denominator to cutoff arguments -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


structure Test where
  distance : ℕ
  left : ℕ
  right : ℕ
  logWidth : ℕ
  bucket : ℕ
  high : ℕ

namespace Test

variable (c : Test)

structure Valid : Prop where
  dist : c.distance < 2^192
  left : c.left < 2^128
  right : c.right < 2^128
  width : 2^c.logWidth < 2^64
  bucket : c.bucket ≤ 31
  high : c.high < 2^26

def ratio := Fixed.quotient (c.distance*c.distance) (2^(2*c.logWidth)*(c.left*c.right))

def threshold := Fixed.cutoff c.ratio c.bucket

def draw (r v w : ℕ) := Coin.value c.high r v w

def accept (r v w : ℕ) := decide (c.draw r v w < c.threshold)

def beginAt (a : Site) := args a c.distance c.left c.right c.logWidth c.bucket c.high

def params (a : Site) := point (a.pc 1087)
  ((a.r 348,c.bucket)::(a.r 349,c.high)::(a.r 358,atWord a 12)::
   (a.r 990,Fixed.word c.ratio 0)::(a.r 989,Fixed.word c.ratio 1)::(a.r 988,Fixed.word c.ratio 2)::
    (a.r 987,Fixed.word c.ratio 3)::(a.r 986,Fixed.word c.ratio 4)::(a.r 985,Fixed.word c.ratio 5)::
    (a.r 984,Fixed.word c.ratio 6)::(a.r 983,Fixed.word c.ratio 7)::[(a.r 522,atWord a 38)])

end Test

variable {c : Test}

private theorem shift_eq (hy : 2^k*y < 2^384) : Shift.shift k y = 2^k*y := by
  unfold Shift.shift
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ',Nat.mul_assoc] at hy ⊢
    rw [Function.iterate_succ_apply',ih (by omega),Fixed.shl,Nat.mod_eq_of_lt hy]

theorem exponent (u : Ready a P t) (h : c.Valid) (M : Mem) :
    ∃ N, Preserves P t (a.r 347) (inputs a t) (inputs a t) M N (c.beginAt a) (c.params a) := by
  have sq : c.distance*c.distance < 2^384 :=
    Nat.mul_lt_mul_of_lt_of_lt (c:=2^192) (d:=2^192) h.dist h.dist
  have pair : c.left*c.right < 2^256 :=
    Nat.mul_lt_mul_of_lt_of_lt (c:=2^128) (d:=2^128) h.left h.right
  have hs : 2^(2*c.logWidth) < 2^128 := by
    rw [two_mul,pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt (c:=2^64) (d:=2^64) h.width h.width
  have e := shift_eq (k:=2*c.logWidth) (y:=c.left*c.right)
    (Nat.mul_lt_mul_of_lt_of_lt (c:=2^128) (d:=2^256) hs pair)
  obtain ⟨N,_,_,op⟩ := compute u sq M (2^(2*c.logWidth)*(c.left*c.right))
  refine ⟨N,?_⟩
  intro s live
  obtain ⟨v,p,i₁,k₁⟩ := square (M:=M) (N:=N) u h.dist _ live
  obtain ⟨w,q,i₂,k₂⟩ := address (M:=M) (N:=N) u _ i₁
  obtain ⟨b,r,i₃,k₃⟩ := multiply (M:=M) (N:=N) u h.left h.right _ i₂
  obtain ⟨f,t₁,i₄,k₄⟩ := scale (M:=M) (N:=N) u h.width pair _ i₃
  rw [e] at i₄
  obtain ⟨z,d,fin,k₅⟩ := op f (i₄.cut rfl (by cases a <;> exact kept% 29))
  have first := p.before (q.before (r.before t₁))
  refine ⟨z,(first.read (fun _ x => x.elim)).before d,(Live.refl fin.safe).cut fin.pc ?_,?_⟩
  · have carry : Kept (a.r 356) w z := fun r hr x hx =>
      k₅ r (hr.trans (by cases a <;> decide)) x
        (k₄ r hr x (k₃ r (hr.trans (by cases a <;> decide)) _ hx))
    refine ⟨carry (a.r 348) (by cases a <;> decide) _ (i₂.reg _ _ (by cases a <;> rfl)),
      carry (a.r 349) (by cases a <;> decide) _ (i₂.reg _ _ (by cases a <;> rfl)),
      k₅ (a.r 358) (by cases a <;> decide) _ (i₄.reg _ _ (by cases a <;> rfl)),?_⟩
    have l : Live z (quotient a c.ratio) := fin
    exact ⟨l.reg _ _ (by cases a <;> rfl),l.reg _ _ (by cases a <;> rfl),l.reg _ _ (by cases a <;> rfl),
      l.reg _ _ (by cases a <;> rfl),l.reg _ _ (by cases a <;> rfl),l.reg _ _ (by cases a <;> rfl),
      l.reg _ _ (by cases a <;> rfl),l.reg _ _ (by cases a <;> rfl),l.reg _ _ (by cases a <;> rfl),True.intro⟩
  · intro r hr x hx
    exact k₅ r (hr.trans (by cases a <;> decide)) _ (k₄ r (hr.trans (by cases a <;> decide)) _
      (k₃ r (hr.trans (by cases a <;> decide)) _ (k₂ r hr _
        (k₁ r (hr.trans (by cases a <;> decide)) _ hx))))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
