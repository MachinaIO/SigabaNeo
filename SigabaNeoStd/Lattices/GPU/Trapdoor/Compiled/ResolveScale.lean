import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePrepare
import SigabaNeoStd.GPU.PTX.Block.Conditions

/-! # Scaling the denominator by the square of the runtime width -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


def destinations (a : Site) : Bindings := pointers a ++ [(a.r 358,atWord a 12)]

def shiftedInput (a : Site) (x y : ℕ) :=
  point (a.pc 662) ((a.r 605,0)::numerator a x ++ divisor a y ++ destinations a)

def products (a : Site) (x y k : ℕ) :=
  point (a.pc 578) ((a.r 356,2^k)::numerator a x ++ (divisor a y).take 8 ++ destinations a)

def rolling (a : Site) (x y k : ℕ) : Bindings :=
  (a.r 356,2^k)::(a.r 610,Fixed.word y 0)::(a.r 605,0)::numerator a x ++ divisor a y ++ destinations a

def scaling (a : Site) (x y k : ℕ) := point (a.pc 590) (rolling a x y k)

def scaled (a : Site) (x y k : ℕ) :=
  point (a.pc 661) ((a.r 667,bit (decide (0 < k)))::rolling a x y k)

abbrev Scale (a : Site) (P : Machine (Threads n m)) (t : Threads n m) (M N : Mem) :=
  Preserves P t (a.r 356) blank blank M N

theorem topClear (h : y < 2^256) (hi : 8 ≤ i) : 0 = Fixed.word y i := by
  have v : y < 2^(32*i) := h.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  rw [Fixed.word,Nat.div_eq_of_lt v,Nat.zero_mod]

theorem skipScale (u : Ready a P t) (hy : y < 2^256) :
    Scale a P t M N (products a x y 0) (shiftedInput a x y) := by
  refine preserves (path:=.read (.block 6 []
        (.branch true .stop)) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,6,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some ((topClear hy (by decide : 8 ≤ 8))),congrArg some ((topClear hy (by decide : 8 ≤ 9))),
      congrArg some ((topClear hy (by decide : 8 ≤ 10))),congrArg some ((topClear hy (by decide : 8 ≤ 11))),
      kept% 5]

theorem initScale (u : Ready a P t) (hy : y < 2^256) (hk : 2^(k+1) < 2^64) :
    Scale a P t M N (products a x y (k+1)) (scaling a x y (k+1)) := by
  have pos : 2 ≤ 2^(k+1) := Nat.le_self_pow (by omega) _
  have jump : taken (ltU 64 (2^(k+1)) 2) = false := by
    rw [lt_branch hk (by decide),decide_eq_false (by omega)]
  refine preserves (path:=.read (.block 6 []
        (.branch false (.block 5 [] .stop))) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,6,congrArg some jump,rfl,5,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,congrArg some ((topClear hy (by decide : 8 ≤ 8))),
      congrArg some ((topClear hy (by decide : 8 ≤ 9))),congrArg some ((topClear hy (by decide : 8 ≤ 10))),
      congrArg some ((topClear hy (by decide : 8 ≤ 11))),kept% 5]

theorem scalePair (u : Ready a P t) (hk : 2^(k+1) < 2^64) :
    Scale a P t M N (scaling a x y (k+1)) (scaled a x (Shift.shift 2 y) k) := by
  have half : AluOp.apply (.shr 64 false) [2^(k+1),1] = 2^k := by
    change (2^(k+1) % 2^64) >>> 1 = _
    rw [Nat.mod_eq_of_lt hk,Nat.shiftRight_eq_div_pow,pow_succ,Nat.mul_div_cancel _ (by decide)]
  have flag : AluOp.apply (.setp .gt 64 false) [2^(k+1),3] = bit (decide (0 < k)) := by
    have e : 3 < 2^(k+1) ↔ 0 < k := by
      cases k
      · decide
      · exact iff_of_true (lt_of_lt_of_le (by decide : 3 < 2^2)
          (Nat.pow_le_pow_right (by decide) (by omega))) (by omega)
    simp only [bit,AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,
      Nat.mod_eq_of_lt hk,Nat.mod_eq_of_lt (by decide : 3 < 2^64),Int.ofNat_lt,e]
  refine preserves (path:=.read (.block 71 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,71,rfl,rfl,congrArg some flag,congrArg some half,congrArg some ((Shift.low_eq y 2 (by decide))),rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some ((Shift.low_eq y 2 (by decide))),
      congrArg some ((Shift.high_eq y 0 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 1 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 2 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 3 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 4 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 5 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 6 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 7 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 8 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 9 1 (by decide) (by decide))),
      congrArg some ((Shift.high_eq y 10 1 (by decide) (by decide))),kept% 5]

theorem scaleMore (u : Ready a P t) :
    Scale a P t M N (scaled a x y (k+1)) (scaling a x y (k+1)) := by
  refine preserves (path:=.read
        (.branch true .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,rfl,rfl,kept% 32]

theorem scaleDone (u : Ready a P t) :
    Scale a P t M N (scaled a x y 0) (shiftedInput a x y) := by
  refine preserves (path:=.read
        (.branch false .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,rfl,rfl,kept% 30]

theorem scaleLoop (u : Ready a P t) (hk : 2^(k+1) < 2^64) :
    Scale a P t M N (scaling a x y (k+1)) (shiftedInput a x (Shift.shift (2*(k+1)) y)) := by
  induction k generalizing y with
  | zero => exact (scalePair u hk).before (scaleDone u)
  | succ k ih =>
    rw [Nat.mul_succ,Shift.shift,Function.iterate_add_apply]
    have small : 2^(k+1) < 2^64 :=
      lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) (Nat.le_succ _)) hk
    exact (scalePair u hk).before ((scaleMore u).before (ih small))

theorem scale (u : Ready a P t) (hk : 2^k < 2^64) (hy : y < 2^256) :
    Scale a P t M N (products a x y k) (shiftedInput a x (Shift.shift (2*k) y)) := by
  cases k
  · exact skipScale u hy
  · exact (initScale u hy hk).before (scaleLoop u hk)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
