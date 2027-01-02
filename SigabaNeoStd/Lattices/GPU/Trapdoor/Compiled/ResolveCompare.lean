import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePoints

/-! # Comparing the dynamic remainder with its 384-bit divisor -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


theorem point_lt {rs : Bindings} {p : ℕ} (low : rs.all (fun x => x.1 < p) = true)
    (eq : readReg i rs = some x) : i < p := by
  induction rs with
  | nil => contradiction
  | cons u rs ih =>
    rcases u with ⟨j,v⟩
    rw [List.all_cons,Bool.and_eq_true] at low
    rw [readReg] at eq
    split at eq
    · rename_i e
      subst i
      exact of_decide_eq_true low.1
    · exact ih low.2 eq

theorem compareGate (u : Ready a P t) (src : Registers a t M x y q)
    (hx : x < 2^384) (hy : y < 2^384) :
    Step a P t (inputs a t) blank M N (before a x y)
      (point (a.pc (if x < y then 907 else 1078)) (numerator a x ++ normalized a y)) := by
  have size : a.gate.size = 12 := by cases a <;> rfl
  have arrays : Lex.Arrays a.gate (P.env t) (inputs a t) M x y (atWord a 0) (atWord a 18) := by
    refine Depot.arrays a.gate u.mem ?_ ?_ ?_ ?_ ?_
    · rw [size]; exact src.rem
    · rw [size]; exact src.divisor
    · rw [size]; exact (by decide : 0+12 ≤ 44)
    · rw [size]; exact (by decide : 18+12 ≤ 44)
    · rw [size]
      exact fun _ h => h.imp_right Or.inl
  intro w h
  obtain ⟨v,go,frame⟩ := a.gate_code.run (N:=N) u.code arrays
    (by rw [size]; exact hx) (by rw [size]; exact hy) h.safe
    (h.pc.trans (by cases a <;> rfl)) (h.reg _ _ (by cases a <;> rfl))
    (h.reg _ _ (by cases a <;> rfl))
  refine ⟨v,go.path,⟨go.line.trans ?_,go.safe,?_⟩,?_⟩
  · change _ = a.pc (if x < y then 907 else 1078)
    split <;> cases a <;> rfl
  · intro r z hr
    have low : (numerator a x ++ normalized a y).all (fun e => e.1 < a.gate.base) = true :=
      by cases a <;> rfl
    rw [frame r (point_lt low hr)]
    exact h.reg r z hr
  · intro r hr z hz
    rw [frame r (hr.trans (by cases a <;> decide))]
    exact hz

theorem compareStep (u : Ready a P t) (src : Registers a t M x y q)
    (hx : x < 2^384) (hy : y < 2^384) :
    Step a P t (inputs a t) blank M N (shifted a x y i 967)
      (shifted a x y i (if x < y then 1066 else 984)) := by
  have size : a.divide.size = 12 := by cases a <;> rfl
  have arrays : Lex.Arrays a.divide (P.env t) (inputs a t) M x y (atWord a 0) (atWord a 18) := by
    refine Depot.arrays a.divide u.mem ?_ ?_ ?_ ?_ ?_
    · rw [size]; exact src.rem
    · rw [size]; exact src.divisor
    · rw [size]; exact (by decide : 0+12 ≤ 44)
    · rw [size]; exact (by decide : 18+12 ≤ 44)
    · rw [size]
      exact fun _ h => h.imp_right Or.inl
  intro w h
  obtain ⟨v,go,frame⟩ := a.divide_code.run (N:=N) u.code arrays
    (by rw [size]; exact hx) (by rw [size]; exact hy) h.safe
    (h.pc.trans (by cases a <;> rfl)) (h.reg _ _ (by cases a <;> rfl))
    (h.reg _ _ (by cases a <;> rfl))
  refine ⟨v,go.path,⟨go.line.trans ?_,go.safe,?_⟩,?_⟩
  · change _ = a.pc (if x < y then 1066 else 984)
    split <;> cases a <;> rfl
  · intro r z hr
    have low : ((a.r 890,i)::numerator a x ++ expanded a y).all
        (fun e => e.1 < a.divide.base) = true := by cases a <;> rfl
    rw [frame r (point_lt low hr)]
    exact h.reg r z hr
  · intro r hr z hz
    rw [frame r (hr.trans (by cases a <;> decide))]
    exact hz

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve
