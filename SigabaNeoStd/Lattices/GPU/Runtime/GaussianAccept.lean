import SigabaNeoStd.Lattices.GPU.Runtime.GaussianTests

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7300000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

open IntOp
variable {q : ℕ}

theorem expBit (v : Input) (i a n : ℕ) (c : Cursor) (f : ℕ) :
    (v.expFrom i a n c f).value < 2 := by
  induction f generalizing c n with
  | zero => exact Nat.zero_lt_succ _
  | succ f ih =>
    rw [Input.expFrom];split
    · exact Nat.mod_lt _ (by decide)
    dsimp only
    split
    · exact Nat.mod_lt _ (by decide)
    split
    · exact ih _ _
    · exact Nat.zero_lt_succ _

theorem acceptBit (v : Input) (i x k : ℕ) (c : Cursor) :
    (v.accept i x k c).value < 2 := by
  rw [Input.accept]
  split
  · rename_i stop
    rw [stop];decide
  · exact expBit ..

/-- Each successful integral continuation increments the counter. On
the last one, continue directly into the fractional test. -/
theorem testsRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j x : ℕ) (z : Bool) (b : a < v.denom)
    (ok : c.Valid v.words) (l : q+1 < B) (steps : q+1-k = n) :
    let u := v.units i c n
    Through P t R W M (testStart v L i j k q a x z c) M
      (expEnd v L i j x z (if u.value = 0 then u else v.exponential i a u.cur)) := by
  induction n generalizing k c with
  | zero =>
    dsimp only [Input.units]
    rw [testStart,ite_eq_left (by omega),ite_eq_right (by decide : ¬1=0)]
    exact expRun h d hi access j x z b ok (Nat.zero_lt_one) (by have := h.budget ok;omega)
      (by omega)
  | succ n ih =>
    have le : k ≤ q := by omega
    rw [testStart,ite_eq_right (by omega)]
    refine (unitRun h d hi access j (.whole q a x z) k ok).chain ?_
    obtain ⟨u,lt⟩ := unit_ok h i ok
    rw [Input.units]
    by_cases done : (v.unit i c).value = 0
    · rw [ite_eq_left done,ite_eq_left done]
      have take := congrArg some ((congrArg IntOp.taken (zero16_eq lt)).trans
        ((taken_bit _).trans (decide_eq_true done)))
      refine through (path:=.block 12 [] (.branch true .stop)) (d.code t) ?_
      exact path%[12,take,rfl,rfl,congrArg some done.symm,kept% 34]
    · rw [ite_eq_right done]
      have on := Bool.eq_true_of_not_eq_false (fun e => done (u.failed e))
      exact (unitPassed d i j a x z l le lt done on).chain (ih u.valid (k:=k+1) (by omega))

theorem acceptRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (j : ℕ) (hx : x < B) (z : Bool)
    (ok : c.Valid v.words) (l : k ≤ 2^63) :
    Through P t R W M (ratioStart v L i j k x z c) M
      (expEnd v L i j x z (v.accept i x k c)) := by
  obtain ⟨run,b⟩ := ratioRun (W:=W) (t:=t) h d access i j hx z ok l
  refine (run.chain (startTests h d i j x z ok l b)).chain ?_
  let q := (v.ratio x (v.budget c+k)).whole
  have limit : min q (v.budget c+k+1)+1 < B := by
    have := h.budget ok
    have := min_le_right q (v.budget c+k+1)
    omega
  exact testsRun h d hi access j x z b.2 ok limit rfl

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample
