import SigabaNeoStd.Circuit.RingOps.Impl.LutTimeGen
import SigabaNeoStd.Circuit.RingOps.Impl.LutProg

/-!
# Charged costs of the tables and of the main loop of `LutCoefs`

On every store whose loop words (the unary words and the templates) have fixed lengths, the
charged time `cnt M` of the tables and of the main loop is an explicit function of those lengths:
every bit branch chooses between programs of the same cost.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.RingArithmetic.MatLoops

/-- The loop words of the tables. -/
def Pt : Finset (Fin 68) := {tUW, tUE, tUKb, tTw, tTa}

/-- The loop words of the main loop. -/
def Pm : Finset (Fin 68) := {tUW, tUN, tUK, tUD, tTw, tTa}

/-- Close a goal `Fix P s0 (run p₁ (… (run pₙ t)))` from `Fix P s0 t`. -/
macro "fix_tac" : tactic => `(tactic| (repeat' (first | assumption |
  refine fix_run (by rfl) (by decide) ?_)))

/-! ### Loop-free pieces -/

section Pad
variable {k : ℕ}
@[simp] theorem pad_clear (i : Fin k) : (Prim.clear i).pad = 0 := rfl
@[simp] theorem pad_copy (i j : Fin k) : (Prim.copy i j).pad = 0 := rfl
@[simp] theorem pad_carry (f : DigitOp) (i j : Fin k) : (Prim.carry f i j).pad = 0 := rfl
@[simp] theorem pad_tail (i : Fin k) : (Prim.tail i).pad = 0 := rfl
@[simp] theorem pad_pop (i j : Fin k) : (Prim.pop i j).pad = 0 := rfl
@[simp] theorem pad_eq (i j f : Fin k) : (Prim.eq i j f).pad = 0 := rfl
@[simp] theorem pad_cons (i : Fin k) (b : Bool) : (Prim.cons i b).pad = 1 := rfl
@[simp] theorem pad_snoc (i : Fin k) (b : Bool) : (Prim.snoc i b).pad = 1 := rfl
end Pad

theorem cnt_bitStep (M : ℕ) (t : Tape.Store 68) : cnt M bitStep t = 44 * M + 71 := by
  simp only [bitStep, seqs, cnt, add, sub, condSub, dblB, cmaddB, maddRest, push, sin, setZero,
    pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self]
  ring

theorem cnt_dbl (M : ℕ) (t : Tape.Store 68) :
    cnt M (.seq (dblB tAH tDk tTOP tLOW) (setZero tDk)) t = 14 * M + 22 := by
  simp only [cnt, seqs, add, dblB, maddRest, push, sin, setZero, pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self]
  ring

theorem cnt_amb (M : ℕ) (t : Tape.Store 68) : cnt M (addModB tKa tKw tM2 tDp) t = 12 * M + 19 := by
  simp only [cnt, seqs, add, sub, addModB, condSub, pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self]
  ring

/-! ### The tables -/

/-- The charged time of one entry. -/
def Re (M E r w a : ℕ) : ℕ :=
  cLp M E (44 * M + 71) + (2 * M + 4) + (2 * M + 4) + cLp M r (14 * M + 22) +
    cLp M w (10 * M + 17) + cLp M a (10 * M + 17)

theorem costF_eBody (M : ℕ) (s0 : Tape.Store 68) :
    CostF Pt s0 M eBody (Re M (s0 tUE).length (s0 tUKb).length (s0 tTw).length
      (s0 tTa).length) := by
  intro t ht
  simp only [eBody, seqs, cnt_seq]
  rw [costF_cloop (P := Pt) (s0 := s0) (C := tCb) (W := tUE) (body := bitStep) (by rfl) (by decide)
      (by decide) (by decide) (costF_of (cnt_bitStep M)),
    costF_cloop (P := Pt) (s0 := s0) (C := tCl) (W := tUKb) (by rfl) (by decide) (by decide)
      (by decide) (costF_of (cnt_dbl M)),
    costF_swapG (P := Pt) (s0 := s0) (C := tCl) (W := tTw) (by decide),
    costF_swapG (P := Pt) (s0 := s0) (C := tCl) (W := tTa) (by decide)]
  · simp only [cnt, seqs, setZero, pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self, Re]
    ring_nf
    simp only [ite_self]
    ring
  all_goals fix_tac

/-- The charged time of the tables. -/
def Rtab (M W E r w a : ℕ) : ℕ := cLp M W (Re M E r w a)

theorem cnt_table (M : ℕ) (s0 : Tape.Store 68) :
    cnt M table s0 = Rtab M (s0 tUW).length (s0 tUE).length (s0 tUKb).length (s0 tTw).length
      (s0 tTa).length :=
  costF_cloop (P := Pt) (s0 := s0) (by rfl) (by decide) (by decide) (by decide) (costF_eBody M s0) s0
    fun _ _ => rfl

/-! ### The main loop -/

/-- The charged time of one entry `i`. -/
def Ri (M w a : ℕ) : ℕ := cLp M w (4 * M + 8) + cLp M a (4 * M + 8) + (104 * M + 167)

theorem costF_iBody (M : ℕ) (s0 : Tape.Store 68) :
    CostF Pm s0 M iBody (Ri M (s0 tTw).length (s0 tTa).length) := by
  intro t ht
  simp only [iBody, iLoad, seqs, cnt_seq]
  rw [costF_loadG (P := Pm) (s0 := s0) (C := tCl) (W := tTw) (by decide),
    costF_loadG (P := Pm) (s0 := s0) (C := tCl) (W := tTa) (by decide)]
  · simp only [cnt, seqs, iV, iAdd, iHalf, iOff, iClr, condAdd, add, sub, addModB, condSub, maddRest,
      push, sin, setZero, pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self, Ri]
    ring
  all_goals fix_tac

/-- The charged time of one coefficient `t`. -/
def Rt (M W w a K : ℕ) : ℕ :=
  (8 * M + 12) + cLp M W (Ri M w a) + (8 * M + 14) + cLp M K (10 * M + 17) + (12 * M + 18)

theorem costF_tBody (M : ℕ) (s0 : Tape.Store 68) :
    CostF Pm s0 M tBody (Rt M (s0 tUW).length (s0 tTw).length (s0 tTa).length
      (s0 tUK).length) := by
  intro t ht
  simp only [tBody, seqs, cnt_seq]
  rw [costF_cloop (P := Pm) (s0 := s0) (C := tCi) (W := tUW) (body := iBody) (by rfl) (by decide)
      (by decide) (by decide) (costF_iBody M s0),
    costF_swapG (P := Pm) (s0 := s0) (C := tCl) (W := tUK) (by decide)]
  · simp only [cnt, seqs, add, canonB, push, sin, setZero, pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self, Rt]
    ring
  all_goals fix_tac

/-- The charged time of one element `j`. -/
def Rj (M W N w a K d : ℕ) : ℕ :=
  (22 * M + 35) + cLp M N (Rt M W w a K) + (2 * M + 3) + cLp M d (12 * M + 19) + (12 * M + 18)

theorem costF_jBody (M : ℕ) (s0 : Tape.Store 68) :
    CostF Pm s0 M jBody (Rj M (s0 tUW).length (s0 tUN).length (s0 tTw).length (s0 tTa).length
      (s0 tUK).length (s0 tUD).length) := by
  intro t ht
  simp only [jBody, jPost, seqs, cnt_seq]
  rw [costF_cloop (P := Pm) (s0 := s0) (C := tCt) (W := tUN) (body := tBody) (by rfl) (by decide)
      (by decide) (by decide) (costF_tBody M s0),
    costF_cloop (P := Pm) (s0 := s0) (C := tCl) (W := tUD) (by rfl) (by decide)
      (by decide) (by decide) (costF_of (cnt_amb M))]
  · simp only [cnt, seqs, jPre, add, sub, condSub, setZero, pad_clear, pad_copy, pad_carry, pad_tail, pad_pop, pad_eq, pad_cons,
    pad_snoc, Nat.add_zero, ite_self, Rj]
    ring
  all_goals fix_tac

/-- The charged time of the main loop. -/
def Rmain (M W N w a K d : ℕ) : ℕ := cLp M W (Rj M W N w a K d)

theorem cnt_mainLoop (M : ℕ) (s0 : Tape.Store 68) :
    cnt M mainLoop s0 = Rmain M (s0 tUW).length (s0 tUN).length (s0 tTw).length
      (s0 tTa).length (s0 tUK).length (s0 tUD).length :=
  costF_cloop (P := Pm) (s0 := s0) (by rfl) (by decide) (by decide) (by decide) (costF_jBody M s0) s0
    fun _ _ => rfl

theorem cnt_fin (M : ℕ) (s : Tape.Store 68) : cnt M fin s = 64 * (2 * M + 3) := by
  simp only [fin, seqs, List.ofFn_succ, List.ofFn_zero, cnt, Prim.pad]
  ring

end SigabaNeo.Circuit.RingOps.LutTM
