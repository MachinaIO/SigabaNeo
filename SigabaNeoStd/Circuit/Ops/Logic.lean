import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Basic

/-!
# `And`, `Or`, `AndNot` on column primitives

Two tapes hold the input bits `a` and `b`. One `carry` primitive combines them on tape `0`, a
second clears tape `1`: a constant number of steps.

The namespace `LogicTM` also holds straight-line programs (`line`) and their running time, used by
the other small machines of the reduction.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace LogicTM

/-! ### Straight-line programs -/

section Line

variable {k : ℕ}

/-- A nonempty straight line of primitives. -/
def line : Prim k → List (Prim k) → Prog k
  | p, [] => .prim p
  | p, q :: qs => .seq (.prim p) (line q qs)

theorem wf_line : ∀ (p : Prim k) (ps : List (Prim k)), (line p ps).WF
  | _, [] => trivial
  | _, q :: qs => ⟨trivial, wf_line q qs⟩

theorem coinFree_line : ∀ (p : Prim k) (ps : List (Prim k)), (line p ps).CoinFree
  | _, [] => rfl
  | p, q :: qs => by
    have h : (line q qs).coinFreeB = true := coinFree_line q qs
    show (Prog.seq (.prim p) (line q qs)).coinFreeB = true
    simp [Prog.coinFreeB, h]

theorem obl_line : ∀ (p : Prim k) (ps : List (Prim k)), Obl (line p ps)
  | p, [] => .prim p
  | p, q :: qs => .seq (.prim p) (obl_line q qs)

/-- Straight lines are oblivious: no public tapes needed. -/
theorem obp_line (p : Prim k) (ps : List (Prim k)) : ObP ∅ (line p ps) :=
  ObP.of_obl (obl_line p ps) (coinFree_line p ps) (by simp)

theorem grow_le (p : Prim k) : p.grow ≤ 1 := by cases p <;> simp [Prim.grow]
theorem pad_le (p : Prim k) : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]

/-- A straight line of `N + 1` primitives sweeps words at most `L + N + 1` long. -/
theorem timeBound_line : ∀ (p : Prim k) (ps : List (Prim k)) (L : ℕ),
    timeBound (line p ps) L ≤ (ps.length + 1) * (2 * (L + ps.length + 1) + 3)
  | p, [], L => by
    simp only [line, timeBound]
    have := pad_le p
    simp
    omega
  | p, q :: ps, L => by
    have ih := timeBound_line q ps (L + p.grow)
    show 2 * (L + p.pad) + 3 + timeBound (line q ps) (L + p.grow) ≤ _
    have := pad_le p; have := grow_le p
    simp only [List.length_cons] at ih ⊢
    nlinarith

theorem le_exactTime_line (p : Prim k) (ps : List (Prim k)) (s : Tape.Store k) :
    2 * maxLen s + 3 ≤ exactTime (line p ps) s := by
  cases ps with
  | nil => simp only [line, exactTime_prim]; omega
  | cons q qs =>
    have := le_exactTime_seq_left (.prim p) (line q qs) s
    rw [exactTime_prim] at this
    exact le_trans (by omega) this

theorem exactTime_line_le (p : Prim k) (ps : List (Prim k)) (s : Tape.Store k) {L : ℕ}
    (hs : maxLen s ≤ L) :
    exactTime (line p ps) s ≤ (ps.length + 1) * (2 * (L + ps.length + 1) + 3) :=
  (exactTime_le_timeBound _ (coinFree_line p ps) _ _ hs).trans (timeBound_line p ps L)

end Line

theorem bitsBE_toNat (x : Bool) : Component.bitsBE 1 x.toNat = [x] := by cases x <;> rfl

/-! ### The machines -/

def andOp : DigitOp := fun x y _ => (x && y, false)
def orOp : DigitOp := fun x y _ => (x || y, false)
def andNotOp : DigitOp := fun x y _ => (x && !y, false)

/-- `0 := f 0 1`, then clear tape `1`. -/
def prog (f : DigitOp) : Prog 2 := line (.carry f 0 1) [.clear 1]

theorem obp (f : DigitOp) : ObP ∅ (prog f) := obp_line _ _

theorem run_prog (f : DigitOp) (x y : Bool) :
    run (prog f) (ofList [[x], [y]] : Tape.Store 2) = ofList [[(f x y false).1]] := by
  funext i
  fin_cases i <;> simp [prog, line, run_prim, Prim.apply, ofList, carryOp]

/-- The common shape of the three Components. -/
theorem admissible {component : Component} (hp : component.params = []) (hi : component.inputs = [pt "a" 1 1, pt "b" 1 1])
    {ps : List ℕ} {xs : List (List ℕ)} (h : component.Admissible ps xs) :
    ∃ a b, ps = [] ∧ xs = [[a], [b]] ∧ a < 2 ∧ b < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [hp] at hps
  rw [hi] at hxl hsh
  match ps, xs, hps, hxl with
  | [], [aa, bb], _, _ =>
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval] at hsh
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := hsh
    match aa, bb, ha, hb with
    | [a], [b], _, _ => exact ⟨a, b, rfl, rfl, by simpa using ha', by simpa using hb'⟩

theorem inputStore_eq {component : Component} (_hp : component.params = []) (hi : component.inputs = [pt "a" 1 1, pt "b" 1 1])
    (a b : ℕ) :
    component.inputStore 2 [] [[a], [b]] = ofList [Component.bitsBE 1 a, Component.bitsBE 1 b] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, hi, pt, Size.eval]

theorem outputStore_eq {component : Component} (ho : component.outputs = [pt "c" 1 1]) (x : Bool) :
    component.outputStore0 2 [] [[x.toNat]] = ofList [[x]] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, ho, pt, Size.eval, bitsBE_toNat]

theorem implements {component : Component} (f : DigitOp) (g : Bool → Bool → Bool)
    (hf : ∀ x y, (f x y false).1 = g x y) (hp : component.params = [])
    (hi : component.inputs = [pt "a" 1 1, pt "b" 1 1]) (ho : component.outputs = [pt "c" 1 1])
    (hrand : ∀ ps, component.randAt ps = 0)
    (hm : ∀ a b, component.meaning [] [[a], [b]] [] = [[(g (a != 0) (b != 0)).toNat]]) :
    (toComponent (progM (relay component (prog f)))).Implements component
      fun ps => exactTime (relay component (prog f)) (canon component 2 ps) :=
  implements_prog component (prog f) (wf_line _ _) (coinFree_line _ _) (P := ∅) (by simp) (obp f) hrand
    (by rw [hp, ho]; decide) fun ps xs h => by
    obtain ⟨a, b, rfl, rfl, ha, hb⟩ := admissible hp hi h
    rw [inputStore_eq hp hi, bitsBE_one ha, bitsBE_one hb, run_prog, hm, outputStore_eq ho, hf]

theorem steps_bounds (f : DigitOp) (s : Tape.Store 2) (hs : maxLen s ≤ 1) :
    1 ≤ exactTime (prog f) s ∧ exactTime (prog f) s ≤ 30 := by
  constructor
  · have := le_exactTime_line (.carry f 0 1) [.clear 1] s
    exact le_trans (by omega) this
  · have := exactTime_line_le (.carry f 0 1) [.clear 1] s hs
    exact this.trans (by norm_num)

theorem maxLen_canon {component : Component} (hp : component.params = []) (hi : component.inputs = [pt "a" 1 1, pt "b" 1 1]) :
    maxLen (canon component 2 []) ≤ 1 := by
  rw [canon, show component.zeroInputs [] = [[0], [0]] by simp [Component.zeroInputs, hi, pt, Size.eval],
    inputStore_eq hp hi]
  exact maxLen_ofList_le (by simp [Component.length_bitsBE])

end LogicTM

open LogicTM in
/-- **`And` on column primitives**, a constant number of steps. -/
def And.tm : Impl And :=
  progImpl And And.shaped (prog andOp) 1
    (implements andOp (· && ·) (fun _ _ => rfl) rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl)) rfl
    ⟨30, by norm_num, fun ps hps => by
    match ps, hps with
    | [], _ =>
      have h := steps_bounds andOp _ (maxLen_canon (component := And) rfl rfl)
      simp only [Size.eval]
      constructor <;> omega⟩

open LogicTM in
/-- **`Or` on column primitives**, a constant number of steps. -/
def Or.tm : Impl Or :=
  progImpl Or Or.shaped (prog orOp) 1
    (implements orOp (· || ·) (fun _ _ => rfl) rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl)) rfl
    ⟨30, by norm_num, fun ps hps => by
    match ps, hps with
    | [], _ =>
      have h := steps_bounds orOp _ (maxLen_canon (component := Or) rfl rfl)
      simp only [Size.eval]
      constructor <;> omega⟩

open LogicTM in
/-- **`AndNot` on column primitives**, a constant number of steps. -/
def AndNot.tm : Impl AndNot :=
  progImpl AndNot AndNot.shaped (prog andNotOp) 1
    (implements andNotOp (fun x y => x && !y) (fun _ _ => rfl) rfl rfl rfl (fun _ => rfl) (fun _ _ => rfl)) rfl
    ⟨30, by norm_num, fun ps hps => by
    match ps, hps with
    | [], _ =>
      have h := steps_bounds andNotOp _ (maxLen_canon (component := AndNot) rfl rfl)
      simp only [Size.eval]
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops
