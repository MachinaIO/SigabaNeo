import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Logic

/-!
# `Mux` on column primitives

Five tapes: `0` `n`, `1` `w`, `2` the bit `c`, `3` and `4` the words `a` and `b` of `n w` bits.
A branch on the bit `c` copies `a` or `b` to tape `0`; both branches are the same primitive up to
its source tape, so the time does not depend on `c`. Then the other tapes are cleared:
`Θ(n w + log n + log w)` steps.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines LogicTM

namespace MuxTM

def keepA : DigitOp := fun x _ _ => (x, false)
def takeB : DigitOp := fun _ y _ => (y, false)

theorem carryOp_keepA : ∀ xs ys : List Bool, (carryOp keepA xs ys).2 = xs
  | [], _ => rfl
  | x :: xs, ys => by simp [carryOp, keepA, carryOp_keepA xs]

theorem carryOp_takeB : ∀ xs ys : List Bool, ys.length = xs.length → (carryOp takeB xs ys).2 = ys
  | [], [], _ => rfl
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp [carryOp, takeB, carryOp_takeB xs ys h]

/-- Copy `a` to tape `0`, then keep it or overwrite it with `b`: a balanced branch. -/
def sel : Prog 5 :=
  .seq (.prim (.copy 0 3)) (.ifBit 2 (.prim (.carry keepA 0 4)) (.prim (.carry takeB 0 4)))

def fin : Prog 5 := line (.clear 1) [.clear 2, .clear 3, .clear 4]

def prog : Prog 5 := .seq sel fin

theorem wf : prog.WF := ⟨⟨trivial, trivial, trivial⟩, wf_line _ _⟩
theorem coinFree : prog.CoinFree := rfl

theorem obp : ObP ∅ prog :=
  .seq (.seq (ObP.prim' (by decide)) (.ifBitX 2 (ObP.prim' (by decide)) (ObP.prim' (by decide))
    (crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl (by simp) (by simp)))) (obp_line _ _)

theorem run_prog (A0 A1 A B : List Bool) (c : Bool) (h : B.length = A.length) :
    run prog (ofList [A0, A1, [c], A, B] : Tape.Store 5) = ofList [if c then A else B] := by
  funext i
  cases c <;> fin_cases i <;> simp [prog, sel, fin, line, run_ifBit, run_prim, Prim.apply, ofList,
    hd, carryOp_keepA, carryOp_takeB _ _ h]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Mux.Admissible ps xs) :
    ∃ n w c a b, ps = [n, w] ∧ xs = [[c], a, b] ∧ c < 2 ∧ a.length = n ∧ b.length = n := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [cc, a, b], _, _ =>
    simp only [Mux, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval] at hsh
    obtain ⟨⟨hc, hc'⟩, ⟨ha, -⟩, ⟨hb, -⟩⟩ := hsh
    match cc, hc with
    | [c], _ =>
      refine ⟨n, w, c, a, b, rfl, rfl, by simpa using hc', ?_, ?_⟩
      · simpa [Component.env, List.lookup] using ha
      · simpa [Component.env, List.lookup] using hb

theorem inputStore_eq (n w c : ℕ) (a b : List ℕ) :
    Mux.inputStore 5 [n, w] [[c], a, b] =
      ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w, Component.bitsBE 1 c,
        a.flatMap (Component.bitsBE w), b.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Mux, pt, Size.eval, Component.env, List.lookup]

theorem implements :
    (toComponent (progM (relay Mux prog))).Implements Mux
      fun ps => exactTime (relay Mux prog) (canon Mux 5 ps) :=
  implements_prog Mux prog wf coinFree (P := ∅) (by simp) obp (fun _ => rfl) (by decide)
    fun ps xs h => by
    obtain ⟨n, w, c, a, b, rfl, rfl, hc, ha, hb⟩ := admissible h
    rw [inputStore_eq, bitsBE_one hc, run_prog _ _ _ _ _ (by simp [List.length_flatMap, Component.length_bitsBE, ha, hb])]
    have e : Mux.meaning [n, w] [[c], a, b] [] = [if c != 0 then a else b] := by
      simp only [Mux, elem, port, par, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons,
        fit_of_length ha, fit_of_length hb]
    rw [e]
    funext i
    cases hcc : (c != 0) <;>
      fin_cases i <;> simp [Component.outputStore0, Component.words, Mux, pt, Size.eval, Component.env, List.lookup]

/-! ### Running time -/

/-- The longest word at the start. -/
def M (n w : ℕ) : ℕ := max (max (Nat.size n) (Nat.size w)) (max (n * w) 1)

theorem canon_eq (n w : ℕ) :
    canon Mux 5 [n, w] =
      ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w, Component.bitsBE 1 0,
        (List.replicate n 0).flatMap (Component.bitsBE w), (List.replicate n 0).flatMap (Component.bitsBE w)] := by
  rw [canon, show Mux.zeroInputs [n, w] = [[0], List.replicate n 0, List.replicate n 0] by
    simp [Component.zeroInputs, Mux, pt, Component.env, Size.eval], inputStore_eq]

theorem maxLen5 (A0 A1 A2 A3 A4 : List Bool) :
    maxLen (ofList [A0, A1, A2, A3, A4] : Tape.Store 5) =
      max (max A0.length A1.length) (max A2.length (max A3.length A4.length)) := by
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · have h0 := le_maxLen_ofList (k := 5) [A0, A1, A2, A3, A4] 0
    have h1 := le_maxLen_ofList (k := 5) [A0, A1, A2, A3, A4] 1
    have h2 := le_maxLen_ofList (k := 5) [A0, A1, A2, A3, A4] 2
    have h3 := le_maxLen_ofList (k := 5) [A0, A1, A2, A3, A4] 3
    have h4 := le_maxLen_ofList (k := 5) [A0, A1, A2, A3, A4] 4
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ] at h0 h1 h2
    change A3.length ≤ _ at h3
    change A4.length ≤ _ at h4
    omega

theorem maxLen_canon (n w : ℕ) : maxLen (canon Mux 5 [n, w]) = M n w := by
  rw [canon_eq, maxLen5]
  have hq : ((List.replicate n 0).flatMap (Component.bitsBE w)).length = n * w := by
    simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  rw [hq, Component.length_bitsBE, Component.length_bitsBE, Component.length_bitsBE, M]
  omega

theorem steps_bounds (n w : ℕ) :
    2 * M n w + 3 ≤ exactTime prog (canon Mux 5 [n, w]) ∧
      exactTime prog (canon Mux 5 [n, w]) ≤ 30 * M n w + 60 := by
  constructor
  · have h1 := le_exactTime_seq_left sel fin (canon Mux 5 [n, w])
    have h2 := le_exactTime_seq_left (.prim (.copy 0 3))
      (.ifBit 2 (.prim (.carry keepA 0 4)) (.prim (.carry takeB 0 4))) (canon Mux 5 [n, w])
    rw [exactTime_prim, maxLen_canon] at h2
    exact le_trans (by simp only [Prim.pad]; omega) (h2.trans h1)
  · refine (exactTime_le_timeBound prog coinFree _ _ (maxLen_canon n w).le).trans ?_
    simp [prog, sel, fin, line, timeBound, lenBound, Prim.pad, Prim.grow]
    omega

end MuxTM

/-- **`Mux` on column primitives**: a balanced branch and four clears,
`Θ(n w + log n + log w)` steps. -/
def Mux.tm : Impl Mux :=
  progImpl Mux Mux.shaped MuxTM.prog (.add (.mul "n" "w") (.add (.clog2 "n") (.clog2 "w")))
    MuxTM.implements rfl
    ⟨100, by norm_num, fun ps hps => by
    match ps, hps with
    | [n, w], _ =>
      have h := MuxTM.steps_bounds n w
      have hs : ∀ x, Nat.clog 2 x ≤ Nat.size x := clog_le_size
      have hs' : ∀ x, Nat.size x ≤ Nat.clog 2 x + 1 := size_le_clog
      have e1 : Mux.env [n, w] "n" = n := rfl
      have e2 : Mux.env [n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2]
      simp only [MuxTM.M] at h
      have := hs n; have := hs w; have := hs' n; have := hs' w
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops
