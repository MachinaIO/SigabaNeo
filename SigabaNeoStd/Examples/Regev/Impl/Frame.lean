import SigabaNeoStd.Examples.Regev.Impl.Shapes
import SigabaNeoStd.Examples.Regev.Impl.Basic

/-!
# `Frame` on column primitives

On five tapes (`0` `n`, `1` `x`, `2` a loop counter, `3` a reader, `4` the output) the program
copies `x` to the counter and the reader, then for each bit appends `1` and the first bit of the
reader to the output and drops that bit, appends the closing `0`, moves the output to tape `0` and
clears the rest. The input `x` stays on tape `1` through the loop, so every one of the `n` rounds
sweeps `Θ(n)` cells: `Θ(n²)` steps.
-/

namespace SigabaNeo.Examples.Regev

open SigabaNeo.Graph SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.IRMachines

namespace FrameTM

/-- One round: append `1` and the first bit of the reader, drop that bit. -/
def body : Prog 5 :=
  .seq (.prim (.snoc 4 true)) (.seq (.prim (.snocHead 4 3)) (.prim (.tail 3)))

/-- The counter and the reader. -/
def pre : Prog 5 := .seq (.prim (.copy 2 1)) (.prim (.copy 3 1))

/-- The rounds. -/
def main : Prog 5 := .loop 2 body

/-- The closing `0`, the output to tape `0`, the rest cleared. -/
def post : Prog 5 :=
  .seq (.prim (.snoc 4 false)) (.seq (.prim (.copy 0 4))
    (.seq (.prim (.clear 1)) (.seq (.prim (.clear 3)) (.prim (.clear 4)))))

def prog : Prog 5 := .seq (.seq pre main) post

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

theorem obp : ObP ∅ prog := by
  unfold prog pre main body post
  obp_tac

/-- The framed bits, without the closing `0`. -/
def fr (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

theorem length_fr (l : List Bool) : (fr l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [fr, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; ring

theorem frameBits_eq (l : List Bool) : frameBits l = fr l ++ [false] := rfl

/-! ### Correctness -/

theorem run_pre (A X : List Bool) :
    run pre (ofList [A, X] : Tape.Store 5) = ofList [A, X, X, X, []] := by
  funext i
  fin_cases i <;> simp [pre, run_prim, Prim.apply, ofList]

theorem run_step (A X D F : List Bool) (d : Bool) :
    roundStep 2 body (ofList [A, X, d :: D, d :: D, F] : Tape.Store 5) =
      ofList [A, X, D, D, F ++ [true, d]] := by
  funext i
  fin_cases i <;> simp [roundStep, body, run_prim, Prim.apply, ofList, Tape.tailAt]

theorem iter (A X : List Bool) : ∀ j ≤ X.length,
    (roundStep 2 body)^[j] (ofList [A, X, X, X, []] : Tape.Store 5) =
      ofList [A, X, X.drop j, X.drop j, fr (X.take j)]
  | 0, _ => by simp [fr]
  | j + 1, h => by
    rw [Function.iterate_succ_apply', iter A X j (by omega),
      List.drop_eq_getElem_cons (show j < X.length by omega), run_step]
    rw [List.take_add_one, List.getElem?_eq_getElem (show j < X.length by omega)]
    simp only [fr, Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

theorem run_main (A X : List Bool) :
    run main (ofList [A, X, X, X, []] : Tape.Store 5) = ofList [A, X, [], [], fr X] := by
  rw [main, run_loop]
  have := iter A X X.length le_rfl
  simp only [List.drop_length, List.take_length] at this
  exact this

theorem run_post (A X F : List Bool) :
    run post (ofList [A, X, [], [], F] : Tape.Store 5) = ofList [F ++ [false]] := by
  funext i
  fin_cases i <;> simp [post, run_prim, Prim.apply, ofList]

theorem run_prog (A X : List Bool) :
    run prog (ofList [A, X] : Tape.Store 5) = ofList [frameBits X] := by
  simp only [prog, run_seq, run_pre, run_main, run_post, frameBits_eq]

/-! ### The IR -/

theorem inputStore_eq (n : ℕ) (xs : List (List ℕ)) :
    Frame.inputStore 5 [n] xs =
      ofList [IR.bitsBE (Nat.size n) n, (xs.getD 0 []).flatMap (IR.bitsBE 1)] := by
  funext i
  match xs with
  | [] => fin_cases i <;> simp [IR.inputStore, IR.words, Frame, pt]
  | x :: xs => fin_cases i <;> simp [IR.inputStore, IR.words, Frame, pt, Size.eval]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Frame.Admissible ps xs) :
    ∃ n x, ps = [n] ∧ xs = [x] ∧ x.length = n ∧ ∀ y ∈ x, y < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n], [x], _, _ =>
    simp only [Frame, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hsh
    refine ⟨n, x, rfl, rfl, ?_, ?_⟩
    · simpa [IR.env, Size.eval, List.lookup] using hsh.1
    · simpa [Size.eval] using hsh.2

theorem flatMap_bitsToNats (bs : List Bool) : (bitsToNats bs).flatMap (IR.bitsBE 1) = bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [bitsToNats, List.map_cons, List.flatMap_cons] at ih ⊢
    rw [ih]
    cases b <;> rfl

theorem fit_of_length {L : ℕ} {xs : List ℕ} (h : xs.length = L) : fit L xs = xs := by
  simp [fit, ← h]

theorem implements :
    (toIR (progM (relay Frame prog))).Implements Frame
      fun ps => exactTime (relay Frame prog) (canon Frame 5 ps) :=
  implements_prog Frame prog wf coinFree (P := ∅) (by simp) obp (fun _ => rfl) (by decide)
    fun ps xs h => by
    obtain ⟨n, x, rfl, rfl, hl, hx⟩ := admissible h
    rw [inputStore_eq, List.getD_cons_zero, run_prog]
    have e : Frame.meaning [n] [x] [] = [bitsToNats (frameBits (natsToBits (fit n x)))] := rfl
    have ho : Frame.outputStore0 5 [n] [bitsToNats (frameBits (natsToBits (fit n x)))] =
        ofList [(bitsToNats (frameBits (natsToBits (fit n x)))).flatMap (IR.bitsBE 1)] := by
      funext i
      fin_cases i <;> simp [IR.outputStore0, IR.words, Frame, pt, Size.eval]
    rw [e, ho, flatMap_bitsToNats, fit_of_length hl, flatMap_bitsBE_one hx]

/-! ### Running time -/

theorem maxLen_le {s : Tape.Store 5} {M : ℕ} (h : ∀ i, (s i).length ≤ M) : maxLen s ≤ M :=
  Finset.sup_le fun i _ => h i

/-- No word is ever longer than `M`. -/
theorem maxLe_prog (A X : List Bool) {M : ℕ} (hA : A.length ≤ M) (hX : 2 * X.length + 1 ≤ M) :
    MaxLe M prog (ofList [A, X] : Tape.Store 5) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact maxLen_le fun i => by fin_cases i <;> simp [ofList] <;> omega
  · exact maxLen_le fun i => by fin_cases i <;> simp [ofList, run_prim, Prim.apply] <;> omega
  · show MaxLe M main (run pre (ofList [A, X]))
    rw [run_pre]
    intro j hj
    have hj' : j < X.length := by simpa [ofList] using hj
    rw [iter A X j hj'.le, List.drop_eq_getElem_cons hj']
    refine ⟨maxLen_le fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [ofList, length_fr] <;> omega
    · exact maxLen_le fun i => by
        fin_cases i <;> simp [ofList, length_fr, Tape.tailAt] <;> omega
    · exact maxLen_le fun i => by
        fin_cases i <;> simp [ofList, length_fr, Tape.tailAt, run_prim, Prim.apply] <;> omega
    · exact maxLen_le fun i => by
        fin_cases i <;> simp [ofList, length_fr, Tape.tailAt, run_prim, Prim.apply] <;> omega
  · show MaxLe M post (run main (run pre (ofList [A, X])))
    rw [run_pre, run_main]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    all_goals
      refine maxLen_le fun i => ?_
      fin_cases i <;> simp [ofList, length_fr, run_prim, Prim.apply] <;> omega

/-- The time with every sweep charged `M`. -/
theorem cnt_prog (A X : List Bool) (M : ℕ) :
    cnt M (.seq pre main) (ofList [A, X] : Tape.Store 5) =
      4 * M + 7 + (if X = [] then 1 else X.length * (8 * M + 17)) ∧
    cnt M prog (ofList [A, X] : Tape.Store 5) =
      cnt M (.seq pre main) (ofList [A, X] : Tape.Store 5) + (10 * M + 17) := by
  have hm : cnt M main (ofList [A, X, X, X, []] : Tape.Store 5) =
      1 + if X = [] then 1 else X.length * (2 * M + 4 + (6 * M + 13)) := by
    rw [main, cnt_loop_const M 2 body _ (R := 6 * M + 13) fun j _ => by
      simp only [body, cnt, Prim.pad]; ring]
    simp [ofList]
  have e1 : cnt M (.seq pre main) (ofList [A, X] : Tape.Store 5) =
      4 * M + 7 + (if X = [] then 1 else X.length * (8 * M + 17)) := by
    simp only [cnt]
    rw [show run pre (ofList [A, X]) = _ from run_pre A X, hm]
    simp only [pre, cnt, Prim.pad]
    split_ifs <;> ring
  refine ⟨e1, ?_⟩
  simp only [prog, cnt]
  simp only [post, cnt, Prim.pad]
  ring

theorem canon_eq (n : ℕ) :
    canon Frame 5 [n] =
      ofList [IR.bitsBE (Nat.size n) n, (List.replicate n 0).flatMap (IR.bitsBE 1)] := by
  rw [canon, inputStore_eq]
  simp [IR.zeroInputs, Frame, pt, IR.env, Size.eval]

theorem steps_bounds (n : ℕ) :
    n * n ≤ exactTime prog (canon Frame 5 [n]) ∧
      exactTime prog (canon Frame 5 [n]) ≤ 16 * (n * n) + 53 * n + 39 := by
  rw [canon_eq]
  set A := IR.bitsBE (Nat.size n) n
  set X := (List.replicate n 0).flatMap (IR.bitsBE 1)
  have hX : X.length = n := by simp [X, List.length_flatMap, IR.length_bitsBE, List.sum_replicate]
  have hA : A.length ≤ n := by simpa [A, IR.length_bitsBE] using size_le_self n
  constructor
  · have hg := maxGe_of_preserves (c := 1) (.seq pre main) rfl (preserves_of_preservesB rfl)
      (ofList [A, X] : Tape.Store 5)
    have h1 := cnt_le_exactTime _ _ hg
    have e : (ofList [A, X] : Tape.Store 5) 1 = X := rfl
    rw [e, hX, (cnt_prog A X n).1] at h1
    have h2 : exactTime (.seq pre main) (ofList [A, X] : Tape.Store 5) ≤
        exactTime prog (ofList [A, X]) := by
      simp only [prog, exactTime_seq]; omega
    split_ifs at h1 with hx
    · rw [hx] at hX; subst hX; simp
    · nlinarith
  · have h1 := exactTime_le_cnt _ _ (maxLe_prog A X (M := 2 * n + 1) (by omega) (by omega))
    rw [(cnt_prog A X _).2, (cnt_prog A X _).1, hX] at h1
    split_ifs at h1 <;> nlinarith

end FrameTM

/-- **`Frame` on column primitives**, `Θ(n²)` steps. -/
def Frame.tm : Impl Frame :=
  progImpl Frame Frame.shaped FrameTM.prog (.mul "n" "n")
    FrameTM.implements rfl
    ⟨110, by norm_num, fun ps hps => by
    match ps, hps with
    | [n], _ =>
      have h := FrameTM.steps_bounds n
      have e1 : Frame.env [n] "n" = n := rfl
      simp only [Size.eval, e1]
      have := Nat.le_mul_self n
      constructor <;> omega⟩

end SigabaNeo.Examples.Regev
