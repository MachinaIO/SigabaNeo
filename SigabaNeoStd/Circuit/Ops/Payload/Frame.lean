import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# `Frame` on column primitives

The machine runs on the tapes after the parameter tape only (`implements_extend`): `0` the input
`x` (the output tape), `1` a loop counter, `2` a reader, `3` the output under construction. It
copies `x` to the counter and the reader, then for each bit appends `1` and the first bit of the
reader to the output and drops that bit, appends the closing `0`, moves the output to tape `0` and
clears the rest. The input `x` stays on tape `0` through the loop, so every one of the `n` rounds
sweeps `Θ(n)` cells: `Θ(n²)` steps. The parameter tape is never touched.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace FramePayloadTM

/-- One round: append `1` and the first bit of the reader, drop that bit. -/
def body : Prog 4 :=
  .seq (.prim (.snoc 3 true)) (.seq (.prim (.snocHead 3 2)) (.prim (.tail 2)))

/-- The counter and the reader. -/
def pre : Prog 4 := .seq (.prim (.copy 1 0)) (.prim (.copy 2 0))

/-- The rounds. -/
def main : Prog 4 := .loop 1 body

/-- The closing `0`, the output to tape `0`, the rest cleared. -/
def post : Prog 4 :=
  .seq (.prim (.snoc 3 false)) (.seq (.prim (.copy 0 3)) (.seq (.prim (.clear 2)) (.prim (.clear 3))))

def prog : Prog 4 := .seq (.seq pre main) post

/-- The tapes after the parameter tape. -/
def e : Fin 4 ↪ Fin 5 := ⟨fun j => j.succ, Fin.succ_injective _⟩

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

theorem obl : prog.Obl := by
  unfold prog pre main body post
  exact .seq (.seq (.seq (.prim _) (.prim _)) (.loop _ (.seq (.prim _) (.seq (.prim _) (.prim _)))))
    (.seq (.prim _) (.seq (.prim _) (.seq (.prim _) (.prim _))))

/-- The framed bits, without the closing `0`. -/
def fr (l : List Bool) : List Bool := l.flatMap fun b => [true, b]

theorem length_fr (l : List Bool) : (fr l).length = 2 * l.length := by
  induction l with
  | nil => rfl
  | cons b l ih => simp only [fr, List.flatMap_cons, List.length_append] at ih ⊢; simp [ih]; ring

theorem frameBits_eq (l : List Bool) : frameBits l = fr l ++ [false] := rfl

/-! ### Correctness -/

theorem run_pre (X : List Bool) :
    run pre (ofList [X] : Tape.Store 4) = ofList [X, X, X, []] := by
  funext i
  fin_cases i <;> simp [pre, run_prim, Prim.apply, ofList]

theorem run_step (X D F : List Bool) (d : Bool) :
    roundStep 1 body (ofList [X, d :: D, d :: D, F] : Tape.Store 4) =
      ofList [X, D, D, F ++ [true, d]] := by
  funext i
  fin_cases i <;> simp [roundStep, body, run_prim, Prim.apply, ofList, Tape.tailAt]

theorem iter (X : List Bool) : ∀ j ≤ X.length,
    (roundStep 1 body)^[j] (ofList [X, X, X, []] : Tape.Store 4) =
      ofList [X, X.drop j, X.drop j, fr (X.take j)]
  | 0, _ => by simp [fr]
  | j + 1, h => by
    rw [Function.iterate_succ_apply', iter X j (by omega),
      List.drop_eq_getElem_cons (show j < X.length by omega), run_step]
    rw [List.take_add_one, List.getElem?_eq_getElem (show j < X.length by omega)]
    simp only [fr, Option.toList_some, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil]

theorem run_main (X : List Bool) :
    run main (ofList [X, X, X, []] : Tape.Store 4) = ofList [X, [], [], fr X] := by
  rw [main, run_loop]
  have := iter X X.length le_rfl
  simp only [List.drop_length, List.take_length] at this
  exact this

theorem run_post (X F : List Bool) :
    run post (ofList [X, [], [], F] : Tape.Store 4) = ofList [F ++ [false]] := by
  funext i
  fin_cases i <;> simp [post, run_prim, Prim.apply, ofList]

theorem run_prog (X : List Bool) :
    run prog (ofList [X] : Tape.Store 4) = ofList [frameBits X] := by
  simp only [prog, run_seq, run_pre, run_main, run_post, frameBits_eq]

/-! ### The Component -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Frame.Admissible ps xs) :
    ∃ n x, ps = [n] ∧ xs = [x] ∧ x.length = n ∧ ∀ y ∈ x, y < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n], [x], _, _ =>
    simp only [Frame, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq] at hsh
    refine ⟨n, x, rfl, rfl, ?_, ?_⟩
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1
    · simpa [Size.eval] using hsh.2

theorem view_eq (n : ℕ) (xs : List (List ℕ)) :
    (fun j => Frame.inputStore 5 [n] xs (e j)) =
      (ofList [(xs.getD 0 []).flatMap (Component.bitsBE 1)] : Tape.Store 4) := by
  funext j
  match xs with
  | [] => fin_cases j <;> simp [e, Component.inputStore, Component.words, Frame, pt, ofList]
  | x :: xs => fin_cases j <;> simp [e, Component.inputStore, Component.words, Frame, pt, Size.eval, ofList]

theorem implements :
    (toComponent (Turing.MultiTapePTM.ofDeterministic ((Exact.detOf (compile prog)).extendTapes e) :
      PM 5 prog.State)).Implements Frame
      (fun ps => exactTime prog (fun j => canon Frame 5 ps (e j))) :=
  implements_extend Frame e prog wf coinFree obl (fun _ => rfl) fun ps xs hx i hi => by
    obtain ⟨n, x, rfl, rfl, hl, hxb⟩ := admissible hx
    have hi1 : 1 ≤ i.val := by simpa using hi
    obtain ⟨j, rfl⟩ : i ∈ Set.range e := ⟨⟨i.val - 1, by omega⟩, Fin.ext (by simp [e]; omega)⟩
    rw [place_apply_embed, view_eq, List.getD_cons_zero, run_prog, Ops.flatMap_bitsBE_one hxb]
    have e1 : Frame.meaning [n] [x] [] = [bitsToNats (frameBits (natsToBits (fit n x)))] := rfl
    rw [e1, Ops.fit_of_length hl]
    fin_cases j
    · simp [e, ofList, Component.outputStore, Component.words, Frame, pt, Size.eval, Ops.flatMap_bitsToNats]
    all_goals simp [e, ofList, Component.outputStore, Component.words, Frame, pt]

/-! ### Running time -/

theorem maxLen_le {s : Tape.Store 4} {M : ℕ} (h : ∀ i, (s i).length ≤ M) : maxLen s ≤ M :=
  Finset.sup_le fun i _ => h i

/-- No word is ever longer than `M`. -/
theorem maxLe_prog (X : List Bool) {M : ℕ} (hX : 2 * X.length + 1 ≤ M) :
    MaxLe M prog (ofList [X] : Tape.Store 4) := by
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · exact maxLen_le fun i => by fin_cases i <;> simp [ofList]; omega
  · exact maxLen_le fun i => by fin_cases i <;> simp [ofList, run_prim, Prim.apply] <;> omega
  · show MaxLe M main (run pre (ofList [X]))
    rw [run_pre]
    intro j hj
    have hj' : j < X.length := by simpa [ofList] using hj
    rw [iter X j hj'.le, List.drop_eq_getElem_cons hj']
    refine ⟨maxLen_le fun i => ?_, ?_, ?_, ?_⟩
    · fin_cases i <;> simp [ofList, length_fr] <;> omega
    · exact maxLen_le fun i => by
        fin_cases i <;> simp [ofList, length_fr, Tape.tailAt] <;> omega
    · exact maxLen_le fun i => by
        fin_cases i <;> simp [ofList, length_fr, Tape.tailAt, run_prim, Prim.apply] <;> omega
    · exact maxLen_le fun i => by
        fin_cases i <;> simp [ofList, length_fr, Tape.tailAt, run_prim, Prim.apply] <;> omega
  · show MaxLe M post (run main (run pre (ofList [X])))
    rw [run_pre, run_main]
    refine ⟨?_, ?_, ?_, ?_⟩
    all_goals
      refine maxLen_le fun i => ?_
      fin_cases i <;> simp [ofList, length_fr, run_prim, Prim.apply] <;> omega

/-- The time with every sweep charged `M`. -/
theorem cnt_prog (X : List Bool) (M : ℕ) :
    cnt M (.seq pre main) (ofList [X] : Tape.Store 4) =
      4 * M + 7 + (if X = [] then 1 else X.length * (8 * M + 17)) ∧
    cnt M prog (ofList [X] : Tape.Store 4) =
      cnt M (.seq pre main) (ofList [X] : Tape.Store 4) + (8 * M + 14) := by
  have hm : cnt M main (ofList [X, X, X, []] : Tape.Store 4) =
      1 + if X = [] then 1 else X.length * (2 * M + 4 + (6 * M + 13)) := by
    rw [main, cnt_loop_const M 1 body _ (R := 6 * M + 13) fun j _ => by
      simp only [body, cnt, Prim.pad]; ring]
    simp [ofList]
  have e1 : cnt M (.seq pre main) (ofList [X] : Tape.Store 4) =
      4 * M + 7 + (if X = [] then 1 else X.length * (8 * M + 17)) := by
    simp only [cnt]
    rw [show run pre (ofList [X]) = _ from run_pre X, hm]
    simp only [pre, cnt, Prim.pad]
    split_ifs <;> ring
  refine ⟨e1, ?_⟩
  simp only [prog, cnt]
  simp only [post, cnt, Prim.pad]
  ring

theorem canon_view (n : ℕ) :
    (fun j => canon Frame 5 [n] (e j)) =
      (ofList [(List.replicate n 0).flatMap (Component.bitsBE 1)] : Tape.Store 4) := by
  rw [show (fun j => canon Frame 5 [n] (e j)) = fun j => Frame.inputStore 5 [n]
    (Frame.zeroInputs [n]) (e j) from rfl, view_eq]
  simp [Component.zeroInputs, Frame, pt, Component.env, Size.eval]

theorem steps_bounds (n : ℕ) :
    n * n ≤ exactTime prog (fun j => canon Frame 5 [n] (e j)) ∧
      exactTime prog (fun j => canon Frame 5 [n] (e j)) ≤ 16 * (n * n) + 50 * n + 40 := by
  rw [canon_view]
  set X := (List.replicate n 0).flatMap (Component.bitsBE 1)
  have hX : X.length = n := by simp [X, List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  constructor
  · have hg := maxGe_of_preserves (c := 0) (.seq pre main) rfl (preserves_of_preservesB rfl)
      (ofList [X] : Tape.Store 4)
    have h1 := cnt_le_exactTime _ _ hg
    have e : (ofList [X] : Tape.Store 4) 0 = X := rfl
    rw [e, hX, (cnt_prog X n).1] at h1
    have h2 : exactTime (.seq pre main) (ofList [X] : Tape.Store 4) ≤
        exactTime prog (ofList [X]) := by
      simp only [prog, exactTime_seq]; omega
    split_ifs at h1 with hx
    · rw [hx] at hX; subst hX; simp
    · nlinarith
  · have h1 := exactTime_le_cnt _ _ (maxLe_prog X (M := 2 * n + 1) (by omega))
    rw [(cnt_prog X _).2, (cnt_prog X _).1, hX] at h1
    split_ifs at h1 <;> nlinarith

end FramePayloadTM

/-- **`Frame` on column primitives**, `Θ(n²)` steps, on the tapes after the parameter tape. -/
def Frame.payloadTM : Impl Frame where
  label := "tm"
  cost := .mul "n" "n"
  steps ps := exactTime FramePayloadTM.prog (fun j => canon Frame 5 ps (FramePayloadTM.e j))
  size := 6 * FramePayloadTM.prog.size * 3 ^ 5 * ComponentMachine.entryBits 5 FramePayloadTM.prog.size
  shaped := Frame.shaped
  machine := ⟨_, FramePayloadTM.implements, by decide, by rw [descLen_toComponent, card_state]⟩
  tight := ⟨100, by norm_num, fun ps hps => by
    match ps, hps with
    | [n], _ =>
      have h := FramePayloadTM.steps_bounds n
      have e1 : Frame.env [n] "n" = n := rfl
      simp only [Size.eval, e1]
      have := Nat.le_mul_self n
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops
