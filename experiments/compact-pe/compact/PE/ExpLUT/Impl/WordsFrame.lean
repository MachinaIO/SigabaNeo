import PE.ExpLUT.RunStepShape
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# Framing words

`Frame.tm` uses the linear three-tape `PairWriter` below. The original column
program and its lemmas remain available in `FrameTM`.

## Reference column program

The machine runs on the tapes after the parameter tape only (`implements_extend`): `0` the input
`x` (the output tape), `1` a loop counter, `2` a reader, `3` the output under construction. It
copies `x` to the counter and the reader, then for each bit appends `1` and the first bit of the
reader to the output and drops that bit, appends the closing `0`, moves the output to tape `0` and
clears the rest. The input `x` stays on tape `0` through the loop, so every one of the `n` rounds
sweeps `Θ(n)` cells: `Θ(n²)` steps. The parameter tape is never touched.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace FrameTM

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

end FrameTM

/-!
A fixed two-bit substitution with a one-bit terminator on three tapes.
Tape 1 is both source and destination. The scan saves the input on tape 2
and uses the parameter tape as a unary counter. Consuming that counter
moves the output head to cell 2n. The return pass emits pairs backwards
and clears the saved word. All three heads return to the origin.
-/
namespace PairWriter
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.ComponentMachines

abbrev Word := List Bool
abbrev Cells := ℤ → Option Bool

structure Code where
  first : Bool → Bool
  second : Bool → Bool
  last : Bool

def encode (C : Code) (w : Word) : Word :=
  w.flatMap (fun b => [C.first b, C.second b]) ++ [C.last]

inductive Phase where
  | scan | skip | second | first
  deriving DecidableEq

instance : Fintype Phase :=
  ⟨{.scan, .skip, .second, .first}, by intro q; cases q <;> simp⟩

abbrev Cmd := Option (Option Bool) × SignType
abbrev Act := Action 3 Bool Phase
abbrev Config := Cfg 3 Bool Phase []

def act (q : Option Phase) (a b c : Cmd) : Act :=
  ⟨.zero, fun k => if k = 0 then a else if k = 1 then b else c, none, q⟩

def delta (C : Code) : Phase → (Fin 3 → Option Bool) → Act
  | .scan, w => match w 1 with
    | some b => act (some .scan) (some (some b), .pos) (none, .pos) (some (some b), .pos)
    | none => act (some .skip) (none, .neg) (none, .zero) (none, .zero)
  | .skip, w => match w 0 with
    | some _ => act (some .skip) (some none, .neg) (none, .pos) (none, .zero)
    | none => act (some .second) (none, .pos) (some (some C.last), .neg) (none, .neg)
  | .second, w => match w 2 with
    | some b => act (some .first) (none, .zero) (some (some (C.second b)), .neg) (none, .zero)
    | none => act none (none, .zero) (none, .pos) (none, .pos)
  | .first, w => act (some .second) (none, .zero)
      (some (some (C.first ((w 2).getD false))), .neg) (some none, .neg)

variable (C : Code)

def tm : MultiTapeTM 3 Bool Phase where
  q₀ := .scan
  Tr := fun q _ w a => a = delta C q w
  deterministic := fun _ _ _ => ⟨_, rfl, fun _ h => h⟩

noncomputable abbrev step : Config → Config := MultiTapeTM.step (tm := tm C)

theorem step_eq (c : Config) (q : Phase) (h : c.state = some q) :
    step C c = (delta C q c.workTapeSymbols).apply c := by
  have hs : (tm C).Step c (step C c) := by
    unfold step MultiTapeTM.step
    generalize_proofs e
    exact (Exists.choose_spec e).1
  rw [MultiTapeNTM.Step, h] at hs
  obtain ⟨a, ha, he⟩ := hs
  change a = delta C q c.workTapeSymbols at ha
  rwa [ha] at he

def cfg (q : Option Phase) (p : Word) (s : Cells) (d : Word) (i j l : ℤ) : Config :=
  ⟨q, 1, fun k => if k = 0 then tapeOfList p else if k = 1 then s else tapeOfList d,
    fun k => if k = 0 then i else if k = 1 then j else l, []⟩

def write (x : Cells) (i : ℤ) : Option (Option Bool) → Cells
  | none => x
  | some b => Function.update x i b

theorem transition {p d p' d' : Word} {s s' : Cells} {q : Phase} {q' : Option Phase}
    {i j l i' j' l' : ℤ} {a b c : Cmd}
    (cmd : delta C q (cfg (some q) p s d i j l).workTapeSymbols = act q' a b c)
    (hp : write (tapeOfList p) i a.1 = tapeOfList p')
    (hs : write s j b.1 = s') (hd : write (tapeOfList d) l c.1 = tapeOfList d')
    (hi : i + (a.2 : ℤ) = i') (hj : j + (b.2 : ℤ) = j') (hl : l + (c.2 : ℤ) = l') :
    step C (cfg (some q) p s d i j l) = cfg q' p' s' d' i' j' l' := by
  rw [step_eq _ _ q rfl, cmd]
  refine Cfg.ext rfl rfl ?_ ?_ rfl
  · funext k
    fin_cases k
    · rcases a with ⟨_ | v, _⟩ <;> exact hp
    · rcases b with ⟨_ | v, _⟩ <;> exact hs
    · rcases c with ⟨_ | v, _⟩ <;> exact hd
  · funext k
    fin_cases k
    · exact hi
    · exact hj
    · exact hl

theorem readNext (x r : Word) (b : Bool) :
    tapeOfList (x ++ b :: r) (x.length : ℤ) = some b := by
  change (x ++ b :: r)[x.length]? = _
  rw [List.getElem?_append_right le_rfl, Nat.sub_self]
  rfl

/-- Replace the next cell, extending the tape when the unread suffix is empty. -/
theorem writeNext (x r : Word) (b : Bool) :
    Function.update (tapeOfList (x ++ r)) (x.length : ℤ) (some b) =
      tapeOfList ((x ++ [b]) ++ r.tail) := by
  funext i
  rw [List.append_assoc, List.singleton_append]
  cases i with
  | negSucc n => rw [Function.update_of_ne (by omega)]; rfl
  | ofNat n =>
    change Function.update (tapeOfList (x ++ r)) (x.length : ℤ) (some b) (n : ℤ) = _
    by_cases h : n = x.length
    · subst n
      rw [Function.update_self]
      exact (readNext x _ b).symm
    rw [Function.update_of_ne (by omega)]
    change (x ++ r)[n]? = (x ++ b :: r.tail)[n]?
    by_cases hl : n < x.length
    · rw [List.getElem?_append_left hl, List.getElem?_append_left hl]
    rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega),
      show n - x.length = n - x.length - 1 + 1 by omega, List.getElem?_cons_succ]
    cases r <;> simp

theorem writeLast (x : Word) (b : Bool) :
    Function.update (tapeOfList x) (x.length : ℤ) (some b) = tapeOfList (x ++ [b]) := by
  simpa using writeNext x [] b

theorem clearLast (x : Word) (b : Bool) :
    Function.update (tapeOfList (x ++ [b])) (x.length : ℤ) none = tapeOfList x := by
  rw [← writeLast, Function.update_idem]
  have h : tapeOfList x (x.length : ℤ) = none := List.getElem?_length x
  rw [← h, Function.update_eq_self]

/-- Keep the old contents below i and install the indicated suffix starting at i. -/
def fill (s : Cells) (i : ℤ) (w : Word) : Cells :=
  fun j => if j < i then s j else w[(j - i).toNat]?

theorem fill_cons (s : Cells) (i : ℤ) (b : Bool) (w : Word) :
    Function.update (fill s (i+1) w) i (some b) = fill s i (b :: w) := by
  funext j
  by_cases h : j = i
  · subst j; simp [fill]
  rw [Function.update_of_ne h]
  by_cases ht : j < i
  · simp [fill, ht, show j < i+1 by omega]
  simp only [fill, ite_eq_right ht, ite_eq_right (show ¬ j < i+1 by omega),
    show (j - i).toNat = (j - (i+1)).toNat + 1 by omega, List.getElem?_cons_succ]

theorem fill_nil (s : Word) (i : ℤ) (h : (s.length : ℤ) ≤ i) :
    fill (tapeOfList s) i [] = tapeOfList s := by
  funext j
  by_cases hj : j < i
  · simp [fill, hj]
  cases j with
  | negSucc n => omega
  | ofNat n =>
    simp only [fill, ite_eq_right hj, List.getElem?_nil]
    change ¬ (n : ℤ) < i at hj
    exact (List.getElem?_eq_none (by omega : s.length ≤ n)).symm

theorem fill_zero (s w : Word) : fill (tapeOfList s) 0 w = tapeOfList w := by
  funext j
  cases j with
  | negSucc n => simp [fill]
  | ofNat n => simp [fill]

section
variable (q : Option Phase) (p : Word) (s : Cells) (d : Word) (i j l : ℤ)

theorem sym0 : (cfg q p s d i j l).workTapeSymbols 0 = tapeOfList p i := rfl
theorem sym1 : (cfg q p s d i j l).workTapeSymbols 1 = s j := rfl
theorem sym2 : (cfg q p s d i j l).workTapeSymbols 2 = tapeOfList d l := rfl
end

theorem scan (x r p : Word) (hp : p.length ≤ r.length) :
    (step C)^[r.length] (cfg (some .scan) (x ++ p) (tapeOfList (x ++ r)) x
      x.length x.length x.length) =
    cfg (some .scan) (x ++ r) (tapeOfList (x ++ r)) (x ++ r)
      (x ++ r).length (x ++ r).length (x ++ r).length := by
  induction r generalizing x p with
  | nil =>
    have h : p = [] := List.eq_nil_of_length_eq_zero (by simpa using hp)
    simp [h]
  | cons b r ih =>
    have e : step C (cfg (some .scan) (x ++ p) (tapeOfList (x ++ b :: r)) x
        x.length x.length x.length) =
        cfg (some .scan) ((x ++ [b]) ++ p.tail) (tapeOfList ((x ++ [b]) ++ r)) (x ++ [b])
          (x ++ [b]).length (x ++ [b]).length (x ++ [b]).length := by
      refine transition C (a := (some (some b), .pos)) (b := (none, .pos))
        (c := (some (some b), .pos)) ?_ (writeNext x p b) ?_ (writeLast x b) ?_ ?_ ?_
      · simp only [delta, sym1, readNext]
      · simp [write]
      all_goals change (x.length : ℤ) + 1 = _; simp
    rw [List.length_cons, Function.iterate_succ_apply, e, ih _ _ (by simp at hp ⊢; omega)]
    simp

theorem startSkip (w : Word) :
    step C (cfg (some .scan) w (tapeOfList w) w w.length w.length w.length) =
      cfg (some .skip) w (tapeOfList w) w ((w.length : ℤ)-1) w.length w.length := by
  refine transition C (a := (none, .neg)) (b := (none, .zero)) (c := (none, .zero))
    ?_ rfl rfl rfl ?_ rfl rfl
  · have h : tapeOfList w (w.length : ℤ) = none := List.getElem?_length w
    simp only [delta, sym1, h]
  · change (w.length : ℤ) + (-1) = _
    omega

/-- Consume the counter while seeking right, independently of the output tape. -/
theorem seek (w p : Word) (s : Cells) (j : ℤ) :
    (step C)^[p.length] (cfg (some .skip) p s w ((p.length : ℤ)-1) j w.length) =
      cfg (some .skip) [] s w (-1) (j + p.length) w.length := by
  induction p using List.reverseRecOn generalizing j with
  | nil => simp
  | append_singleton p b ih =>
    have e : step C (cfg (some .skip) (p ++ [b]) s w p.length j w.length) =
        cfg (some .skip) p s w ((p.length : ℤ)-1) (j+1) w.length := by
      refine transition C (a := (some none, .neg)) (b := (none, .pos)) (c := (none, .zero))
        ?_ (clearLast p b) rfl rfl ?_ rfl rfl
      · simp only [delta, sym0, readNext p [] b]
      · change (p.length : ℤ) + (-1) = _
        omega
    rw [show (p ++ [b]).length = p.length + 1 by simp,
      show ((p.length + 1 : ℕ) : ℤ) - 1 = (p.length : ℤ) by omega,
      Function.iterate_succ_apply, e, ih]
    congr 1
    omega

theorem close (w : Word) :
    step C (cfg (some .skip) [] (tapeOfList w) w (-1)
      ((w.length : ℤ) + w.length) w.length) =
    cfg (some .second) [] (fill (tapeOfList w) (2 * w.length) [C.last]) w
      0 (2 * w.length - 1) ((w.length : ℤ)-1) := by
  refine transition C (a := (none, .pos)) (b := (some (some C.last), .neg))
    (c := (none, .neg)) rfl rfl ?_ rfl rfl ?_ ?_
  · change Function.update (tapeOfList w) _ (some C.last) = _
    rw [← fill_cons, fill_nil _ _ (by omega), two_mul]
  · change (w.length : ℤ) + w.length + (-1) = _
    omega
  · change (w.length : ℤ) + (-1) = _
    omega

/-- The output head is just to the left of the completed suffix. -/
def returning (s : Cells) (x y : Word) :=
  cfg (some .second) [] (fill s (2 * x.length) y) x 0
    (2 * x.length - 1) ((x.length : ℤ) - 1)

theorem emit (s : Cells) (x y : Word) (b : Bool) :
    step C (step C (returning s (x ++ [b]) y)) =
    returning s x (C.first b :: C.second b :: y) := by
  let j : ℤ := 2 * x.length
  have e : step C (cfg (some .second) [] (fill s (j+1+1) y) (x ++ [b]) 0 (j+1) x.length) =
      cfg (some .first) [] (fill s (j+1) (C.second b :: y)) (x ++ [b]) 0 j x.length := by
    refine transition C (a := (none, .zero)) (b := (some (some (C.second b)), .neg))
      (c := (none, .zero)) ?_ rfl (fill_cons _ _ _ _) rfl rfl ?_ rfl
    · simp only [delta, sym2, readNext x [] b]
    · change j + 1 + (-1) = _
      omega
  unfold returning
  have h : ((x ++ [b]).length : ℤ) = (x.length : ℤ)+1 := by simp
  rw [h, show 2 * ((x.length : ℤ)+1) = j+1+1 by unfold j; omega,
    show j+1+1-1 = j+1 by omega, show (x.length : ℤ)+1-1 = x.length by omega, e]
  refine transition C (a := (none, .zero)) (b := (some (some (C.first b)), .neg))
    (c := (some none, .neg)) ?_ rfl (fill_cons _ _ _ _) (clearLast x b) rfl ?_ ?_
  · simp only [delta, sym2, readNext x [] b, Option.getD_some]
  · change j + (-1) = j - 1
    omega
  · change (x.length : ℤ) + (-1) = _
    omega

theorem expand (s : Cells) (x r : Word) :
    (step C)^[2*r.length] (returning s (x ++ r) [C.last]) =
      returning s x (encode C r) := by
  induction r generalizing x with
  | nil => simp [encode]
  | cons b r ih =>
    rw [List.length_cons, show 2 * (r.length+1) = 2 + 2*r.length by omega,
      Function.iterate_add_apply, show x ++ b :: r = (x ++ [b]) ++ r by simp, ih]
    exact emit C s x (encode C r) b

theorem stop (s w : Word) :
    step C (returning (tapeOfList s) [] w) = cfg none [] (tapeOfList w) [] 0 0 0 := by
  simp only [returning, List.length_nil, Nat.cast_zero, mul_zero, fill_zero, zero_sub]
  exact transition C (a := (none, .zero)) (b := (none, .pos)) (c := (none, .pos))
    rfl rfl rfl rfl rfl rfl rfl

theorem halted_fixed (c : Config) (hc : c.Halted) : step C c = c := by
  have hs : (tm C).Step c (step C c) := by
    unfold step MultiTapeTM.step
    generalize_proofs e
    exact (Exists.choose_spec e).1
  change c.state = none at hc
  rw [MultiTapeNTM.Step, hc] at hs
  exact hs

/-- Exact for every input, including the empty word. The counter can start with
any contents that fit in the scan, in particular the binary length parameter. -/
theorem run_exact (p w : Word) (hp : p.length ≤ w.length) :
    DetRun (tm C) (ofList [p,w]) (4*w.length+3) (ofList [[],encode C w]) := by
  have ini : wordsCfg [] (some (tm C).q₀) (ofList [p,w]) [] =
      cfg (some .scan) p (tapeOfList w) [] 0 0 0 := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  have fin : cfg none [] (tapeOfList (encode C w)) [] 0 0 0 =
      wordsCfg [] none (ofList [[],encode C w]) [] := by
    refine Cfg.ext rfl rfl ?_ ?_ rfl <;> funext i <;> fin_cases i <;> rfl
  unfold DetRun
  rw [ini, ← fin]
  have e : (step C)^[4*w.length+2] (cfg (some .scan) p (tapeOfList w) [] 0 0 0) =
      returning (tapeOfList w) [] (encode C w) := by
    have h := scan C [] w p hp
    simp only [List.nil_append, List.length_nil, Nat.cast_zero] at h
    rw [show 4*w.length+2 = 2*w.length + (w.length + (w.length+1) + 1) by omega,
      Function.iterate_add_apply, Function.iterate_succ_apply', Function.iterate_add_apply,
      Function.iterate_succ_apply', h, startSkip, seek, close]
    exact expand C (tapeOfList w) [] w
  have f : (step C)^[4*w.length+3] (cfg (some .scan) p (tapeOfList w) [] 0 0 0) =
      cfg none [] (tapeOfList (encode C w)) [] 0 0 0 := by
    rw [Function.iterate_succ_apply', e, stop]
  refine ⟨⟨?_, fun i hi h => ?_⟩, f⟩
  · unfold MultiTapeTM.runFrom
    rw [f]
    rfl
  · unfold MultiTapeTM.runFrom at h
    have fixed := Function.iterate_fixed (halted_fixed C _ h) (4*w.length+2-i)
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel (by omega), e] at fixed
    rw [← fixed] at h
    cases h

def frame : Code := ⟨fun _ => true, id, false⟩

theorem encode_frame (w : Word) : encode frame w = frameBits w := rfl

def steps (ps : List ℕ) : ℕ := 4 * par ps 0 + 3

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic (tm frame) : PM 3 _)).Implements Frame steps := by
  refine implements_det (tm frame) Frame steps (fun _ => rfl) fun ps xs ha => ?_
  obtain ⟨n,x,rfl,rfl,hl,hb⟩ := FrameTM.admissible ha
  have ini : Frame.inputStore 3 [n] [x] =
      ofList [Component.bitsBE (Nat.size n) n, natsToBits x] := by
    funext i
    fin_cases i <;> simp [Component.inputStore, Component.words, Frame, pt, Size.eval, Ops.flatMap_bitsBE_one hb]
  rw [ini]
  have hr := run_exact frame (Component.bitsBE (Nat.size n) n) (natsToBits x)
    (by rw [Component.length_bitsBE, Ops.length_natsToBits, hl]; exact Nat.size_le_self n)
  rw [Ops.length_natsToBits, hl, encode_frame] at hr
  refine ⟨_, hr, fun i hi => ?_⟩
  have e : Frame.meaning [n] [x] [] = [bitsToNats (frameBits (natsToBits (fit n x)))] := rfl
  rw [e, Ops.fit_of_length hl]
  fin_cases i
  · exact absurd hi (by simp)
  · simp [Component.outputStore, Component.words, Frame, pt, Size.eval, Ops.flatMap_bitsToNats]
  · simp [Component.outputStore, Component.words, Frame, pt]

end PairWriter

/-- Linear-time framing on three tapes, in exactly 4n + 3 steps. -/
def Frame.tm : Impl Frame where
  label := "tm"
  cost := "n"
  steps := PairWriter.steps
  size := 6 * Fintype.card PairWriter.Phase * 3 ^ 3 *
    ComponentMachine.entryBits 3 (Fintype.card PairWriter.Phase)
  shaped := Frame.shaped
  machine := ⟨_, PairWriter.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := by
    refine ⟨4, by decide, fun ps hp => ?_⟩
    match ps, hp with
    | [n], _ =>
      change 4*n+3 ≤ 4*(n+1) ∧ n ≤ 4*(4*n+3)
      omega

end AdvancedCryptography.ExpLUT.Arch
