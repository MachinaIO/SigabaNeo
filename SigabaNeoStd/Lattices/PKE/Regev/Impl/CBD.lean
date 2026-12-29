import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# `CBD` on column primitives

On fourteen tapes (`0` `n`, `1` `w`, `2` `η`, then scratch) the machine of `CBD⟨n, w, η⟩` is
`pre`, the coin machine, then `post`:

* `pre` writes `1^n`, `1^w`, `1^η` from the binary parameters (`unaryB`), the coin template
  `1^(2 η n)`, the zero word `0^(n w)` and the word `1` of `w` bits.
* The coin machine draws the `2 η n` coins.
* `post` runs one round per sample: a `w`-bit accumulator starts at `0`, each of the first `η`
  coins adds `1` (`carry addBit`, or `carry keepOp` for a coin `0`: the same skeleton), each of
  the next `η` coins subtracts `1` (`carry subBit`), all modulo `2^w`; the accumulator is then
  shifted into the output word, which keeps its `n w` bits (`push`). Every branch on a coin
  chooses between primitives with the same skeleton, so the time does not depend on the coins
  (`obp_post`).

For `n = 0` both programs do nothing but clear the parameters. Every primitive sweeps all the
tapes; after the coins every word is at most `μ = max (2 η n, n w, n, w, η)` long and the words of
these lengths stay on their tapes, so every primitive takes exactly `2 μ + 3` steps
(`time_post`). The time is `Θ((n η + n w + n)(n η + n w + n + w + η) + log n + log w + log η)`.

`implements_coins₀` is `implements_coins` for a Component without inputs: `pre` starts from the same
store on every admissible input, so only `post` needs public tapes.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace CBDTM

/-! ### Loops indexed by their rounds -/

section Loops

variable {k : ℕ} (i : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (w₀ : List Bool)

theorem iterL (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) :
    ∀ j ≤ w₀.length, (roundStep i body)^[j] (Function.update (G 0) i w₀) =
      Function.update (G j) i (w₀.drop j) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, Tape.tailAt,
      Function.update_self, Function.update_idem, List.tail_drop]
    exact hstep j _ (by omega)

theorem runL (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) :
    run (.loop i body) (Function.update (G 0) i w₀) = Function.update (G w₀.length) i [] := by
  rw [run_loop_roundStep, Function.update_self, iterL i body G w₀ hstep _ le_rfl,
    List.drop_length]

theorem timeL_le (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) (M R : ℕ)
    (hb : ∀ j v, j < w₀.length → v.length ≤ w₀.length →
      maxLen (Function.update (G j) i v) ≤ M ∧ exactTime body (Function.update (G j) i v) ≤ R) :
    exactTime (.loop i body) (Function.update (G 0) i w₀) ≤ 2 + w₀.length * (2 * M + 4 + R) := by
  rw [exactTime_loop, Function.update_self]
  split_ifs with h
  · omega
  · have : ∑ j ∈ Finset.range w₀.length,
        ((2 * maxLen ((roundStep i body)^[j] (Function.update (G 0) i w₀)) + 3 +
          exactTime body (tailAt i ((roundStep i body)^[j] (Function.update (G 0) i w₀)))) + 1)
        ≤ ∑ j ∈ Finset.range w₀.length, (2 * M + 4 + R) := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [iterL i body G w₀ hstep j hj.le, Tape.tailAt, Function.update_self,
        Function.update_idem]
      have h1 := (hb j (w₀.drop j) hj (by simp)).1
      have h2 := (hb j (w₀.drop j).tail hj (by simp)).2
      omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

theorem timeL_ge (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) (m R : ℕ)
    (hb : ∀ j v, j < w₀.length → v.length ≤ w₀.length →
      m ≤ maxLen (Function.update (G j) i v) ∧ R ≤ exactTime body (Function.update (G j) i v)) :
    w₀.length * (2 * m + 4 + R) ≤ exactTime (.loop i body) (Function.update (G 0) i w₀) := by
  rw [exactTime_loop, Function.update_self]
  split_ifs with h
  · simp [h]
  · have : ∑ j ∈ Finset.range w₀.length, (2 * m + 4 + R) ≤ ∑ j ∈ Finset.range w₀.length,
        ((2 * maxLen ((roundStep i body)^[j] (Function.update (G 0) i w₀)) + 3 +
          exactTime body (tailAt i ((roundStep i body)^[j] (Function.update (G 0) i w₀)))) + 1)
        := by
      refine Finset.sum_le_sum fun j hj => ?_
      have hj := Finset.mem_range.mp hj
      rw [iterL i body G w₀ hstep j hj.le, Tape.tailAt, Function.update_self,
        Function.update_idem]
      have h1 := (hb j (w₀.drop j) hj (by simp)).1
      have h2 := (hb j (w₀.drop j).tail hj (by simp)).2
      omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

theorem timeL_eq (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) (M R : ℕ)
    (hb : ∀ j v, j < w₀.length → v.length ≤ w₀.length →
      maxLen (Function.update (G j) i v) = M ∧ exactTime body (Function.update (G j) i v) = R) :
    exactTime (.loop i body) (Function.update (G 0) i w₀) =
      1 + if w₀ = [] then 1 else w₀.length * (2 * M + 4 + R) := by
  rw [exactTime_loop, Function.update_self]
  split_ifs with h
  · rfl
  · rw [Finset.sum_congr rfl fun j hj => by
      have hj := Finset.mem_range.mp hj
      rw [iterL i body G w₀ hstep j hj.le, Tape.tailAt, Function.update_self,
        Function.update_idem, (hb j (w₀.drop j) hj (by simp)).1,
        (hb j (w₀.drop j).tail hj (by simp)).2]]
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring

end Loops

/-! ### The program

Tapes: `0` `n`, then the output; `1` `w`; `2` `η`; `3` `1^n`; `4` `1^w`; `5` `1^η`; `6` scratch,
then the accumulator; `7` scratch, then the current coin; `8` scratch, then the sample counter;
`9` the coin template `1^(2 η n)`; `10` the coins; `11` `0^(n w)`; `12` the word `1` of `w` bits;
`13` the inner counters. -/

/-- `n`, `w`, `η` in unary. -/
def unaries : Prog 14 :=
  .seq (unaryB 0 6 7 3 8) (.seq (unaryB 1 6 7 4 8) (unaryB 2 6 7 5 8))

/-- One round of the templates: `2 η` cells of the coin template, `w` zeros. -/
def tmplBody : Prog 14 :=
  .seq (.prim (.copy 13 5)) (.seq (.loop 13 (.seq (.prim (.snoc 9 true)) (.prim (.snoc 9 true))))
    (.seq (.prim (.copy 13 4)) (.loop 13 (.prim (.snoc 11 false)))))

/-- The coin template `1^(2 η n)` and the zero word `0^(n w)`. -/
def tmpl : Prog 14 := .seq (.prim (.copy 8 3)) (.loop 8 tmplBody)

/-- The word `1` of `w` bits. -/
def mkOne : Prog 14 := .seq (.prim (.copy 12 4)) (.seq (setZero 12) (sin true 12))

/-- Clear the parameter tapes. -/
def clearPar : Prog 14 := .seq (.prim (.clear 0)) (.seq (.prim (.clear 1)) (.prim (.clear 2)))

def preMain : Prog 14 := .seq unaries (.seq clearPar (.seq tmpl mkOne))

/-- Before the coins: nothing to do when `n = 0`. -/
def pre : Prog 14 := .ifBlank 0 (.seq (.prim (.clear 1)) (.prim (.clear 2))) preMain

/-- One coin: add (`f = addBit`) or subtract (`f = subBit`) it. -/
def coinBody (f : DigitOp) : Prog 14 :=
  .seq (.prim (.pop 10 7)) (.seq (.ifBit 7 (.prim (.carry f 6 12)) (.prim (.carry keepOp 6 12)))
    (.prim (.clear 7)))

/-- Shift the first bit of the accumulator into the output. -/
def shiftBody : Prog 14 := .seq (.prim (.pop 6 7)) (.seq (push 0 7) (.prim (.clear 7)))

/-- One sample. -/
def sampleBody : Prog 14 :=
  .seq (.prim (.copy 6 4)) (.seq (setZero 6) (.seq (.prim (.copy 13 5))
    (.seq (.loop 13 (coinBody addBit)) (.seq (.prim (.copy 13 5))
    (.seq (.loop 13 (coinBody subBit)) (.seq (.prim (.copy 13 4)) (.loop 13 shiftBody)))))))

def cleanup : Prog 14 :=
  .seq (.prim (.clear 3)) (.seq (.prim (.clear 4)) (.seq (.prim (.clear 5)) (.seq (.prim (.clear 9))
    (.seq (.prim (.clear 10)) (.seq (.prim (.clear 11)) (.prim (.clear 12)))))))

def postMain : Prog 14 :=
  .seq (.prim (.copy 0 11)) (.seq (.prim (.copy 8 3)) (.seq (.loop 8 sampleBody) cleanup))

/-- After the coins. -/
def post : Prog 14 := .ifBlank 3 (.prim (.clear 0)) postMain

theorem wf_pre : pre.WF := wf_of_wfB (by decide)
theorem wf_post : post.WF := wf_of_wfB (by decide)
theorem coinFree_pre : pre.CoinFree := rfl
theorem coinFree_post : post.CoinFree := rfl

theorem runL' {k : ℕ} (i : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (w₀ : List Bool)
    (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v)
    (s : Tape.Store k) (hs : s = Function.update (G 0) i w₀) :
    run (.loop i body) s = Function.update (G w₀.length) i [] := by
  rw [hs]; exact runL i body G w₀ hstep

theorem timeL_le' {k : ℕ} (i : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (w₀ : List Bool)
    (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) (M R : ℕ)
    (hb : ∀ j v, j < w₀.length → v.length ≤ w₀.length →
      maxLen (Function.update (G j) i v) ≤ M ∧ exactTime body (Function.update (G j) i v) ≤ R)
    (s : Tape.Store k) (hs : s = Function.update (G 0) i w₀) :
    exactTime (.loop i body) s ≤ 2 + w₀.length * (2 * M + 4 + R) := by
  rw [hs]; exact timeL_le i body G w₀ hstep M R hb

@[simp] theorem upd14 (l : List (List Bool)) (j : Fin 14) (v : List Bool) (h : j.val < l.length) :
    Function.update (ofList l : Tape.Store 14) j v = ofList (l.set j.val v) :=
  update_ofList l j v h

/-! ### Before the coins -/

/-- `unaryB` from tape `src` to tape `dst` through the scratch tapes `6 7 8`. -/
theorem run_unaryB' (src dst : Fin 14) (h1 : src ≠ 6) (h2 : src ≠ 7) (h3 : src ≠ dst)
    (h4 : src ≠ 8) (h6 : (6 : Fin 14) ≠ dst) (h8 : (7 : Fin 14) ≠ dst) (h10 : dst ≠ 8)
    (l : List (List Bool)) (hl : l.length = 14) (hd : l.getD dst.val [] = [])
    (h6' : l.getD 6 [] = []) (h7' : l.getD 7 [] = []) (h8' : l.getD 8 [] = []) :
    run (unaryB src 6 7 dst 8) (ofList l : Tape.Store 14) =
      ofList (l.set dst.val (List.replicate (bitsVal (l.getD src.val [])) true)) := by
  rw [run_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 _ h6' h7' hd h8',
    update_ofList _ _ _ (by omega)]
  rfl

theorem run_unaries (a b c : List Bool) :
    run unaries (ofList [a, b, c, [], [], [], [], [], [], [], [], [], [], []] : Tape.Store 14) =
      ofList [a, b, c, List.replicate (bitsVal a) true, List.replicate (bitsVal b) true,
        List.replicate (bitsVal c) true, [], [], [], [], [], [], [], []] := by
  simp only [unaries, run_seq]
  rw [run_unaryB' 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) _ rfl rfl rfl rfl rfl]
  rw [run_unaryB' 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) _ rfl rfl rfl rfl rfl]
  rw [run_unaryB' 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) _ rfl rfl rfl rfl rfl]
  rfl

/-- The stores of the template rounds. -/
def tmplG (n w η : ℕ) (j : ℕ) : Tape.Store 14 :=
  ofList [[], [], [], List.replicate n true, List.replicate w true, List.replicate η true, [], [],
    [], List.replicate (j * (η + η)) true, [], List.replicate (j * w) false, [], []]

/-- The stores of the rounds of the coin template. -/
def tG1 (n w η j : ℕ) (v : List Bool) (i : ℕ) : Tape.Store 14 :=
  ofList [[], [], [], List.replicate n true, List.replicate w true, List.replicate η true, [], [],
    v, List.replicate (j * (η + η) + (i + i)) true, [], List.replicate (j * w) false, [], []]

/-- The stores of the rounds of the zero word. -/
def tG2 (n w η j : ℕ) (v : List Bool) (i : ℕ) : Tape.Store 14 :=
  ofList [[], [], [], List.replicate n true, List.replicate w true, List.replicate η true, [], [],
    v, List.replicate (j * (η + η) + (η + η)) true, [], List.replicate (j * w + i) false, [], []]

/-- Two cells of the coin template. -/
def snoc2 : Prog 14 := .seq (.prim (.snoc 9 true)) (.prim (.snoc 9 true))

theorem tG1_step (n w η j : ℕ) (v : List Bool) (i : ℕ) (u : List Bool) :
    run snoc2 (Function.update (tG1 n w η j v i) 13 u) =
      Function.update (tG1 n w η j v (i + 1)) 13 u := by
  simp only [tG1]
  rw [show j * (η + η) + (i + 1 + (i + 1)) = j * (η + η) + (i + i) + 1 + 1 by ring]
  simp [snoc2, run_prim, Prim.apply, List.replicate_succ']

theorem tG2_step (n w η j : ℕ) (v : List Bool) (i : ℕ) (u : List Bool) :
    run (.prim (.snoc 11 false)) (Function.update (tG2 n w η j v i) 13 u) =
      Function.update (tG2 n w η j v (i + 1)) 13 u := by
  simp [tG2, run_prim, Prim.apply, List.replicate_succ', ← Nat.add_assoc]

theorem run_tmplBody (n w η j : ℕ) (v : List Bool) :
    run tmplBody (Function.update (tmplG n w η j) 8 v) =
      Function.update (tmplG n w η (j + 1)) 8 v := by
  simp only [tmplBody, run_seq, run_copy, tmplG]
  rw [show Prog.loop (13 : Fin 14) (.seq (.prim (.snoc 9 true)) (.prim (.snoc 9 true))) =
    .loop 13 snoc2 from rfl]
  rw [runL' 13 snoc2 (tG1 n w η j v) (List.replicate η true) (fun i u _ => tG1_step n w η j v i u)]
  · simp [tG1]
    rw [runL' 13 _ (tG2 n w η j v) (List.replicate w true) (fun i u _ => tG2_step n w η j v i u)]
    · simp [tG2, Nat.add_mul]
    · simp [tG2]
  · simp [tG1]

/-- The word `1` of `w` bits. -/
def one (w : ℕ) : List Bool := (List.replicate w false ++ [true]).tail

/-- The store after `pre`, for `n ≠ 0`. -/
def preOut (n w η : ℕ) : Tape.Store 14 :=
  ofList [[], [], [], List.replicate n true, List.replicate w true, List.replicate η true, [], [],
    [], List.replicate (n * (η + η)) true, [], List.replicate (n * w) false, one w, []]

theorem canon_eq (n w η : ℕ) :
    canon CBD 14 [n, w, η] = ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
      Component.bitsBE (Nat.size η) η, [], [], [], [], [], [], [], [], [], [], []] := by
  funext i
  fin_cases i <;> simp [canon, Component.inputStore, Component.zeroInputs, Component.words, CBD]

theorem run_pre {n : ℕ} (hn : n ≠ 0) (w η : ℕ) :
    run pre (canon CBD 14 [n, w, η]) = preOut n w η := by
  have hb : Component.bitsBE (Nat.size n) n ≠ [] := by
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    intro h
    have := congrArg List.length h
    simp at this
    omega
  rw [canon_eq, pre, run_ifBlank]
  simp only [ofList_apply, Fin.isValue, Fin.val_zero, List.getD_cons_zero, hb, ite_false, preMain,
    run_seq, run_unaries, bitsVal_bitsBE_size]
  simp only [clearPar, run_seq, run_clear]
  simp only [tmpl, run_seq, run_copy]
  simp
  rw [runL' 8 tmplBody (tmplG n w η) (List.replicate n true) (fun j v _ => run_tmplBody n w η j v)]
  · simp [tmplG, mkOne, run_prim, Prim.apply, preOut, one]
  · simp [tmplG]

theorem run_pre_zero (w η : ℕ) :
    run pre (canon CBD 14 [0, w, η]) = ofList [] := by
  have h0 : Component.bitsBE 0 0 = [] := rfl
  rw [canon_eq, pre, run_ifBlank]
  simp [h0, run_prim, Prim.apply]
  funext i
  fin_cases i <;> rfl

/-! ### Coins -/

/-- The accumulator after `i` coins of `r`, adding (`f = addBit`) or subtracting (`f = subBit`)
the word `o` for each coin `1`. -/
def accIter (f : DigitOp) (o r a : List Bool) : ℕ → List Bool
  | 0 => a
  | i + 1 => if hd (r.drop i) = true then (carryOp f (accIter f o r a i) o).2
      else accIter f o r a i

theorem length_accIter (f : DigitOp) (o r a : List Bool) :
    ∀ i, (accIter f o r a i).length = a.length
  | 0 => rfl
  | i + 1 => by
    simp only [accIter]
    split_ifs
    · rw [length_carryOp, length_accIter f o r a i]
    · exact length_accIter f o r a i

theorem hd_take_one (l : List Bool) : hd (l.take 1) = hd l := by cases l <;> rfl

/-- The stores of the coin rounds. -/
def coinG (f : DigitOp) (Out N W E v T Z o r a : List Bool) (i : ℕ) : Tape.Store 14 :=
  ofList [Out, [], [], N, W, E, accIter f o r a i, [], v, T, r.drop i, Z, o, []]

theorem run_coinBody (f : DigitOp) (Out N W E v T Z o r a : List Bool) (i : ℕ) (u : List Bool) :
    run (coinBody f) (Function.update (coinG f Out N W E v T Z o r a i) 13 u) =
      Function.update (coinG f Out N W E v T Z o r a (i + 1)) 13 u := by
  simp only [coinBody, coinG, run_seq, run_pop, run_ifBit]
  simp only [accIter]
  simp
  split_ifs <;> simp [run_prim, Prim.apply, carryOp_keepOp]

/-- The stores of the shift rounds. -/
def shiftG (Out N W E v T R Z o A : List Bool) (i : ℕ) : Tape.Store 14 :=
  ofList [(Out ++ A.take i).drop i, [], [], N, W, E, A.drop i, [], v, T, R, Z, o, []]

theorem shift_step {Out A : List Bool} {i : ℕ} (hi : i < A.length) :
    ((Out ++ A.take i).drop i ++ [hd (A.drop i)]).tail =
      (Out ++ A.take (i + 1)).drop (i + 1) := by
  have hX : i ≤ (Out ++ A.take i).length := by simp; omega
  rw [List.drop_eq_getElem_cons hi, hd_cons, List.take_add_one,
    List.getElem?_eq_getElem hi, Option.toList_some, ← List.append_assoc,
    List.drop_add_one_eq_tail_drop, List.drop_append_of_le_length hX]

theorem run_shiftBody (Out N W E v T R Z o A : List Bool) (i : ℕ) (hi : i < A.length)
    (u : List Bool) :
    run shiftBody (Function.update (shiftG Out N W E v T R Z o A i) 13 u) =
      Function.update (shiftG Out N W E v T R Z o A (i + 1)) 13 u := by
  simp only [shiftBody, shiftG, run_seq, run_pop, run_push, run_clear]
  simp [List.tail_drop]
  rw [shift_step hi]

/-! ### Values of the samples -/

theorem ones_take_succ (r : List Bool) (i : ℕ) :
    ones (r.take (i + 1)) = ones (r.take i) + (hd (r.drop i)).toNat := by
  by_cases h : i < r.length
  · rw [List.take_add_one, List.getElem?_eq_getElem h, Option.toList_some,
      List.drop_eq_getElem_cons h, hd_cons]
    cases r[i] <;> simp [ones]
  · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega),
      List.drop_of_length_le (by omega)]
    simp

theorem bitsVal_replicate_false : ∀ m, bitsVal (List.replicate m false) = 0
  | 0 => rfl
  | m + 1 => by simp [List.replicate_succ, bitsVal_replicate_false m]

theorem length_one (w : ℕ) : (one w).length = w := by simp [one]

theorem bitsVal_one : ∀ w, bitsVal (one w) = 1 % 2 ^ w
  | 0 => rfl
  | w + 1 => by
    rw [one, List.replicate_succ, List.cons_append, List.tail_cons, bitsVal_append_one,
      bitsVal_replicate_false, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    rfl

theorem val_add {w : ℕ} (r a : List Bool) (ha : a.length = w) : ∀ i,
    (bitsVal (accIter addBit (one w) r a i) : ℤ) = (bitsVal a + ones (r.take i)) % 2 ^ w
  | 0 => by
    have := bitsVal_lt a
    rw [ha] at this
    simp only [accIter, List.take_zero]
    simp only [ones, List.count_nil, Nat.cast_zero, add_zero]
    rw [Int.emod_eq_of_lt (by positivity) (by exact_mod_cast this)]
  | i + 1 => by
    have ih := val_add r a ha i
    have hl := length_accIter addBit (one w) r a i
    simp only [accIter, ones_take_succ]
    split_ifs with h
    · rw [bitsVal_add _ _ (by rw [hl, ha, length_one]), hl, ha, bitsVal_one, h]
      push_cast
      rw [ih, ← Int.add_emod]
      simp only [Bool.toNat_true, Nat.cast_one]
      ring_nf
    · simp only [Bool.not_eq_true] at h
      simp [h, ih]

theorem val_sub {w : ℕ} (r a : List Bool) (ha : a.length = w) (x : ℤ)
    (hx : (bitsVal a : ℤ) = x % 2 ^ w) : ∀ i,
    (bitsVal (accIter subBit (one w) r a i) : ℤ) = (x - ones (r.take i)) % 2 ^ w
  | 0 => by simp [accIter, hx, ones]
  | i + 1 => by
    have ih := val_sub r a ha x hx i
    have hl := length_accIter subBit (one w) r a i
    simp only [accIter, ones_take_succ]
    split_ifs with h
    · rw [bitsVal_sub _ _ (by rw [hl, ha, length_one]), hl, ha, bitsVal_one, h, ih]
      push_cast
      rw [← Int.sub_emod]
      simp only [Bool.toNat_true, Nat.cast_one]
      ring_nf
    · simp only [Bool.not_eq_true] at h
      simp [h, ih]

/-- The coins of sample `j`. -/
def coinsOf (η : ℕ) (l : List Bool) (j : ℕ) : List Bool := (l.drop (j * (η + η))).take (η + η)

/-- The bits of the first `j` samples. -/
def samples (w η : ℕ) (l : List Bool) (j : ℕ) : List Bool :=
  ((List.range j).map fun k => cbdValue w η (coinsOf η l k)).flatMap (Component.bitsBE w)

theorem samples_succ (w η : ℕ) (l : List Bool) (j : ℕ) :
    samples w η l (j + 1) = samples w η l j ++ Component.bitsBE w (cbdValue w η (coinsOf η l j)) := by
  simp [samples, List.range_succ]

theorem length_samples (w η : ℕ) (l : List Bool) (j : ℕ) : (samples w η l j).length = j * w := by
  induction j with
  | zero => simp [samples]
  | succ j ih => rw [samples_succ, List.length_append, ih, Component.length_bitsBE]; ring

/-- The accumulator after the coins of a sample is the word of the sample. -/
theorem acc_sample (w η : ℕ) (r : List Bool) :
    accIter subBit (one w) (r.drop η)
        (accIter addBit (one w) r (List.replicate w false) η) η =
      Component.bitsBE w (cbdValue w η (r.take (η + η))) := by
  set A := accIter subBit (one w) (r.drop η)
    (accIter addBit (one w) r (List.replicate w false) η) η
  have hl : A.length = w := by simp [A, length_accIter]
  have h1 := val_add (w := w) r (List.replicate w false) (by simp) η
  rw [bitsVal_replicate_false, Nat.cast_zero, zero_add] at h1
  have h2 := val_sub (w := w) (r.drop η) _ (by simp [length_accIter]) _ h1 η
  have hc : cbdValue w η (r.take (η + η)) = bitsVal A := by
    rw [cbdValue, List.take_take, min_eq_left (by omega), List.drop_take, Nat.add_sub_cancel,
      List.take_take, min_self, ← h2, Int.toNat_natCast]
  rw [hc, bitsBE_bitsVal hl]

theorem acc_sample' (w η m : ℕ) (l : List Bool) :
    accIter subBit (one w) (l.drop (m + η))
        (accIter addBit (one w) (l.drop m) (List.replicate w false) η) η =
      Component.bitsBE w (cbdValue w η ((l.drop m).take (η + η))) := by
  rw [← acc_sample, List.drop_drop]

/-- The stores of the sample rounds. -/
def sampleG (n w η : ℕ) (l : List Bool) (j : ℕ) : Tape.Store 14 :=
  ofList [(List.replicate (n * w) false ++ samples w η l j).drop (j * w), [], [],
    List.replicate n true, List.replicate w true, List.replicate η true, [], [], [],
    List.replicate (n * (η + η)) true, l.drop (j * (η + η)), List.replicate (n * w) false, one w, []]

theorem run_sampleBody (n w η : ℕ) (l : List Bool) (j : ℕ) (v : List Bool) :
    run sampleBody (Function.update (sampleG n w η l j) 8 v) =
      Function.update (sampleG n w η l (j + 1)) 8 v := by
  have hstep1 := fun i u (_ : i < (List.replicate η true).length) =>
    run_coinBody addBit ((List.replicate (n * w) false ++ samples w η l j).drop (j * w))
      (List.replicate n true) (List.replicate w true) (List.replicate η true) v
      (List.replicate (n * (η + η)) true) (List.replicate (n * w) false) (one w)
      (l.drop (j * (η + η))) (List.replicate w false) i u
  have hstep2 := fun i u (_ : i < (List.replicate η true).length) =>
    run_coinBody subBit ((List.replicate (n * w) false ++ samples w η l j).drop (j * w))
      (List.replicate n true) (List.replicate w true) (List.replicate η true) v
      (List.replicate (n * (η + η)) true) (List.replicate (n * w) false) (one w)
      ((l.drop (j * (η + η))).drop η)
      (accIter addBit (one w) (l.drop (j * (η + η))) (List.replicate w false) η) i u
  have hstep3 := fun i u (hi : i < (List.replicate w true).length) =>
    run_shiftBody ((List.replicate (n * w) false ++ samples w η l j).drop (j * w))
      (List.replicate n true) (List.replicate w true) (List.replicate η true) v
      (List.replicate (n * (η + η)) true) (l.drop (j * (η + η) + η + η))
      (List.replicate (n * w) false) (one w)
      (Component.bitsBE w (cbdValue w η ((l.drop (j * (η + η))).take (η + η)))) i
      (by simpa using hi) u
  simp only [sampleBody, run_seq, run_copy, run_setZero, sampleG]
  simp
  rw [runL' 13 _ _ _ hstep1]
  swap
  · simp [coinG, accIter]
  simp [coinG]
  rw [runL' 13 _ _ _ hstep2]
  swap
  · simp [coinG, accIter]
  simp [coinG, acc_sample']
  rw [runL' 13 _ _ _ hstep3]
  swap
  · simp [shiftG]
  simp only [shiftG, List.length_replicate]
  have hB := Component.length_bitsBE w (cbdValue w η (List.take (η + η) (List.drop (j * (η + η)) l)))
  have hZ : j * w ≤ (List.replicate (n * w) false ++ samples w η l j).length := by
    simp [length_samples]
  rw [List.take_of_length_le hB.le, List.drop_of_length_le hB.le]
  rw [← List.drop_append_of_le_length hZ, List.drop_drop, samples_succ, ← List.append_assoc]
  simp [coinsOf, Nat.add_mul, Nat.add_assoc]

theorem run_post {n : ℕ} (hn : n ≠ 0) (w η : ℕ) (l : List Bool) :
    run post (Function.update (preOut n w η) 10 l) = ofList [samples w η l n] := by
  have hN : List.replicate n true ≠ [] := by simpa using hn
  simp only [post, preOut, run_ifBlank]
  simp [hN, postMain]
  rw [runL' 8 sampleBody (sampleG n w η l) (List.replicate n true)
    (fun j v _ => run_sampleBody n w η l j v)]
  swap
  · simp [sampleG, samples]
  have hd : (List.replicate (n * w) false ++ samples w η l n).drop (n * w) = samples w η l n :=
    List.drop_left' (by simp)
  simp only [sampleG]
  funext i
  fin_cases i <;> simp [cleanup, run_prim, Prim.apply]

theorem run_post_zero :
    run post (Function.update (ofList [] : Tape.Store 14) 10 []) = ofList [] := by
  funext i
  fin_cases i <;> simp [post, run_ifBlank, run_prim, Prim.apply]

theorem outputStore_eq (n w η : ℕ) (l : List Bool) :
    CBD.outputStore0 14 [n, w, η] (CBD.meaning [n, w, η] [] l) = ofList [samples w η l n] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, CBD, pt, Component.env, Size.eval, List.lookup, samples,
    coinsOf, par]

/-! ### The time after the coins

Every word after the coins is at most `μ = max (2 η n, n w, n, w, η)` long, and the words
`1^(2 η n)`, `0^(n w)`, `1^n`, `1^w`, `1^η` stay on their tapes: every primitive takes
`2 μ + 3` steps. -/

/-- The longest word after the coins. -/
def mu (n w η : ℕ) : ℕ := max (max (max (max (n * (η + η)) (n * w)) n) w) η

theorem le_mu (n w η : ℕ) : n * (η + η) ≤ mu n w η ∧ n * w ≤ mu n w η ∧ n ≤ mu n w η ∧
    w ≤ mu n w η ∧ η ≤ mu n w η := by
  simp only [mu]
  omega

theorem maxLen_post {n w η : ℕ} {a0 a1 a2 a6 a7 a8 a10 a12 a13 : List Bool}
    (h0 : a0.length ≤ mu n w η) (h1 : a1.length ≤ mu n w η) (h2 : a2.length ≤ mu n w η)
    (h6 : a6.length ≤ mu n w η) (h7 : a7.length ≤ mu n w η) (h8 : a8.length ≤ mu n w η)
    (h10 : a10.length ≤ mu n w η) (h12 : a12.length ≤ mu n w η) (h13 : a13.length ≤ mu n w η) :
    maxLen (ofList [a0, a1, a2, List.replicate n true, List.replicate w true,
      List.replicate η true, a6, a7, a8, List.replicate (n * (η + η)) true, a10,
      List.replicate (n * w) false, a12, a13] : Tape.Store 14) = mu n w η := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := le_mu n w η
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.length_replicate]
    exact ⟨h0, h1, h2, m3, m4, m5, h6, h7, h8, m1, h10, m2, h12, h13⟩
  · have e := fun i => le_maxLen_ofList (k := 14) [a0, a1, a2, List.replicate n true,
      List.replicate w true, List.replicate η true, a6, a7, a8,
      List.replicate (n * (η + η)) true, a10, List.replicate (n * w) false, a12, a13] i
    have e3 := e 3; have e4 := e 4; have e5 := e 5; have e9 := e 9; have e11 := e 11
    simp at e3 e4 e5 e9 e11
    simp only [mu]
    omega

theorem time_coinBody {n w η : ℕ} (f : DigitOp) (Out v r a u : List Bool) (i : ℕ)
    (hO : Out.length ≤ mu n w η) (hv : v.length ≤ mu n w η) (hr : r.length ≤ mu n w η)
    (ha : a.length = w) (hu : u.length ≤ mu n w η) :
    exactTime (coinBody f) (Function.update (coinG f Out (List.replicate n true)
      (List.replicate w true) (List.replicate η true) v (List.replicate (n * (η + η)) true)
      (List.replicate (n * w) false) (one w) r a i) 13 u) = 6 * mu n w η + 10 := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := le_mu n w η
  simp only [coinBody, coinG, exactTime_seq, exactTime_ifBit, exactTime_prim, run_pop,
    run_ifBit]
  simp
  split_ifs <;> simp only [run_prim, Prim.apply, Prim.pad, Fin.isValue] <;> simp <;>
    (repeat' rw [maxLen_post]) <;> (try simp [length_accIter, length_one]) <;> omega

theorem time_shiftBody {n w η : ℕ} (Out v R A u : List Bool) (i : ℕ)
    (hO : Out.length ≤ mu n w η) (hv : v.length ≤ mu n w η) (hR : R.length ≤ mu n w η)
    (hA : A.length = w) (hu : u.length ≤ mu n w η) :
    exactTime shiftBody (Function.update (shiftG Out (List.replicate n true)
      (List.replicate w true) (List.replicate η true) v (List.replicate (n * (η + η)) true) R
      (List.replicate (n * w) false) (one w) A i) 13 u) = 6 * mu n w η + 10 := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := le_mu n w η
  simp only [shiftBody, shiftG, push, sin, exactTime_seq, exactTime_ifBit, exactTime_prim,
    run_pop, run_ifBit]
  simp
  split_ifs <;> simp only [run_prim, Prim.apply, Prim.pad, Fin.isValue] <;> simp <;>
    (repeat' rw [maxLen_post]) <;> (try simp [length_one]) <;> omega

theorem timeL_eq' {k : ℕ} (i : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (w₀ : List Bool)
    (hstep : ∀ j v, j < w₀.length →
      run body (Function.update (G j) i v) = Function.update (G (j + 1)) i v) (M R : ℕ)
    (hb : ∀ j v, j < w₀.length → v.length ≤ w₀.length →
      maxLen (Function.update (G j) i v) = M ∧ exactTime body (Function.update (G j) i v) = R)
    (s : Tape.Store k) (hs : s = Function.update (G 0) i w₀) :
    exactTime (.loop i body) s = 1 + if w₀ = [] then 1 else w₀.length * (2 * M + 4 + R) := by
  rw [hs]; exact timeL_eq i body G w₀ hstep M R hb

theorem exactTime_setZero {k : ℕ} (i : Fin k) (s : Tape.Store k) :
    exactTime (setZero i) s = 2 * (maxLen s + 0) + 3 := rfl

/-- The time of a loop over `m` coins or bits. -/
def loopTime (m μ : ℕ) : ℕ := 1 + if m = 0 then 1 else m * (2 * μ + 4 + (6 * μ + 10))

/-- The time of one sample. -/
def sampleTime (w η μ : ℕ) : ℕ := 5 * (2 * μ + 3) + 2 * loopTime η μ + loopTime w μ

theorem time_sampleBody (n w η : ℕ) (l : List Bool) (hl : l.length = n * (η + η)) (j : ℕ)
    (v : List Bool) (hv : v.length ≤ mu n w η) :
    exactTime sampleBody (Function.update (sampleG n w η l j) 8 v) =
      sampleTime w η (mu n w η) := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := le_mu n w η
  have hO : ((List.replicate (n * w) false ++ samples w η l j).drop (j * w)).length ≤ mu n w η := by
    simp [length_samples]; omega
  have hr : ∀ m, (l.drop m).length ≤ mu n w η := fun m => by simp; omega
  have hstep1 := fun i u (_ : i < (List.replicate η true).length) =>
    run_coinBody addBit ((List.replicate (n * w) false ++ samples w η l j).drop (j * w))
      (List.replicate n true) (List.replicate w true) (List.replicate η true) v
      (List.replicate (n * (η + η)) true) (List.replicate (n * w) false) (one w)
      (l.drop (j * (η + η))) (List.replicate w false) i u
  have hstep2 := fun i u (_ : i < (List.replicate η true).length) =>
    run_coinBody subBit ((List.replicate (n * w) false ++ samples w η l j).drop (j * w))
      (List.replicate n true) (List.replicate w true) (List.replicate η true) v
      (List.replicate (n * (η + η)) true) (List.replicate (n * w) false) (one w)
      (l.drop (j * (η + η) + η))
      (accIter addBit (one w) (l.drop (j * (η + η))) (List.replicate w false) η) i u
  have hstep3 := fun i u (hi : i < (List.replicate w true).length) =>
    run_shiftBody ((List.replicate (n * w) false ++ samples w η l j).drop (j * w))
      (List.replicate n true) (List.replicate w true) (List.replicate η true) v
      (List.replicate (n * (η + η)) true) (l.drop (j * (η + η) + η + η))
      (List.replicate (n * w) false) (one w)
      (Component.bitsBE w (cbdValue w η ((l.drop (j * (η + η))).take (η + η)))) i
      (by simpa using hi) u
  simp only [sampleBody, exactTime_seq, run_copy, run_setZero, exactTime_setZero,
    exactTime_prim, sampleG]
  simp
  rw [runL' 13 _ _ _ hstep1 _ (by simp [coinG, accIter]),
    timeL_eq' 13 _ _ _ hstep1 (mu n w η) (6 * mu n w η + 10) (fun i u _ hu =>
      ⟨by simp only [coinG]; simp at hu ⊢; rw [maxLen_post] <;> (try simp [length_accIter, length_samples, length_one]) <;> omega,
      time_coinBody (n := n) (w := w) (η := η) addBit _ v (l.drop (j * (η + η)))
        (List.replicate w false) u i hO hv (hr _) (by simp) (by simp at hu; omega)⟩)
      _ (by simp [coinG, accIter])]
  simp [coinG]
  rw [runL' 13 _ _ _ hstep2 _ (by simp [coinG, accIter]),
    timeL_eq' 13 _ _ _ hstep2 (mu n w η) (6 * mu n w η + 10) (fun i u _ hu =>
      ⟨by simp only [coinG]; simp at hu ⊢; rw [maxLen_post] <;> (try simp [length_accIter, length_samples, length_one]) <;> omega,
      time_coinBody (n := n) (w := w) (η := η) subBit _ v (l.drop (j * (η + η) + η))
        (accIter addBit (one w) (l.drop (j * (η + η))) (List.replicate w false) η) u i hO hv
        (hr _) (by simp [length_accIter]) (by simp at hu; omega)⟩)
      _ (by simp [coinG, accIter])]
  simp [coinG, acc_sample']
  rw [timeL_eq' 13 _ _ _ hstep3 (mu n w η) (6 * mu n w η + 10) (fun i u _ hu =>
      ⟨by simp only [shiftG]; simp at hu ⊢; rw [maxLen_post] <;> (try simp [length_samples, length_one]) <;> omega,
      time_shiftBody (n := n) (w := w) (η := η) _ v (l.drop (j * (η + η) + η + η))
        (Component.bitsBE w (cbdValue w η ((l.drop (j * (η + η))).take (η + η)))) u i hO hv
        (hr _) (by simp) (by simp at hu; omega)⟩)
      _ (by simp [shiftG])]
  simp only [Prim.pad]
  repeat' rw [maxLen_post]
  all_goals ((try simp [length_accIter, length_samples, length_one]); try omega)
  simp only [sampleTime, loopTime]
  omega

theorem time_cleanup (s : Tape.Store 14) {M : ℕ} (hs : maxLen s ≤ M) :
    exactTime cleanup s ≤ 7 * (2 * M + 3) := by
  refine (exactTime_le_cnt cleanup s (maxLe_of_noGrow cleanup (by decide) s hs)).trans ?_
  simp [cleanup, ComponentMachines.cnt, Prim.pad]
  omega

theorem time_post {n : ℕ} (hn : n ≠ 0) (w η : ℕ) (l : List Bool) (hl : l.length = n * (η + η)) :
    n * (2 * mu n w η + 4 + sampleTime w η (mu n w η)) ≤
        exactTime post (Function.update (preOut n w η) 10 l) ∧
      exactTime post (Function.update (preOut n w η) 10 l) ≤
        n * (2 * mu n w η + 4 + sampleTime w η (mu n w η)) + 9 * (2 * mu n w η + 3) + 2 := by
  obtain ⟨m1, m2, m3, m4, m5⟩ := le_mu n w η
  have hN : List.replicate n true ≠ [] := by simpa using hn
  have hstep := fun j v (_ : j < (List.replicate n true).length) => run_sampleBody n w η l j v
  simp only [post, preOut, exactTime_ifBlank]
  simp [hN, postMain, exactTime_seq, exactTime_prim]
  rw [runL' 8 _ _ _ hstep _ (by simp [sampleG, samples]),
    timeL_eq' 8 _ _ _ hstep (mu n w η) (sampleTime w η (mu n w η)) (fun j v _ hv =>
      ⟨by simp only [sampleG]; simp at hv ⊢; rw [maxLen_post] <;>
        (try simp [length_samples, length_one]) <;> omega,
      time_sampleBody n w η l hl j v (by simp at hv; omega)⟩) _ (by simp [sampleG, samples])]
  have hc := time_cleanup (Function.update (sampleG n w η l n) 8 []) (M := mu n w η)
    (by simp only [sampleG]; simp; rw [maxLen_post] <;> (try simp [length_samples, length_one]) <;>
      omega)
  simp only [Prim.pad]
  rw [maxLen_post, maxLen_post] <;> (try simp [length_one]) <;> try omega
  simp [hn]
  constructor <;> omega

/-! ### The time before the coins -/

theorem time_unaryB' (src dst : Fin 14) (h1 : src ≠ 6) (h2 : src ≠ 7) (h3 : src ≠ dst)
    (h4 : src ≠ 8) (h6 : (6 : Fin 14) ≠ dst) (h8 : (7 : Fin 14) ≠ dst) (h10 : dst ≠ 8)
    (l : List (List Bool)) (hd : l.getD dst.val [] = [])
    (h6' : l.getD 6 [] = []) (h7' : l.getD 7 [] = []) (h8' : l.getD 8 [] = []) {M : ℕ}
    (hM : maxLen (ofList l : Tape.Store 14) ≤ M) (hv : bitsVal (l.getD src.val []) ≤ M) :
    exactTime (unaryB src 6 7 dst 8) (ofList l : Tape.Store 14) ≤
      20 * ((l.getD src.val []).length + bitsVal (l.getD src.val []) + 1) * (M + 1) :=
  (exactTime_le_cnt _ _ (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10
    _ h6' h7' hd h8' hM hv)).trans
    (cnt_unaryB_le h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 _ h6' h7' hd h8' M)

/-- A bound on every word before the coins. -/
def bigL (n w η : ℕ) : ℕ := 2 * (n * η + n * w + n + w + η) + 1

/-- The time of a template round. -/
def tmplTime (w η L : ℕ) : ℕ :=
  (2 * L + 3) + (2 + η * (2 * L + 4 + 2 * (2 * (L + 1) + 3))) + (2 * L + 3) +
    (2 + w * (2 * L + 4 + (2 * (L + 1) + 3)))

theorem time_tmplBody {n w η j : ℕ} (hj : j < n) (v : List Bool) (hv : v.length ≤ n) :
    exactTime tmplBody (Function.update (tmplG n w η j) 8 v) ≤ tmplTime w η (bigL n w η) := by
  have hj1 : j * (η + η) + (η + η) ≤ n * (η + η) := by
    have := Nat.mul_le_mul_right (η + η) (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hj2 : j * w + w ≤ n * w := by
    have := Nat.mul_le_mul_right w (Nat.succ_le_of_lt hj)
    rwa [Nat.succ_mul] at this
  have hL : n * (η + η) + n * w + n + w + η + 1 ≤ bigL n w η := by
    simp only [bigL, Nat.mul_add]; omega
  simp only [tmplBody, exactTime_seq, exactTime_prim, run_copy, tmplG]
  rw [show Prog.loop (13 : Fin 14) (.seq (.prim (.snoc 9 true)) (.prim (.snoc 9 true))) =
    .loop 13 snoc2 from rfl]
  simp
  rw [runL' 13 snoc2 (tG1 n w η j v) (List.replicate η true) (fun i u _ => tG1_step n w η j v i u)
    _ (by simp [tG1])]
  simp only [tG1, Prim.pad]
  simp
  have t1 := timeL_le' 13 snoc2 (tG1 n w η j v) (List.replicate η true)
    (fun i u _ => tG1_step n w η j v i u) (bigL n w η) (2 * (2 * (bigL n w η + 1) + 3))
    (fun i u hi hu => by
      simp only [List.length_replicate] at hi hu
      refine ⟨?_, ?_⟩
      · simp only [tG1]; simp; exact maxLen_ofList_le (by simp; omega)
      · simp only [tG1, snoc2, exactTime_seq, exactTime_prim, Prim.pad, run_prim, Prim.apply]
        simp
        have a1 : maxLen (ofList [[], [], [], List.replicate n true, List.replicate w true,
            List.replicate η true, [], [], v, List.replicate (j * (η + η) + (i + i)) true, [],
            List.replicate (j * w) false, [], u] : Tape.Store 14) ≤ bigL n w η :=
          maxLen_ofList_le (by simp; omega)
        have a2 : maxLen (ofList [[], [], [], List.replicate n true, List.replicate w true,
            List.replicate η true, [], [], v, List.replicate (j * (η + η) + (i + i)) true ++ [true],
            [], List.replicate (j * w) false, [], u] : Tape.Store 14) ≤ bigL n w η :=
          maxLen_ofList_le (by simp; omega)
        omega)
    (ofList [[], [], [], List.replicate n true, List.replicate w true, List.replicate η true, [],
      [], v, List.replicate (j * (η + η)) true, [], List.replicate (j * w) false, [],
      List.replicate η true]) (by simp [tG1])
  have t2 := timeL_le' 13 (.prim (.snoc 11 false)) (tG2 n w η j v) (List.replicate w true)
    (fun i u _ => tG2_step n w η j v i u) (bigL n w η) (2 * (bigL n w η + 1) + 3)
    (fun i u hi hu => by
      simp only [List.length_replicate] at hi hu
      refine ⟨?_, ?_⟩
      · simp only [tG2]; simp; exact maxLen_ofList_le (by simp; omega)
      · simp only [tG2, exactTime_prim, Prim.pad]
        simp
        have a1 : maxLen (ofList [[], [], [], List.replicate n true, List.replicate w true,
            List.replicate η true, [], [], v, List.replicate (j * (η + η) + (η + η)) true, [],
            List.replicate (j * w + i) false, [], u] : Tape.Store 14) ≤ bigL n w η :=
          maxLen_ofList_le (by simp; omega)
        omega)
    (ofList [[], [], [], List.replicate n true, List.replicate w true, List.replicate η true, [],
      [], v, List.replicate (j * (η + η) + (η + η)) true, [], List.replicate (j * w) false, [],
      List.replicate w true]) (by simp [tG2])
  have a1 : maxLen (ofList [[], [], [], List.replicate n true, List.replicate w true,
      List.replicate η true, [], [], v, List.replicate (j * (η + η)) true, [],
      List.replicate (j * w) false, [], []] : Tape.Store 14) ≤ bigL n w η :=
    maxLen_ofList_le (by simp; omega)
  have a2 : maxLen (ofList [[], [], [], List.replicate n true, List.replicate w true,
      List.replicate η true, [], [], v, List.replicate (j * (η + η) + (η + η)) true, [],
      List.replicate (j * w) false, [], []] : Tape.Store 14) ≤ bigL n w η :=
    maxLen_ofList_le (by simp; omega)
  simp only [List.length_replicate] at t1 t2
  simp only [tmplTime]
  omega

theorem time_noGrow (p : Prog 14) (hp : p.NoGrow) (s : Tape.Store 14) {M : ℕ}
    (hs : maxLen s ≤ M) : exactTime p s ≤ ComponentMachines.cnt M p s :=
  exactTime_le_cnt p s (maxLe_of_noGrow p hp s hs)

/-- A bound on the time before the coins, for `n ≠ 0`. -/
def preTime (n w η : ℕ) : ℕ :=
  1 + 3 * (20 * bigL n w η * (bigL n w η + 1)) + 3 * (2 * bigL n w η + 3) +
    ((2 * bigL n w η + 3) + (2 + n * (2 * bigL n w η + 4 + tmplTime w η (bigL n w η)))) +
    3 * (2 * bigL n w η + 3)

theorem time_pre {n : ℕ} (hn : n ≠ 0) (w η : ℕ) :
    exactTime pre (canon CBD 14 [n, w, η]) ≤ preTime n w η := by
  have hb : Component.bitsBE (Nat.size n) n ≠ [] := by
    have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn)
    intro h
    have := congrArg List.length h
    simp at this
    omega
  have sn := size_le_self n; have sw := size_le_self w; have sη := size_le_self η
  have hL : n * (η + η) + n * w + n + w + η + 1 ≤ bigL n w η := by
    simp only [bigL, Nat.mul_add]; omega
  have hL2 : 2 * n + 2 * w + 2 * η + 1 ≤ bigL n w η := by simp only [bigL]; omega
  set L := bigL n w η with hLdef
  rw [canon_eq, pre, exactTime_ifBlank]
  simp only [ofList_apply, Fin.isValue, Fin.val_zero, List.getD_cons_zero, hb, ite_false, preMain,
    exactTime_seq, run_unaries, bitsVal_bitsBE_size]
  have key : ∀ x, x ≤ n ∨ x ≤ w ∨ x ≤ η → 20 * (Nat.size x + x + 1) * (L + 1) ≤
      20 * L * (L + 1) := fun x hx => by
    have := size_le_self x
    have : Nat.size x + x + 1 ≤ L := by omega
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
  have hU : exactTime unaries (ofList [Component.bitsBE n.size n, Component.bitsBE w.size w, Component.bitsBE η.size η,
      [], [], [], [], [], [], [], [], [], [], []]) ≤ 3 * (20 * L * (L + 1)) := by
    simp only [unaries, exactTime_seq]
    rw [run_unaryB' 0 3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ rfl rfl rfl rfl rfl]
    rw [run_unaryB' 1 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) _ rfl rfl rfl rfl rfl]
    have t0 := time_unaryB' 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) [Component.bitsBE n.size n, Component.bitsBE w.size w, Component.bitsBE η.size η,
      [], [], [], [], [], [], [], [], [], [], []] rfl rfl rfl rfl (M := L)
      (maxLen_ofList_le (by simp; omega)) (by simp [bitsVal_bitsBE_size]; omega)
    have t1 := time_unaryB' 1 4 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) [Component.bitsBE n.size n, Component.bitsBE w.size w, Component.bitsBE η.size η,
      List.replicate n true, [], [], [], [], [], [], [], [], [], []] rfl rfl rfl rfl (M := L)
      (maxLen_ofList_le (by simp; omega)) (by simp [bitsVal_bitsBE_size]; omega)
    have t2 := time_unaryB' 2 5 (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) [Component.bitsBE n.size n, Component.bitsBE w.size w, Component.bitsBE η.size η,
      List.replicate n true, List.replicate w true, [], [], [], [], [], [], [], [], []] rfl rfl rfl
      rfl (M := L) (maxLen_ofList_le (by simp; omega)) (by simp [bitsVal_bitsBE_size]; omega)
    simp [bitsVal_bitsBE_size] at t0 t1 t2 ⊢
    have k0 := key n (by omega); have k1 := key w (by omega); have k2 := key η (by omega)
    omega
  have eC : run clearPar (ofList [Component.bitsBE n.size n, Component.bitsBE w.size w, Component.bitsBE η.size η,
      List.replicate n true, List.replicate w true, List.replicate η true, [], [], [], [], [], [],
      [], []]) = tmplG n w η 0 := by
    simp [clearPar, tmplG]
  have hC : exactTime clearPar (ofList [Component.bitsBE n.size n, Component.bitsBE w.size w,
      Component.bitsBE η.size η, List.replicate n true, List.replicate w true, List.replicate η true, [],
      [], [], [], [], [], [], []]) ≤ 3 * (2 * L + 3) := by
    refine (time_noGrow clearPar (by decide) _ (M := L) (maxLen_ofList_le (by simp; omega))).trans ?_
    simp [clearPar, ComponentMachines.cnt, Prim.pad]
    omega
  have eT : run tmpl (tmplG n w η 0) = Function.update (tmplG n w η n) 8 [] := by
    simp only [tmpl, run_seq, run_copy]
    have := runL 8 tmplBody (tmplG n w η) (List.replicate n true)
      (fun j v _ => run_tmplBody n w η j v)
    simpa [tmplG] using this
  have hT : exactTime tmpl (tmplG n w η 0) ≤
      (2 * L + 3) + (2 + n * (2 * L + 4 + tmplTime w η L)) := by
    simp only [tmpl, exactTime_seq, exactTime_prim, run_copy, Prim.pad]
    have h1 : maxLen (tmplG n w η 0) ≤ L := maxLen_ofList_le (by simp; omega)
    have h2 := timeL_le 8 tmplBody (tmplG n w η) (List.replicate n true)
      (fun j v _ => run_tmplBody n w η j v) L (tmplTime w η L) (fun j v hj hv => by
        simp only [List.length_replicate] at hj hv
        refine ⟨?_, time_tmplBody hj v hv⟩
        have hj2 : j * w ≤ n * w := Nat.mul_le_mul_right _ hj.le
        have hj1 : j * (η + η) ≤ n * (η + η) := Nat.mul_le_mul_right _ hj.le
        simp only [tmplG]; simp; exact maxLen_ofList_le (by simp; omega))
    simp only [List.length_replicate] at h2
    have e : Function.update (tmplG n w η 0) 8 (tmplG n w η 0 3) =
        Function.update (tmplG n w η 0) 8 (List.replicate n true) := by simp [tmplG]
    rw [e]
    omega
  have hO : exactTime mkOne (Function.update (tmplG n w η n) 8 []) ≤ 3 * (2 * L + 3) := by
    have hj2 : n * w ≤ n * w := le_rfl
    refine (time_noGrow mkOne (by decide) _ (M := L) (by
      simp only [tmplG]; simp; exact maxLen_ofList_le (by simp; omega))).trans ?_
    simp [mkOne, ComponentMachines.cnt, Prim.pad, setZero, sin]
    omega
  rw [eC, eT]
  simp only [preTime, ← hLdef]
  omega

/-! ### Obliviousness after the coins -/

/-- The tapes whose words after the coins do not depend on the coins. -/
def pub : Finset (Fin 14) := {1, 2, 3, 4, 5, 8, 9, 11, 12, 13}

theorem crossOK_carry (f g : DigitOp) (i j : Fin 14) (hi : i ∉ pub) :
    CrossOK pub (.prim (.carry f i j)) (.prim (.carry g i j)) :=
  crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl
    (fun t ht => by simp only [Prog.Preserves, Prim.writes, List.mem_singleton]; rintro rfl;
                    exact hi ht)
    (fun t ht => by simp only [Prog.Preserves, Prim.writes, List.mem_singleton]; rintro rfl;
                    exact hi ht)

theorem obp_coinBody (f : DigitOp) : ObP pub (coinBody f) :=
  .seq (.prim' (by decide)) (.seq (.ifBitX 7 (.prim' fun h => absurd h (by decide))
    (.prim' fun h => absurd h (by decide))
    (crossOK_carry f keepOp 6 12 (by decide))) (.prim' (by decide)))

theorem obp_shiftBody : ObP pub shiftBody :=
  .seq (.prim' (by decide)) (.seq (.ifBitX 7 (.prim' (by decide)) (.prim' (by decide))
    (crossOK_carry (sinOp true) (sinOp false) 0 0 (by decide))) (.prim' (by decide)))

theorem obp_sampleBody : ObP pub sampleBody :=
  .seq (.prim' (by decide)) (.seq (.prim' (by decide)) (.seq (.prim' (by decide))
    (.seq (.loop 13 (obp_coinBody _)) (.seq (.prim' (by decide))
    (.seq (.loop 13 (obp_coinBody _)) (.seq (.prim' (by decide)) (.loop 13 obp_shiftBody)))))))

theorem obp_post : ObP pub post :=
  .ifBlank 3 (.prim' (by decide)) (.seq (.prim' (by decide)) (.seq (.prim' (by decide))
    (.seq (.loop 8 obp_sampleBody) (by unfold cleanup; obp_tac))))

/-! ### The implementation -/

/-- **A randomized Component without inputs**: `implements_coins` with no condition on `pre`, whose
start is the same for all admissible inputs. -/
theorem implements_coins₀ {k : ℕ} (component : Component) (pre post : Prog k) {r t : Fin k} (hrt : r ≠ t)
    (hpre : pre.WF) (hcpre : pre.CoinFree) (hpost : post.WF) (hcpost : post.CoinFree)
    {P : Finset (Fin k)} (hrP : r ∉ P) (hopost : ObP P post)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hin : ∀ ps xs, component.Admissible ps xs → component.inputStore k ps xs = canon component k ps)
    (hr : ∀ ps, ps.length = component.params.length → run pre (canon component k ps) r = [])
    (ht : ∀ ps, ps.length = component.params.length →
      (run pre (canon component k ps) t).length = component.randAt ps)
    (hrun : ∀ ps xs, component.Admissible ps xs → ∀ l : List Bool, l.length = component.randAt ps →
      run post (Function.update (run pre (canon component k ps)) r l) =
        component.outputStore0 k ps (component.meaning ps xs l)) :
    (toComponent (coinsMachine pre r t (relay component post))).Implements component
      (coinsSteps component pre r t (relay component post)) := by
  refine implements_toComponent _ component _ fun ps xs hx => ?_
  rw [hin ps xs hx]
  set s₁ := run pre (canon component k ps)
  have hpre' := exact_progM pre hpre hcpre (canon component k ps)
  refine ⟨(PMF.pure s₁).bind fun s => ((Circuit.Component.uniformBits (component.randAt ps)).map
    fun l => Function.update s r l).bind fun s => PMF.pure (run (relay component post) s), ?_, ?_⟩
  · unfold coinsSteps coinsMachine
    rw [Nat.add_assoc]
    refine hpre'.seq fun s hs => ?_
    rw [PMF.support_pure, Set.mem_singleton_iff] at hs
    subst hs
    have hc := exact_coinsM hrt s₁ (hr ps hx.1)
    rw [ht ps hx.1] at hc
    refine hc.seq fun s hs => ?_
    obtain ⟨l, hl, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    have hlen := length_of_mem_uniformBits _ l hl
    have hag : Agree P (Function.update s₁ r l) (Function.update s₁ r
        (List.replicate (component.randAt ps) false)) := (Agree.refl P s₁).update hrP (by simp [hlen])
    have hA := hopost.agree hag
    rw [← exactTime_relay_congr component post hA.1 hA.2.1]
    exact exact_progM _ (wf_relay component hpost) (coinFree_relay component hcpost) _
  · rw [PMF.pure_bind, PMF.bind_map, PMF.map_bind,
      show component.law ps xs = (Circuit.Component.uniformBits (component.randAt ps)).map (component.meaning ps xs) from rfl,
      PMF.map_comp, ← PMF.bind_pure_comp]
    refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun l hl => ?_
    simp only [Function.comp_apply, PMF.pure_map]
    congr 1
    funext i
    simp only [cut]
    split_ifs with hi
    · exact run_relay_agree component hk post hx.1 _ _
        (hrun ps xs hx l (length_of_mem_uniformBits _ l hl)) i hi
    · rfl

theorem params_eq {ps : List ℕ} (h : ps.length = CBD.params.length) :
    ∃ n w η, ps = [n, w, η] := by
  match ps, h with
  | [n, w, η], _ => exact ⟨n, w, η, rfl⟩

theorem randAt_eq (n w η : ℕ) : CBD.randAt [n, w, η] = n * (η + η) := rfl

theorem implements :
    (toComponent (coinsMachine pre 10 9 (relay CBD post))).Implements CBD
      (coinsSteps CBD pre 10 9 (relay CBD post)) := by
  refine implements_coins₀ CBD pre post (by decide) wf_pre coinFree_pre wf_post coinFree_post
    (P := pub) (by decide) obp_post (by decide) ?_ ?_ ?_ ?_
  · intro ps xs hx
    have : xs = [] := List.eq_nil_of_length_eq_zero (by simpa [CBD] using hx.2.1.1)
    subst this
    rfl
  · intro ps hps
    obtain ⟨n, w, η, rfl⟩ := params_eq hps
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [run_pre_zero]; rfl
    · rw [run_pre hn.ne']; rfl
  · intro ps hps
    obtain ⟨n, w, η, rfl⟩ := params_eq hps
    rw [randAt_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [run_pre_zero]; simp
    · rw [run_pre hn.ne']; simp [preOut]
  · intro ps xs hx l hl
    obtain ⟨n, w, η, rfl⟩ := params_eq hx.1
    rw [randAt_eq] at hl
    rw [show CBD.meaning [n, w, η] xs l = CBD.meaning [n, w, η] [] l from rfl, outputStore_eq]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [run_pre_zero]
      simp only [zero_mul, List.length_eq_zero_iff] at hl
      subst hl
      rw [run_post_zero]
      funext i
      fin_cases i <;> rfl
    · rw [run_pre hn.ne', run_post hn.ne']

/-! ### Running time -/

theorem steps_pos {n : ℕ} (hn : n ≠ 0) (w η : ℕ) :
    n * (2 * mu n w η + 4 + sampleTime w η (mu n w η)) ≤ coinsSteps CBD pre 10 9 post [n, w, η] ∧
      coinsSteps CBD pre 10 9 post [n, w, η] ≤ preTime n w η + (2 * (n * (η + η)) + 2) +
        (n * (2 * mu n w η + 4 + sampleTime w η (mu n w η)) + 9 * (2 * mu n w η + 3) + 2) := by
  have h := time_post hn w η (List.replicate (n * (η + η)) false) (by simp)
  have hp := time_pre hn w η
  simp only [coinsSteps, randAt_eq, run_pre hn]
  constructor <;> omega

theorem steps_zero (w η : ℕ) :
    2 * Nat.size w + 2 * Nat.size η ≤ coinsSteps CBD pre 10 9 post [0, w, η] ∧
      coinsSteps CBD pre 10 9 post [0, w, η] ≤ 4 * (Nat.size w + Nat.size η) + 20 := by
  have h0 : Component.bitsBE 0 0 = [] := rfl
  have e1 : maxLen (ofList [[], Component.bitsBE (Nat.size w) w, Component.bitsBE (Nat.size η) η] :
      Tape.Store 14) ≤ Nat.size w + Nat.size η := maxLen_ofList_le (by simp)
  have e2 : maxLen (ofList [[], [], Component.bitsBE (Nat.size η) η] : Tape.Store 14) ≤ Nat.size η :=
    maxLen_ofList_le (by simp)
  have e3 := le_maxLen_ofList (k := 14) [[], Component.bitsBE (Nat.size w) w, Component.bitsBE (Nat.size η) η] 1
  have e4 := le_maxLen_ofList (k := 14) [[], Component.bitsBE (Nat.size w) w, Component.bitsBE (Nat.size η) η] 2
  have e5 := le_maxLen_ofList (k := 14) [[], [], Component.bitsBE (Nat.size η) η] 2
  simp at e3 e4 e5
  have hu : Function.update (ofList [] : Tape.Store 14) 10 [] = ofList [] :=
    Function.update_eq_self_iff.mpr rfl
  have hpost : exactTime post (ofList [] : Tape.Store 14) = 4 := by
    have : maxLen (ofList [] : Tape.Store 14) = 0 := Nat.le_zero.mp (maxLen_ofList_le (by simp))
    simp [post, exactTime_ifBlank, exactTime_prim, Prim.pad, this]
  have hc : canon CBD 14 [0, w, η] = ofList [[], Component.bitsBE (Nat.size w) w,
      Component.bitsBE (Nat.size η) η] := by
    rw [canon_eq]; simp only [Nat.size_zero, h0]; funext i; fin_cases i <;> rfl
  unfold coinsSteps
  rw [randAt_eq, zero_mul, List.replicate_zero, run_pre_zero, hu, hpost, hc]
  simp only [pre, exactTime_ifBlank, exactTime_seq, exactTime_prim, Prim.pad, run_prim, Prim.apply]
  simp
  constructor <;> omega

theorem loopTime_bounds (m μ : ℕ) :
    m * (8 * μ + 14) ≤ loopTime m μ ∧ loopTime m μ ≤ 2 + m * (8 * μ + 14) := by
  simp only [loopTime]
  have e : m * (2 * μ + 4 + (6 * μ + 10)) = m * (8 * μ + 14) := by ring
  split_ifs with h
  · subst h; simp
  · omega

theorem sample_lo (w η μ : ℕ) : 2 * μ * (1 + η + w) ≤ 2 * μ + 4 + sampleTime w η μ := by
  obtain ⟨a1, -⟩ := loopTime_bounds η μ
  obtain ⟨b1, -⟩ := loopTime_bounds w μ
  have e1 : η * (8 * μ + 14) = 8 * (η * μ) + 14 * η := by ring
  have e2 : w * (8 * μ + 14) = 8 * (w * μ) + 14 * w := by ring
  have e3 : 2 * μ * (1 + η + w) = 2 * μ + 2 * (η * μ) + 2 * (w * μ) := by ring
  simp only [sampleTime]
  omega

theorem sample_hi (w η μ : ℕ) : 2 * μ + 4 + sampleTime w η μ ≤ (1 + η + w) * (16 * μ + 28) := by
  obtain ⟨-, a2⟩ := loopTime_bounds η μ
  obtain ⟨-, b2⟩ := loopTime_bounds w μ
  have e1 : η * (8 * μ + 14) = 8 * (η * μ) + 14 * η := by ring
  have e2 : w * (8 * μ + 14) = 8 * (w * μ) + 14 * w := by ring
  have e3 : (1 + η + w) * (16 * μ + 28) =
      16 * μ + 28 + 16 * (η * μ) + 28 * η + 16 * (w * μ) + 28 * w := by ring
  simp only [sampleTime]
  omega

theorem tmpl_hi (w η L : ℕ) : 2 * L + 4 + tmplTime w η L ≤ (1 + η + w) * (6 * L + 14) := by
  have e1 : η * (2 * L + 4 + 2 * (2 * (L + 1) + 3)) = 6 * (η * L) + 14 * η := by ring
  have e2 : w * (2 * L + 4 + (2 * (L + 1) + 3)) = 4 * (w * L) + 9 * w := by ring
  have e3 : (1 + η + w) * (6 * L + 14) = 6 * L + 14 + 6 * (η * L) + 14 * η + 6 * (w * L) +
      14 * w := by ring
  simp only [tmplTime]
  omega

theorem tight_arith (n w η μ B V S Lg P T : ℕ) (hn : 1 ≤ n) (hB : n * (1 + η + w) = B)
    (hV : V = B + w + η) (hV3 : V ≤ 3 * B) (hμ : μ ≤ 5 * V) (hVμ : V ≤ 5 * μ) (hL : Lg = 2 * V + 1)
    (hsl : 2 * μ * (1 + η + w) ≤ T) (hsh : T ≤ (1 + η + w) * (16 * μ + 28))
    (htl : P ≤ (1 + η + w) * (6 * Lg + 14))
    (hpre : S ≤ 1 + 60 * (Lg * (Lg + 1)) + 9 * (2 * Lg + 3) + (2 * Lg + 3) + 2 + n * P +
      (4 * V + 2) + (n * T + 9 * (2 * μ + 3) + 2))
    (hlo : n * T ≤ S) (c : ℕ) (hc : c ≤ V) :
    S ≤ 3000 * (B * V + c + 1) ∧ B * V + c ≤ 3000 * S := by
  subst hL
  have hB1 : 1 ≤ B := by rw [← hB]; nlinarith
  have hV1 : 1 ≤ V := by omega
  have p1 : n * T ≤ B * (16 * μ + 28) := by
    rw [← hB]
    calc n * T ≤ n * ((1 + η + w) * (16 * μ + 28)) := Nat.mul_le_mul_left _ hsh
      _ = _ := by ring
  have p2 : 2 * (μ * B) ≤ n * T := by
    rw [← hB]
    calc 2 * (μ * (n * (1 + η + w))) = n * (2 * μ * (1 + η + w)) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hsl
  have p3 : n * P ≤ B * (6 * (2 * V + 1) + 14) := by
    rw [← hB]
    calc n * P ≤ n * ((1 + η + w) * (6 * (2 * V + 1) + 14)) := Nat.mul_le_mul_left _ htl
      _ = _ := by ring
  have vv : V * V ≤ 3 * (B * V) := by
    calc V * V ≤ (3 * B) * V := Nat.mul_le_mul_right _ hV3
      _ = 3 * (B * V) := by ring
  have q1 : (2 * V + 1) * (2 * V + 1 + 1) = 4 * (V * V) + 6 * V + 2 := by ring
  have q2 : B * (6 * (2 * V + 1) + 14) = 12 * (B * V) + 20 * B := by ring
  have q3 : B * (16 * μ + 28) = 16 * (B * μ) + 28 * B := by ring
  have q4 : B * μ ≤ 5 * (B * V) := by
    calc B * μ ≤ B * (5 * V) := Nat.mul_le_mul_left _ hμ
      _ = 5 * (B * V) := by ring
  have q5 : V ≤ B * V := Nat.le_mul_of_pos_left V hB1
  have q6 : B ≤ B * V := Nat.le_mul_of_pos_right B hV1
  have q7 : μ ≤ μ * B := Nat.le_mul_of_pos_right μ hB1
  have q8 : B * V ≤ 5 * (μ * B) := by
    calc B * V ≤ B * (5 * μ) := Nat.mul_le_mul_left _ hVμ
      _ = 5 * (μ * B) := by ring
  have q9 : B * μ = μ * B := Nat.mul_comm _ _
  constructor <;> omega

theorem tight (ps : List ℕ) (hps : ps.length = CBD.params.length) :
    coinsSteps CBD pre 10 9 post ps ≤
        3000 * ((Size.add (.mul (.add (.add (.mul "n" "eta") (.mul "n" "w")) "n")
          (.add (.add (.add (.add (.mul "n" "eta") (.mul "n" "w")) "n") "w") "eta"))
          (.add (.clog2 "n") (.add (.clog2 "w") (.clog2 "eta")))).eval 0 (CBD.env ps) + 1) ∧
      (Size.add (.mul (.add (.add (.mul "n" "eta") (.mul "n" "w")) "n")
          (.add (.add (.add (.add (.mul "n" "eta") (.mul "n" "w")) "n") "w") "eta"))
          (.add (.clog2 "n") (.add (.clog2 "w") (.clog2 "eta")))).eval 0 (CBD.env ps) ≤
        3000 * coinsSteps CBD pre 10 9 post ps := by
  obtain ⟨n, w, η, rfl⟩ := params_eq hps
  have e1 : CBD.env [n, w, η] "n" = n := rfl
  have e2 : CBD.env [n, w, η] "w" = w := rfl
  have e3 : CBD.env [n, w, η] "eta" = η := rfl
  simp only [Size.eval, e1, e2, e3]
  have cw := clog_le_size w; have ce := clog_le_size η
  have sw := size_le_clog w; have se := size_le_clog η
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨h1, h2⟩ := steps_zero w η
    simp only [zero_mul, zero_add, Nat.clog_zero_right]
    constructor <;> omega
  · obtain ⟨h1, h2⟩ := steps_pos hn.ne' w η
    obtain ⟨m1, m2, m3, m4, m5⟩ := le_mu n w η
    have hnw : w ≤ n * w := Nat.le_mul_of_pos_left w hn
    have hnη : η ≤ n * η := Nat.le_mul_of_pos_left η hn
    have hηη : n * (η + η) = n * η + n * η := by ring
    have cn := clog_le_size n; have sn := size_le_self n
    have sw' := size_le_self w; have se' := size_le_self η
    refine tight_arith n w η (mu n w η) (n * η + n * w + n) (n * η + n * w + n + w + η) _
      (bigL n w η) (2 * bigL n w η + 4 + tmplTime w η (bigL n w η))
      (2 * mu n w η + 4 + sampleTime w η (mu n w η)) hn (by ring) rfl (by omega)
      (by simp only [mu]; omega) (by omega) rfl (sample_lo _ _ _) (sample_hi _ _ _)
      (tmpl_hi _ _ _) ?_ h1 _ (by omega)
    refine h2.trans ?_
    simp only [preTime]
    have : 3 * (20 * bigL n w η * (bigL n w η + 1)) = 60 * (bigL n w η * (bigL n w η + 1)) := by
      ring
    omega

end CBDTM

/-- **`CBD` on column primitives**, `Θ((n η + n w + n)(n η + n w + n + w + η) + log n + log w +
log η)` steps. -/
def CBD.tm : Circuit.Impl CBD :=
  coinsImpl CBD CBD.shaped CBDTM.pre 10 9 CBDTM.post
    (.add (.mul (.add (.add (.mul "n" "eta") (.mul "n" "w")) "n")
      (.add (.add (.add (.add (.mul "n" "eta") (.mul "n" "w")) "n") "w") "eta"))
      (.add (.clog2 "n") (.add (.clog2 "w") (.clog2 "eta"))))
    CBDTM.implements (by decide)
    ⟨3000, by norm_num, CBDTM.tight⟩

end SigabaNeo.Lattices.PKE.Regev
