import SigabaNeoStd.Circuit.Ops.BlockShapes
import SigabaNeoStd.Circuit.Ops.Blocks
import SigabaNeoStd.Circuit.Ops.Mux
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `Mask` on column primitives

Four tapes: `0` `n`, `1` `w`, `2` the bit `c`, `3` the word `x` of `n w` bits. The machine first
reads tape `3`. If it is blank (`n w = 0`) a program on the tapes `2`, `3` alone clears them: a
constant number of steps, the parameter tapes untouched. Otherwise the program `prog` copies the
word to tape `0`, then a branch on the bit `c` keeps it or overwrites it with zeros (both branches
are the same primitive up to its digit operation, so the time does not depend on `c`), clears the
other tapes, and `relay` moves the result to tape `2`. With `n, w ≥ 1` the parameter words are
shorter than `n w`, so the time is `Θ(n w)`.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace MaskTM

def keepA : DigitOp := fun x _ _ => (x, false)
def zeroOp : DigitOp := fun _ _ _ => (false, false)

theorem carryOp_keepA : ∀ xs ys : List Bool, (carryOp keepA xs ys).2 = xs
  | [], _ => rfl
  | x :: xs, ys => by simp [carryOp, keepA, carryOp_keepA xs]

theorem carryOp_zeroOp : ∀ xs ys : List Bool,
    (carryOp zeroOp xs ys).2 = List.replicate xs.length false
  | [], _ => rfl
  | x :: xs, ys => by simp [carryOp, zeroOp, carryOp_zeroOp xs, List.replicate_succ]

/-- Copy `x` to tape `0`, then keep it or zero it: a balanced branch. -/
def sel : Prog 4 :=
  .seq (.prim (.copy 0 3)) (.ifBit 2 (.prim (.carry keepA 0 3)) (.prim (.carry zeroOp 0 3)))

def fin : Prog 4 := line (.clear 1) [.clear 2, .clear 3]

def prog : Prog 4 := .seq sel fin

theorem wf : prog.WF := ⟨⟨trivial, trivial, trivial⟩, wf_line _ _⟩
theorem coinFree : prog.CoinFree := rfl

theorem obp : ObP ∅ prog :=
  .seq (.seq (ObP.prim' (by decide)) (.ifBitX 2 (ObP.prim' (by decide)) (ObP.prim' (by decide))
    (crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl (by simp) (by simp)))) (obp_line _ _)

theorem run_prog (A0 A1 A : List Bool) (c : Bool) :
    run prog (ofList [A0, A1, [c], A] : Tape.Store 4) =
      ofList [if c then A else List.replicate A.length false] := by
  funext i
  cases c <;> fin_cases i <;> simp [prog, sel, fin, line, run_ifBit, run_prim, Prim.apply, ofList,
    hd, carryOp_keepA, carryOp_zeroOp]

theorem fit_of_length {n : ℕ} {xs : List ℕ} (h : xs.length = n) : fit n xs = xs := by
  simp [fit, ← h]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Mask.Admissible ps xs) :
    ∃ n w c a, ps = [n, w] ∧ xs = [[c], a] ∧ c < 2 ∧ a.length = n ∧ ∀ x ∈ a, x < 2 ^ w := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, w], [cc, a], _, _ =>
    simp only [Mask, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval] at hsh
    obtain ⟨⟨hc, hc'⟩, ⟨ha, ha'⟩⟩ := hsh
    match cc, hc with
    | [c], _ =>
      refine ⟨n, w, c, a, rfl, rfl, by simpa using hc', ?_, ?_⟩
      · simpa [Component.env, List.lookup] using ha
      · simpa [Component.env, List.lookup] using ha'

theorem inputStore_eq (n w c : ℕ) (a : List ℕ) :
    Mask.inputStore 4 [n, w] [[c], a] =
      ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w, Component.bitsBE 1 c,
        a.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Mask, pt, Size.eval, Component.env, List.lookup]

theorem flatMap_zeros (n w : ℕ) :
    (List.replicate n 0).flatMap (Component.bitsBE w) = List.replicate (n * w) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm (n * w),
      List.replicate_add]
    congr 1
    have : (Nat.testBit 0) = fun _ => false := funext Nat.zero_testBit
    simp [Component.bitsBE, this, List.map_const']

theorem map_mod_of_lt {w : ℕ} {a : List ℕ} (h : ∀ x ∈ a, x < 2 ^ w) : a.map (· % 2 ^ w) = a := by
  conv_rhs => rw [← List.map_id a]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)

theorem outputStore_eq (n w : ℕ) (y : List ℕ) :
    Mask.outputStore 4 [n, w] [y] = ofList [[], [], y.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore, Component.words, Mask, pt, Size.eval, Component.env, List.lookup]

theorem run_prog_out (n w c : ℕ) (a : List ℕ) (hc : c < 2) (ha : a.length = n)
    (ha' : ∀ x ∈ a, x < 2 ^ w) :
    run prog (Mask.inputStore 4 [n, w] [[c], a]) =
      Mask.outputStore0 4 [n, w] (Mask.meaning [n, w] [[c], a] []) := by
  rw [inputStore_eq, bitsBE_one hc, run_prog]
  have hl : (a.flatMap (Component.bitsBE w)).length = n * w := by
    simp [List.length_flatMap, Component.length_bitsBE, ha, List.sum_replicate]
  have e : Mask.meaning [n, w] [[c], a] [] = [if c = 0 then zeros n else a] := by
    simp only [Mask, elem, port, par, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons,
      fit_of_length ha, map_mod_of_lt ha']
  rw [e, hl]
  funext i
  by_cases hc0 : c = 0
  · subst hc0
    fin_cases i <;> simp [Component.outputStore0, Component.words, Mask, pt, Size.eval, Component.env, List.lookup,
      zeros, flatMap_zeros]
  · have : (c != 0) = true := by simpa using hc0
    fin_cases i <;> simp [Component.outputStore0, Component.words, Mask, pt, Size.eval, Component.env, List.lookup,
      hc0, this]

/-! ### The gated machine -/

/-- Clear the tapes `c` and `x`. -/
def triv : Prog 2 := line (.clear 0) [.clear 1]

def eT : Fin 2 ↪ Fin 4 := ⟨fun j => ⟨j.val + 2, by omega⟩, fun a b h => by
  simp only [Fin.mk.injEq] at h; exact Fin.ext (by omega)⟩

theorem eT0 : eT 0 = 2 := rfl
theorem eT1 : eT 1 = 3 := rfl

noncomputable def tm : MultiTapeTM 4 Bool (Option ((relay Mask prog).State ⊕ triv.State)) :=
  MultiTapeTM.branch 3 (detP (relay Mask prog)) ((detP triv).extendTapes eT)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 * par ps 1 = 0 then exactTime triv (fun j => canon Mask 4 ps (eT j)) + 1
  else exactTime (relay Mask prog) (canon Mask 4 ps) + 1

theorem implements : (toComponent (MultiTapePTM.ofDeterministic tm : PM 4 _)).Implements Mask steps := by
  refine implements_det tm Mask steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨n, w, c, a, rfl, rfl, hc, ha, ha'⟩ := admissible hx
  have hl : (a.flatMap (Component.bitsBE w)).length = n * w := by
    simp [List.length_flatMap, Component.length_bitsBE, ha, List.sum_replicate]
  have h3 : Mask.inputStore 4 [n, w] [[c], a] 3 = a.flatMap (Component.bitsBE w) := by
    rw [inputStore_eq]; rfl
  by_cases h0 : n * w = 0
  · have hb : Mask.inputStore 4 [n, w] [[c], a] 3 = [] := by
      rw [h3]; exact List.eq_nil_of_length_eq_zero (by rw [hl, h0])
    refine ⟨place eT (Mask.inputStore 4 [n, w] [[c], a])
      (run triv (fun j => Mask.inputStore 4 [n, w] [[c], a] (eT j))), ?_, ?_⟩
    · rw [show steps [n, w] = exactTime triv (fun j => canon Mask 4 [n, w] (eT j)) + 1 by
        simp [steps, par, h0]]
      exact detRun_branch_eq (tm₁ := detP (relay Mask prog)) hb
        (detRun_obl eT triv (wf_line _ _) (coinFree_line _ _) (obl_line _ _)
          (sameLens_inputStore_canon Mask hx))
    · intro i hi
      have hy : Mask.meaning [n, w] [[c], a] [] = [if c = 0 then zeros n else a] := by
        simp only [Mask, elem, port, par, List.getD_cons_zero, List.getD_cons_succ,
          List.headD_cons, fit_of_length ha, map_mod_of_lt ha']
      have hz : (if c = 0 then zeros n else a).flatMap (Component.bitsBE w) = [] := by
        split_ifs
        · simp only [zeros, flatMap_zeros, h0, List.replicate_zero]
        · exact List.eq_nil_of_length_eq_zero (by rw [hl, h0])
      have hi' : i = eT 0 ∨ i = eT 1 := by
        rcases i with ⟨i, hi4⟩
        simp only [List.length_cons, List.length_nil] at hi
        interval_cases i
        · exact Or.inl rfl
        · exact Or.inr rfl
      rw [hy, outputStore_eq, hz]
      rcases hi' with rfl | rfl <;> rw [place_apply_embed] <;>
        simp [triv, line, run_prim, Prim.apply, eT0, eT1, ofList]
  · refine ⟨run (relay Mask prog) (Mask.inputStore 4 [n, w] [[c], a]), ?_, fun i hi => ?_⟩
    · have hb : Mask.inputStore 4 [n, w] [[c], a] 3 ≠ [] := by
        rw [h3]; intro h; have := congrArg List.length h; simp only [hl] at this; simp_all
      rw [show steps [n, w] = exactTime (relay Mask prog) (canon Mask 4 [n, w]) + 1 by
        simp [steps, par, h0]]
      exact detRun_branch_ne (tm₂ := (detP triv).extendTapes eT) hb
        (detRun_relay Mask prog wf coinFree (P := ∅) (by simp) obp hx)
    · exact run_relay_agree Mask (by decide) prog rfl _ _ (run_prog_out n w c a hc ha ha') i hi

/-! ### Running time -/

/-- The longest word at the start. -/
def M (n w : ℕ) : ℕ := max (max (Nat.size n) (Nat.size w)) (max (n * w) 1)

theorem canon_eq (n w : ℕ) :
    canon Mask 4 [n, w] =
      ofList [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w, Component.bitsBE 1 0,
        (List.replicate n 0).flatMap (Component.bitsBE w)] := by
  rw [canon, show Mask.zeroInputs [n, w] = [[0], List.replicate n 0] by
    simp [Component.zeroInputs, Mask, pt, Component.env, Size.eval], inputStore_eq]

theorem maxLen4 (A0 A1 A2 A3 : List Bool) :
    maxLen (ofList [A0, A1, A2, A3] : Tape.Store 4) =
      max (max A0.length A1.length) (max A2.length A3.length) := by
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · have h0 := le_maxLen_ofList (k := 4) [A0, A1, A2, A3] 0
    have h1 := le_maxLen_ofList (k := 4) [A0, A1, A2, A3] 1
    have h2 := le_maxLen_ofList (k := 4) [A0, A1, A2, A3] 2
    have h3 := le_maxLen_ofList (k := 4) [A0, A1, A2, A3] 3
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ] at h0 h1 h2
    change A3.length ≤ _ at h3
    omega

theorem maxLen_canon (n w : ℕ) : maxLen (canon Mask 4 [n, w]) = M n w := by
  rw [canon_eq, maxLen4, flatMap_zeros]
  rw [List.length_replicate, Component.length_bitsBE, Component.length_bitsBE, Component.length_bitsBE, M]
  omega

theorem steps_bounds (n w : ℕ) :
    2 * M n w + 3 ≤ exactTime prog (canon Mask 4 [n, w]) ∧
      exactTime prog (canon Mask 4 [n, w]) ≤ 30 * M n w + 60 := by
  constructor
  · have h1 := le_exactTime_seq_left sel fin (canon Mask 4 [n, w])
    have h2 := le_exactTime_seq_left (.prim (.copy 0 3))
      (.ifBit 2 (.prim (.carry keepA 0 3)) (.prim (.carry zeroOp 0 3))) (canon Mask 4 [n, w])
    rw [exactTime_prim, maxLen_canon] at h2
    exact le_trans (by simp only [Prim.pad]; omega) (h2.trans h1)
  · refine (exactTime_le_timeBound prog coinFree _ _ (maxLen_canon n w).le).trans ?_
    simp [prog, sel, fin, line, timeBound, lenBound, Prim.pad, Prim.grow]
    omega

theorem triv_le (s : Tape.Store 2) (hs : maxLen s ≤ 1) : exactTime triv s ≤ 20 :=
  (exactTime_line_le _ _ s hs).trans (by norm_num)

theorem maxLen_view (n w : ℕ) (h0 : n * w = 0) :
    maxLen (fun j => canon Mask 4 [n, w] (eT j)) ≤ 1 := by
  refine (maxLen_le_iff _ _).mpr fun j => ?_
  rw [canon_eq]
  fin_cases j
  · simp [eT0, ofList, Component.length_bitsBE]
  · simp [eT1, ofList, flatMap_zeros, h0]

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = Mask.params.length →
    steps ps ≤ C * ((Size.mul "n" "w").eval 0 (Mask.env ps) + 1) ∧
      (Size.mul "n" "w").eval 0 (Mask.env ps) ≤ C * steps ps := by
  refine tight_split Mask _ steps (fun ps => par ps 0 * par ps 1 = 0) 21 (fun ps hps h0 => ?_)
    ⟨300, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [n, w], _ =>
      have e1 : Mask.env [n, w] "n" = n := rfl
      have e2 : Mask.env [n, w] "w" = w := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, Size.eval,
        e1, e2]
      have := triv_le _ (maxLen_view n w h0)
      refine ⟨by omega, ?_⟩
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> simp [h]
  · match ps, hps with
    | [n, w], _ =>
      have e1 : Mask.env [n, w] "n" = n := rfl
      have e2 : Mask.env [n, w] "w" = w := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, Size.eval,
        e1, e2]
      have hr := relay_bounds Mask (p := prog) rfl (canon Mask 4 [n, w])
      have h := steps_bounds n w
      have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hsn : Nat.size n ≤ n * w := (size_le_self n).trans (Nat.le_mul_of_pos_right n hw)
      have hsw : Nat.size w ≤ n * w := (size_le_self w).trans (Nat.le_mul_of_pos_left w hn)
      have hM : M n w ≤ n * w := by simp only [M]; omega
      have hM' : n * w ≤ M n w := by simp only [M]; omega
      rw [show Mask.outputs.length = 1 from rfl] at hr
      constructor <;> omega

end MaskTM

/-- **`Mask` on column primitives**: `Θ(n w)` steps, a constant number when `n w = 0`. -/
noncomputable def Mask.tm : Impl Mask where
  label := "tm"
  cost := .mul "n" "w"
  steps := MaskTM.steps
  size := 6 * Fintype.card (Option ((relay Mask MaskTM.prog).State ⊕ MaskTM.triv.State)) * 3 ^ 4 *
    ComponentMachine.entryBits 4 (Fintype.card (Option ((relay Mask MaskTM.prog).State ⊕
      MaskTM.triv.State)))
  shaped := Mask.shaped
  machine := ⟨_, MaskTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := MaskTM.tight

end SigabaNeo.Circuit.Ops
