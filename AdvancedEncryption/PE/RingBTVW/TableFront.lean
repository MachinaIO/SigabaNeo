import PE.RingBTVW.TableRows
import PE.RingBTVW.LayerExpressive
import SigabaNeoStd.Machines.Prog.FamilyCost

/-!
# From a table word to a predicate word

The algorithms of the scheme take the table word of a growing branching program
(`Growing.tableWord`). Before anything else they rewrite it into the gate word that the
register evaluator reads (`predicateWord`): `prep` maps a canonical table word to the predicate
word of its program, and every other word to a fixed word `junk` longer than `predicateBound`,
which every later stage rejects.

`prepP` computes `prep` on one tape with two blank scratch tapes, without loops: it re-encodes
the decoded rows (`tableBlocks`), compares the result with the input, and on a match emits the
predicate word block by block (`predBlocks`), each block depending on one row only.
-/

namespace AdvancedEncryption.RingBTVW.TableFront

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices.Algo PE.BranchingProgram
  PE.BranchingProgram.Growing LayerProgram TableRows

/-! ### The predicate word, block by block -/

section Blocks

variable {S : ℕ} (hS : 0 < S)

/-- The blocks of the predicate word of the program decoded from a word. -/
def predBlocks : ℕ → List Block
  | 0 => [(0, 1, fun r => predicateWord hS (n := 0) (r.headD false))]
  | t+1 => [(t * rowWidth S, 2 ^ tableAddress S,
        fun r => clampWord 0 (finalG (Fin.last t) (rowOut (S := S) r)))] ++
      (List.finRange t).reverse.map (fun j => (j.val * rowWidth S, rowWidth S,
        fun r => clampWord (1 + (t - j.val)*(S*1020)) (layerBlock 1 t j.val j.castSucc (rowStep hS r)))) ++
      [(0, 0, fun _ => tailWord S t)]

theorem blocksWord_predBlocks (n : ℕ) (C : List Bool) :
    blocksWord (predBlocks hS n) C = predicateWord hS (decode hS n C) := by
  cases n with
  | zero => simp [predBlocks, blocksWord, decode]
  | succ t =>
    rw [predicateWord_blocks]
    simp only [predBlocks, blocksWord, List.flatMap_append, List.flatMap_map,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, decode, decodeLayers]

theorem predBlocks_bounds (n : ℕ) :
    ∀ e ∈ predBlocks hS n, e.1 ≤ n * rowWidth S ∧ e.2.1 ≤ rowWidth S + 2 ^ tableAddress S ∧
      ∀ r, r.length = e.2.1 → (e.2.2 r).length ≤ predicateBound S n := by
  intro e he
  refine ⟨?_, ?_, fun r hr => ?_⟩
  · cases n with
    | zero => simp [predBlocks] at he; subst he; simp
    | succ t =>
      simp only [predBlocks, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_reverse] at he
      rcases he with (rfl | ⟨j, _, rfl⟩) | rfl
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.mul_le_mul_right _ (by omega)
      · exact Nat.zero_le _
  · have one := Nat.one_le_two_pow (n := tableAddress S)
    cases n with
    | zero => simp [predBlocks] at he; subst he; simp; omega
    | succ t =>
      simp only [predBlocks, List.mem_append, List.mem_singleton, List.mem_map,
        List.mem_reverse] at he
      rcases he with (rfl | ⟨j, _, rfl⟩) | rfl <;> dsimp only <;> omega
  · let C := List.replicate e.1 false ++ r
    have read : readBits e.2.1 (C.drop e.1) = r := by
      rw [List.drop_left' (by simp), readBits_of_le hr.ge, ← hr, List.take_length]
    have h := length_le_blocksWord he C
    rw [read, blocksWord_predBlocks] at h
    exact h.trans (predicateWord_bound hS _)

end Blocks

/-! ### The rewriting of words -/

/-- The word that every stage rejects: one bit longer than `predicateBound`. -/
def junk (S n : ℕ) : List Bool := List.replicate (predicateBound S n + 1) true

/-- A canonical table word becomes the predicate word of its program; every other word becomes
`junk`. -/
def prep (S n : ℕ) (C : List Bool) : List Bool :=
  if h : 0 < S then
    if tableWord h n (decode h n C) = C then predicateWord h (decode h n C) else junk S n
  else junk S n

section Prep

variable {S : ℕ} (hS : 0 < S)

theorem prep_tableWord (n : ℕ) (F : Growing.Program S n) :
    prep S n (tableWord hS n F) = predicateWord hS F := by
  simp [prep, hS, decode_tableWord]

theorem prep_of_not_canonical {n : ℕ} {C : List Bool} (h : ¬ ∃ F, tableWord hS n F = C) :
    prep S n C = junk S n := by
  rw [← canonical_iff hS] at h
  simp [prep, hS, h]

theorem length_junk (S n : ℕ) : (junk S n).length = predicateBound S n + 1 := by
  simp [junk]

/-- The rewritten word fits the evaluator's bound exactly for canonical words. -/
theorem prep_fits_iff (n : ℕ) (C : List Bool) :
    (prep S n C).length ≤ predicateBound S n ↔ ∃ F, tableWord hS n F = C := by
  by_cases h : ∃ F, tableWord hS n F = C
  · obtain ⟨F, rfl⟩ := h
    rw [prep_tableWord]
    exact ⟨fun _ => ⟨F, rfl⟩, fun _ => predicateWord_bound hS F⟩
  · rw [prep_of_not_canonical hS h, length_junk]
    exact ⟨fun h' => by omega, fun h' => (h h').elim⟩

theorem tableAddress_le (S : ℕ) (hS : 0 < S) : 2 ^ tableAddress S ≤ 512 * S := by
  have pos : 0 < tableAddress S := Nat.clog_pos (by decide) (by omega)
  have lt := Nat.pow_pred_clog_lt_self (b := 2) (x := S*256) (by decide) (by omega)
  change 2 ^ (tableAddress S).pred < _ at lt
  obtain ⟨c, hc⟩ : ∃ c, tableAddress S = c + 1 := ⟨_, (Nat.succ_pred_eq_of_pos pos).symm⟩
  rw [hc] at lt ⊢
  simp only [Nat.pred_succ, pow_succ] at lt ⊢
  omega

theorem rowWidth_le (S : ℕ) (hS : 0 < S) : rowWidth S ≤ (512 * S)^2 := by
  have h := tableAddress_le S hS
  have hb : tableAddress S ≤ 2 ^ tableAddress S := (Nat.lt_two_pow_self).le
  unfold rowWidth
  rw [sq]
  exact Nat.mul_le_mul h (hb.trans h)

/-- Table words are shorter than predicate words may be. -/
theorem tableWord_length_le (n : ℕ) (F : Growing.Program S n) :
    (tableWord hS n F).length ≤ predicateBound S n := by
  cases n with
  | zero => change 1 ≤ predicateBound S 0; simp [predicateBound, gateBound]
  | succ t =>
    have hl : (tableWord hS (t+1) F).length =
        t * 2 ^ tableAddress S * tableAddress S + 2 ^ tableAddress S :=
      layerTableWord_length hS (t := t) F
    rw [hl, Nat.mul_assoc]
    have hw := rowWidth_le S hS
    have ha := tableAddress_le S hS
    change t * rowWidth S + _ ≤ _
    unfold predicateBound gateBound
    have h1 : t * rowWidth S + 2 ^ tableAddress S ≤ (t+1) * (512 * S)^2 := by
      have := Nat.mul_le_mul_left t hw
      have : 512 * S ≤ (512 * S)^2 := Nat.le_self_pow (by decide) _
      rw [Nat.succ_mul]; omega
    have h2 : (t+1) * (512 * S)^2 ≤ ((t+1) * (S*1020))^2 := by
      have e : ((t+1) * (S*1020))^2 = ((t+1)*(t+1)) * (S*1020)^2 := by ring
      rw [e]
      exact Nat.mul_le_mul (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.pow_le_pow_left (by omega) 2)
    have h3 : ((t+1) * (S*1020))^2 ≤ (5 + (t + 1) * (S * 1020)) *
        (2 * (8 * (t + 1) + (5 + (t + 1) * (S * 1020))) + 2) := by
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega

include hS in
theorem length_le_of_prep_fits {n : ℕ} {C : List Bool}
    (h : (prep S n C).length ≤ predicateBound S n) : C.length ≤ predicateBound S n := by
  obtain ⟨F, rfl⟩ := (prep_fits_iff hS n C).1 h
  exact tableWord_length_le hS n F

include hS in
theorem prep_long {n : ℕ} {C : List Bool} (h : predicateBound S n < C.length) :
    predicateBound S n < (prep S n C).length := by
  by_contra h'
  have := length_le_of_prep_fits hS (Nat.le_of_not_lt h')
  omega

theorem not_canonical_of_long {n : ℕ} {C : List Bool} (h : predicateBound S n < C.length) :
    ¬ ∃ F, tableWord hS n F = C := by
  rintro ⟨F, rfl⟩
  exact absurd (tableWord_length_le hS n F) (by omega)

end Prep

/-! ### The program -/

/-- Rewrite tape `q` by `prep`, with the blank scratch tapes `a` and `b`. -/
def prepP {k : ℕ} (S n : ℕ) (q a b : Fin k) : Prog k :=
  if h : 0 < S then
    .seq (stages a q b (tableBlocks h n)) <| .seq (.prim (.eq a q a)) <|
      .ifBit a
        (.seq (.prim (.clear a)) <| .seq (stages b q a (predBlocks h n)) <|
          .seq (.prim (.copy q b)) (.prim (.clear b)))
        (.seq (.prim (.clear a)) <| .seq (.prim (.clear q)) (appW q (junk S n)))
  else .seq (.prim (.clear q)) (appW q (junk S n))

section Run

variable {k : ℕ} {q a b : Fin k}

theorem run_prepP (S n : ℕ) (hqa : q ≠ a) (hqb : q ≠ b) (hab : a ≠ b) (s : Store k)
    (ha : s a = []) (hb : s b = []) :
    (prepP S n q a b).run s = Function.update s q (prep S n (s q)) := by
  by_cases hS : 0 < S
  · rw [prepP, prep, dif_pos hS, dif_pos hS, run_seq, run_stages hab hqb hqa _ s hb, run_seq]
    simp only [run_prim, Prim.apply, Function.update_self, Function.update_of_ne hqa, ha,
      List.nil_append, blocksWord_tableBlocks, run_ifBit, hd, List.headD_cons]
    by_cases canon : tableWord hS n (decode hS n (s q)) = s q
    · rw [if_pos canon]
      simp only [canon, decide_true, ite_true, run_seq, run_prim, Prim.apply, Function.update_idem]
      have hs : Function.update s a [] = s := by rw [← ha]; exact Function.update_eq_self a s
      rw [hs, run_stages (Ne.symm hab) hqa hqb _ s ha]
      simp only [Function.update_self, hb, List.nil_append, blocksWord_predBlocks]
      funext j
      by_cases hj : j = b
      · subst j; simp [Function.update_of_ne (Ne.symm hqb), hb]
      · by_cases hjq : j = q
        · subst j; simp [Function.update_of_ne hqb]
        · simp [Function.update_of_ne hj, Function.update_of_ne hjq]
    · rw [if_neg canon]
      simp only [canon, decide_false, Bool.false_eq_true, ite_false, run_seq, run_prim, Prim.apply,
        Function.update_idem, run_appW, Function.update_self, List.nil_append]
      funext j
      by_cases hjq : j = q
      · subst j; simp [Function.update_of_ne hqa]
      · by_cases hja : j = a
        · subst j; simp [Function.update_of_ne (Ne.symm hqa), ha]
        · simp [Function.update_of_ne hjq, Function.update_of_ne hja]
  · rw [prepP, prep, dif_neg hS, dif_neg hS]
    simp [run_appW]

theorem prepP_wf (S n : ℕ) : (prepP (k := k) S n q a b).WF := by
  unfold prepP
  split_ifs
  · exact ⟨stages_wf .., trivial, ⟨trivial, stages_wf .., trivial, trivial⟩, trivial, trivial,
      appW_wf ..⟩
  · exact ⟨trivial, appW_wf ..⟩

theorem prepP_coinFree (S n : ℕ) : (prepP (k := k) S n q a b).CoinFree := by
  unfold prepP
  split_ifs
  · have h₁ := stages_coinFree a q b (tableBlocks ‹_› n)
    have h₂ := stages_coinFree b q a (predBlocks ‹_› n)
    have h₃ := appW_coinFree q (junk S n)
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at *
    simp [h₁, h₂, h₃]
  · have h₃ := appW_coinFree q (junk S n)
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at *
    simp [h₃]

theorem prepP_loopFree (S n : ℕ) : (prepP (k := k) S n q a b).LoopFree := by
  unfold prepP
  split_ifs
  · exact ⟨stages_loopFree .., trivial, ⟨trivial, stages_loopFree .., trivial, trivial⟩, trivial,
      trivial, appW_loopFree ..⟩
  · exact ⟨trivial, appW_loopFree ..⟩

/-- The instructions of `prepP`: a constant number of row dispatches (exponential only in the
fixed row width) per row, each emitting at most `predicateBound` bits. -/
def prepCount (S n : ℕ) : ℕ :=
  (n+2) * (n * rowWidth S + 2 ^ (rowWidth S + 2 ^ tableAddress S) *
    (rowWidth S + 2 ^ tableAddress S + predicateBound S n + 4)) + 1

theorem prepP_pcount (S n : ℕ) :
    (prepP (k := k) S n q a b).pcount ≤ 2 * prepCount S n + predicateBound S n + 10 := by
  unfold prepP
  split_ifs with hS
  · have one : 1 ≤ 2 ^ tableAddress S := Nat.one_le_two_pow
    have t₁ := pcount_stages_le a q b (D := n * rowWidth S) (m := rowWidth S + 2 ^ tableAddress S)
      (P := rowWidth S + 2 ^ tableAddress S + predicateBound S n) (tableBlocks hS n) (by
        intro e he
        obtain ⟨h₁, h₂, h₃⟩ := tableBlocks_bounds hS n e he
        exact ⟨h₁, h₂, fun r _ => (h₃ r).trans (Nat.le_add_right ..)⟩)
    have t₂ := pcount_stages_le b q a (D := n * rowWidth S) (m := rowWidth S + 2 ^ tableAddress S)
      (P := rowWidth S + 2 ^ tableAddress S + predicateBound S n) (predBlocks hS n) (by
        intro e he
        obtain ⟨h₁, h₂, h₃⟩ := predBlocks_bounds hS n e he
        exact ⟨h₁, h₂, fun r hr => (h₃ r hr).trans (Nat.le_add_left ..)⟩)
    have l₁ : (tableBlocks hS n).length ≤ n + 2 := by rw [length_tableBlocks]; omega
    have l₂ : (predBlocks hS n).length ≤ n + 2 := by
      cases n <;> simp [predBlocks]
    simp only [pcount, pcount_appW, length_junk]
    have m₁ := Nat.mul_le_mul_right (n * rowWidth S + 2 ^ (rowWidth S + 2 ^ tableAddress S) *
      (rowWidth S + 2 ^ tableAddress S + predicateBound S n + 4)) l₁
    have m₂ := Nat.mul_le_mul_right (n * rowWidth S + 2 ^ (rowWidth S + 2 ^ tableAddress S) *
      (rowWidth S + 2 ^ tableAddress S + predicateBound S n + 4)) l₂
    unfold prepCount
    omega
  · simp only [pcount, pcount_appW, length_junk]
    omega

/-- The bound on the instructions of `prepP`. -/
def prepBound (S n : ℕ) : ℕ := 2 * prepCount S n + predicateBound S n + 10

theorem prepP_pcount_le (S n : ℕ) : (prepP (k := k) S n q a b).pcount ≤ prepBound S n :=
  prepP_pcount S n

end Run

theorem predicateBound_degree (S : ℕ) : PolyCost (predicateBound S) 2 := by
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have g : PolyCost (gateBound S) 1 := by
    unfold gateBound
    exact ((PolyCost.const 5).add (idx.mul (PolyCost.const (S*1020)))).mono fun n => by simp
  unfold predicateBound
  exact (g.mul (((PolyCost.const 2).mul (((PolyCost.const 8).mul idx).add g)).add
    (PolyCost.const 2))).mono fun n => by simp

theorem prepBound_degree (S : ℕ) : PolyCost (prepBound S) 3 := by
  have idx : PolyCost (fun n : ℕ => n) 1 := PolyCost.index
  have pb := predicateBound_degree S
  have count : PolyCost (prepCount S) 3 := by
    unfold prepCount
    exact (((idx.add (PolyCost.const 2)).mul ((idx.mul (PolyCost.const (rowWidth S))).add
      ((PolyCost.const (2 ^ (rowWidth S + 2 ^ tableAddress S))).mul
        (((PolyCost.const (rowWidth S + 2 ^ tableAddress S)).add pb).add (PolyCost.const 4))))).add
      (PolyCost.const 1)).mono fun n => le_rfl
  unfold prepBound
  exact ((((PolyCost.const 2).mul count).add pb).add (PolyCost.const 10)).weaken (by decide)
    |>.mono fun n => by simp

end AdvancedEncryption.RingBTVW.TableFront
