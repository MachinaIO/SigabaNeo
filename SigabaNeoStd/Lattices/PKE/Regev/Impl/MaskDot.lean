import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Circuit.Ops.ArithBlocks

/-!
# `MaskDot` on column primitives

`MaskDot⟨m, w⟩` computes `v = Σ_i r_i b_i + μ ⌊2^w / 2⌋ mod 2^w` for bits `r_i`, `μ`. On fifteen
tapes (`0` `m`, `1` `w`, `2` `b`, `3` `r`, `4` `μ`, then scratch tapes) the program

1. writes `1^w` on tape `7` from the binary `w` (`unaryB`), then runs a loop of `w` rounds
   (`pad`), so that the time is at least linear in `w` even when `m = 0`;
2. sets the accumulator (tape `9`) to `0^w` and copies `b` and `r` to the scratch tapes `11`, `12`,
   `13`;
3. for each `i < m` (a loop on tape `13`): reads the element `b_i` into the register (tape `10`)
   with `carry takeOp'`, adds it to the accumulator when `r_i` is set (`carry addBit`, otherwise
   the same sweep with `keepOp`), and drops the `w` bits of `b_i` (a loop on tape `14`);
4. adds `μ 2^(w-1)` (the register `μ 0…0`, again by `carry takeOp'`), moves the accumulator to
   tape `0` and clears every other tape.

The only data-dependent branch is the balanced branch on `r_i`; the tapes `1` (`w`) and `5` (a
blank scratch tape) are public, so the time depends only on `m` and `w`: `Θ(S²)` steps for
`S = m w + m + w + ⌈log₂ m⌉ + ⌈log₂ w⌉ + 1`.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.PowerOfTwo

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.ArithTM

namespace MaskDotTM

/-! ### The program -/

/-- `1^w` on tape `7`. -/
def setup : Prog 15 := unaryB 1 5 6 7 8

/-- A loop of `w` rounds. -/
def pad : Prog 15 := .seq (.prim (.copy 14 7)) (.loop 14 (.prim (.clear 8)))

/-- The accumulator `0^w`, and copies of `b` and `r`. -/
def init : Prog 15 :=
  seqs (.prim (.copy 9 7)) [.prim (.carry zeroOp 9 9), .prim (.copy 11 2), .prim (.copy 12 3),
    .prim (.copy 13 3)]

/-- Drop `w` bits of the copy of `b`. -/
def inner : Prog 15 := .loop 14 (.prim (.tail 11))

/-- Read the element, add it when `r_i` is set, prepare the inner counter. -/
def pre : Prog 15 :=
  seqs (.prim (.copy 10 7)) [.prim (.carry takeOp' 10 11),
    .ifBit 12 (.prim (.carry addBit 9 10)) (.prim (.carry keepOp 9 10)), .prim (.tail 12),
    .prim (.copy 14 7)]

/-- One element: `acc := acc + r_i b_i`. -/
def body : Prog 15 := .seq pre (.seq inner (.prim (.clear 10)))

/-- The loop over the elements. -/
def main : Prog 15 := .loop 13 body

/-- Clear the tapes `1 … 14`. -/
def clears : List (Prog 15) :=
  [.prim (.clear 1), .prim (.clear 2), .prim (.clear 3), .prim (.clear 4), .prim (.clear 5),
    .prim (.clear 6), .prim (.clear 7), .prim (.clear 8), .prim (.clear 9), .prim (.clear 10),
    .prim (.clear 11), .prim (.clear 12), .prim (.clear 13), .prim (.clear 14)]

/-- Add `μ 2^(w-1)`, move the result to tape `0`, clear the rest. -/
def fin : Prog 15 :=
  seqs (.prim (.copy 10 9)) ([.prim (.carry takeOp' 10 4), .prim (.carry addBit 9 10),
    .prim (.copy 0 9)] ++ clears)

/-- The program. -/
def prog : Prog 15 := .seq setup (.seq pad (.seq init (.seq main fin)))

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

/-- The public tapes: `w` and a blank scratch tape. -/
def P : Finset (Fin 15) := {1, 5}

theorem crossOK_branch :
    CrossOK P (.prim (.carry addBit 9 10)) (.prim (.carry keepOp 9 10)) :=
  crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl (by simp [P, Prog.Preserves, Prim.writes])
    (by simp [P, Prog.Preserves, Prim.writes])

theorem obp_pre : ObP P pre := by
  unfold pre
  simp only [seqs]
  refine .seq (.prim' (by decide)) (.seq (.prim' (by decide)) (.seq ?_ (by obp_tac)))
  exact .ifBitX _ (.prim' (by decide)) (.prim' (by decide)) crossOK_branch

theorem obp : ObP P prog := by
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_
  refine .seq (by unfold pad; obp_tac) (.seq (by unfold init; simp only [seqs]; obp_tac)
    (.seq (.loop _ (.seq obp_pre (by unfold inner; obp_tac)))
      (by unfold fin clears; simp only [seqs, List.cons_append, List.nil_append]; obp_tac)))

/-! ### Stores -/

theorem update_ofList' (l : List (List Bool)) (j : Fin 15) (v : List Bool)
    (h : j.val < l.length) :
    Function.update (ofList l : Tape.Store 15) j v = ofList (l.set j.val v) :=
  update_ofList l j v h

theorem ofList_append_nil (l : List (List Bool)) :
    (ofList (l ++ [[]]) : Tape.Store 15) = ofList l := by
  funext i
  simp only [ofList_apply]
  rcases Nat.lt_or_ge i.val l.length with h | h
  · rw [List.getD_append _ _ _ _ h]
  · rw [List.getD_append_right _ _ _ _ h, List.getD_eq_default l _ h]
    cases i.val - l.length <;> simp

/-- The store with the words `l` on its first tapes, all fifteen given. -/
abbrev S15 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 : List Bool) : Tape.Store 15 :=
  ofList [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14]

theorem run_inner (X : Tape.Store 15) :
    run inner X = Function.update (Function.update X 11 ((X 11).drop (X 14).length)) 14 [] := by
  have h := run_loop_of_step (σ := ℕ) 14 (.prim (.tail 11))
    (fun j => Function.update X 11 ((X 11).drop j)) (· + 1) (fun a w => by
      funext t
      by_cases h14 : t = 14
      · subst h14; simp [run_prim, Prim.apply]
      · by_cases h11 : t = 11
        · subst h11; simp [run_prim, Prim.apply, List.tail_drop]
        · simp [run_prim, Prim.apply, h14, h11]) (X 14) 0
  simp only [List.drop_zero, Function.update_eq_self, iterate_add_one, Nat.zero_add] at h
  exact h

theorem run_padLoop (X : Tape.Store 15) (h8 : X 8 = []) :
    run (.loop 14 (.prim (.clear 8))) X = Function.update X 14 [] := by
  have h := run_loop_of_step (σ := Unit) 14 (.prim (.clear 8)) (fun _ => X) id (fun a w => by
      funext t
      by_cases h14 : t = 14
      · subst h14; simp [run_prim, Prim.apply]
      · by_cases h8' : t = 8
        · subst h8'; simp [run_prim, Prim.apply, h8]
        · simp [run_prim, Prim.apply, h14, h8']) (X 14) ()
  simpa using h

/-- The accumulator after `a` elements. -/
def accW (w : ℕ) (bb rr : List Bool) : ℕ → List Bool
  | 0 => List.replicate w false
  | a + 1 => if hd (rr.drop a) = true then (carryOp addBit (accW w bb rr a) (ext w (bb.drop (a * w)))).2
      else accW w bb rr a

theorem length_accW (w : ℕ) (bb rr : List Bool) : ∀ a, (accW w bb rr a).length = w
  | 0 => by simp [accW]
  | a + 1 => by
    simp only [accW]
    split_ifs <;> simp [length_accW w bb rr a]

/-- The store before the round `a` of the main loop (the counter aside). -/
abbrev G (A B bb rr mb : List Bool) (a : ℕ) : Tape.Store 15 :=
  S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] (accW (bitsVal B) bb rr a) []
    (bb.drop (a * bitsVal B)) (rr.drop a) [] []

theorem run_body (A B bb rr mb : List Bool) (a : ℕ) (c : List Bool) :
    run body (Function.update (G A B bb rr mb a) 13 c) =
      Function.update (G A B bb rr mb (a + 1)) 13 c := by
  have hd' : (List.drop (a * bitsVal B) bb).drop (bitsVal B) = bb.drop ((a + 1) * bitsVal B) := by
    rw [List.drop_drop, Nat.add_mul, Nat.one_mul]
  simp only [G, S15]
  simp only [body, pre, run_seq, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply, run_ifBit,
    run_inner]
  by_cases h : hd (List.drop a rr) = true
  · simp (disch := simp) [update_ofList', h, accW, carryOp_takeOp'_eq, hd', List.tail_drop]
  · simp (disch := simp) [update_ofList', h, accW, carryOp_takeOp'_eq, hd', List.tail_drop,
      carryOp_keepOp]

/-- The result word. -/
def res (B bb rr mb : List Bool) : List Bool :=
  (carryOp addBit (accW (bitsVal B) bb rr rr.length) (ext (bitsVal B) mb)).2

theorem run_setup (A B bb rr mb : List Bool) :
    run setup (S15 A B bb rr mb [] [] [] [] [] [] [] [] [] []) =
      S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] [] := by
  rw [setup, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  simp (disch := simp) [update_ofList']

theorem run_pad (A B bb rr mb W : List Bool) :
    run pad (S15 A B bb rr mb [] [] W [] [] [] [] [] [] []) =
      S15 A B bb rr mb [] [] W [] [] [] [] [] [] [] := by
  rw [pad, run_seq, run_copy, run_padLoop _ (by simp)]
  simp (disch := simp) [update_ofList']

theorem run_init (A B bb rr mb : List Bool) :
    run init (S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] []) =
      Function.update (G A B bb rr mb 0) 13 rr := by
  simp (disch := simp) [init, update_ofList', accW, run_prim, Prim.apply, carryOp_zeroOp_snd]

theorem run_prog (A B bb rr mb : List Bool) :
    run prog (S15 A B bb rr mb [] [] [] [] [] [] [] [] [] []) = ofList [res B bb rr mb] := by
  have h4 := run_loop_of_step 13 body (G A B bb rr mb) (· + 1) (run_body A B bb rr mb) rr 0
  rw [prog, run_seq, run_setup, run_seq, run_pad, run_seq, run_init, run_seq, main, h4,
    iterate_add_one, Nat.zero_add]
  simp (disch := simp) only [fin, clears, List.cons_append, List.nil_append, run_seqs_cons,
    run_seqs_nil, run_prim, Prim.apply, G, S15, update_ofList', ofList_apply]
  funext i
  fin_cases i <;> simp [carryOp_takeOp'_eq, length_accW, res]

/-! ### Correctness -/

theorem inputStore_eq (m w : ℕ) (b r mus : List ℕ) :
    MaskDot.inputStore 15 [m, w] [b, r, mus] =
      S15 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w) (b.flatMap (Component.bitsBE w))
        (r.flatMap (Component.bitsBE 1)) (mus.flatMap (Component.bitsBE 1)) [] [] [] [] [] [] [] [] [] [] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, MaskDot, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : MaskDot.Admissible ps xs) :
    ∃ m w b r mu, ps = [m, w] ∧ xs = [b, r, [mu]] ∧ b.length = m ∧ r.length = m ∧
      (∀ y ∈ r, y < 2) ∧ mu < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [m, w], [b, r, mus], _, _ =>
    simp only [MaskDot, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨hb, -⟩, ⟨hr, hr'⟩, ⟨hmu, hmu'⟩⟩ := hsh
    simp only [Component.env, Size.eval, List.lookup, List.zip_cons_cons, List.zip_nil_right] at hb hr hmu
    simp only [Size.eval, pow_one] at hr' hmu'
    match mus, hmu with
    | [mu], _ => exact ⟨m, w, b, r, mu, rfl, rfl, by simpa using hb, by simpa using hr, hr',
        hmu' mu (by simp)⟩

theorem sumRange_succ (a : ℕ) (f : ℕ → ℕ) : sumRange (a + 1) f = sumRange a f + f a := by
  simp [sumRange, List.range_succ]

theorem accW_val {w : ℕ} {b r : List ℕ} (hr : ∀ y ∈ r, y < 2) (hb : b.length = r.length) :
    ∀ a ≤ r.length, bitsVal (accW w (b.flatMap (Component.bitsBE w)) (natsToBits r) a) =
      sumRange a (fun i => r.getD i 0 * b.getD i 0) % 2 ^ w
  | 0, _ => by simp [accW, bitsVal_replicate_false, sumRange]
  | a + 1, ha => by
    have ih := accW_val (w := w) hr hb a (by omega)
    have hra : r.getD a 0 < 2 := by
      rw [List.getD_eq_getElem _ _ (by omega)]; exact hr _ (List.getElem_mem _)
    rw [accW, hd_drop_natsToBits (by omega), ext_drop_flatMap (by omega), sumRange_succ]
    rcases Nat.lt_or_ge (r.getD a 0) 1 with h0 | h1
    · have : r.getD a 0 = 0 := by omega
      rw [this]; simp [ih]
    · have : r.getD a 0 = 1 := by omega
      simp only [this, one_ne_zero, bne_iff_ne, ne_eq, not_false_eq_true, ↓reduceIte, one_mul]
      rw [bitsVal_add _ _ (by rw [length_accW, Component.length_bitsBE]), length_accW, ih,
        bitsVal_bitsBE, ← Nat.add_mod]

theorem res_eq {m w : ℕ} {b r : List ℕ} {mu : ℕ} (hb : b.length = m) (hr : r.length = m)
    (hr' : ∀ y ∈ r, y < 2) (hmu : mu < 2) :
    res (Component.bitsBE (Nat.size w) w) (b.flatMap (Component.bitsBE w)) (r.flatMap (Component.bitsBE 1))
        ([mu].flatMap (Component.bitsBE 1)) =
      Component.bitsBE w ((sumRange m (fun i => r.getD i 0 * b.getD i 0) + mu * (2 ^ w / 2)) % 2 ^ w) := by
  rw [res, bitsVal_bitsBE_size, flatMap_bitsBE_one hr', List.flatMap_singleton, bitsBE_one hmu,
    length_natsToBits]
  refine eq_bitsBE (by simp [length_accW]) ?_
  rw [bitsVal_add _ _ (by simp [length_accW, length_ext]), length_accW,
    accW_val hr' (by omega) _ le_rfl, hr]
  rcases w with _ | n
  · simp [Nat.mod_one]
  · rw [bitsVal_ext_one, pow_succ, Nat.mul_div_cancel _ (by norm_num), Nat.add_mod,
      Nat.mod_mod, ← Nat.add_mod]
    congr 2
    interval_cases mu <;> simp

theorem implements :
    (toComponent (progM (relay MaskDot prog))).Implements MaskDot
      fun ps => exactTime (relay MaskDot prog) (canon MaskDot 15 ps) :=
  implements_prog MaskDot prog wf coinFree (P := P)
    (by intro i hi; simp [P] at hi; rcases hi with rfl | rfl <;> simp [ParamOrBlank, MaskDot])
    obp (fun _ => rfl) (by decide) fun ps xs h => by
    obtain ⟨m, w, b, r, mu, rfl, rfl, hb, hr, hr', hmu⟩ := admissible h
    rw [inputStore_eq, run_prog, res_eq hb hr hr' hmu]
    funext i
    fin_cases i <;> simp [Component.outputStore0, Component.words, MaskDot, pt, Component.env, Size.eval, List.lookup,
      par, port, elem]

/-! ### Running time -/

theorem cnt_seq (M : ℕ) (p q : Prog 15) (t : Tape.Store 15) :
    cnt M (.seq p q) t = cnt M p t + cnt M q (run p t) := rfl

theorem cnt_prim (M : ℕ) (p : Prim 15) (t : Tape.Store 15) :
    cnt M (.prim p) t = 2 * (M + p.pad) + 3 := rfl

theorem exactTime_seq' (p q : Prog 15) (t : Tape.Store 15) :
    exactTime (.seq p q) t = exactTime p t + exactTime q (run p t) := rfl

theorem cnt_pre (M : ℕ) (t : Tape.Store 15) : cnt M pre t = 5 * (2 * M + 3) + 1 := by
  simp only [pre, seqs, cnt, Prim.pad, ite_self]
  ring

theorem run_pre_14 (t : Tape.Store 15) : run pre t 14 = t 7 := by
  simp only [pre, seqs, run_seq, run_prim, Prim.apply, run_ifBit]
  split_ifs <;> simp

theorem cnt_inner_bounds (M : ℕ) (X : Tape.Store 15) :
    (X 14).length * (4 * M + 7) ≤ cnt M inner X ∧
      cnt M inner X ≤ 2 + (X 14).length * (4 * M + 7) := by
  have h := cnt_loop_uniform M 14 (.prim (.tail 11)) X (R := 2 * (M + 0) + 3) fun _ => rfl
  have e : 2 * M + 4 + (2 * (M + 0) + 3) = 4 * M + 7 := by ring
  rw [e] at h
  exact h

theorem cnt_body_bounds (M : ℕ) (t : Tape.Store 15) :
    (t 7).length * (4 * M + 7) ≤ cnt M body t ∧
      cnt M body t ≤ 6 * (2 * M + 3) + 3 + (t 7).length * (4 * M + 7) := by
  have h := cnt_inner_bounds M (run pre t)
  rw [run_pre_14] at h
  simp only [body, cnt_seq, cnt_pre]
  simp only [cnt, Prim.pad]
  omega

theorem cnt_pad_bounds (M : ℕ) (t : Tape.Store 15) :
    (t 7).length * (4 * M + 7) ≤ cnt M pad t ∧
      cnt M pad t ≤ 2 * M + 5 + (t 7).length * (4 * M + 7) := by
  have h := cnt_loop_uniform M 14 (.prim (.clear 8)) (run (.prim (.copy 14 7)) t)
    (R := 2 * (M + 0) + 3) fun _ => rfl
  have e : 2 * M + 4 + (2 * (M + 0) + 3) = 4 * M + 7 := by ring
  rw [e] at h
  simp only [run_copy, Function.update_self] at h
  simp only [pad, cnt_seq, run_copy, cnt_prim, Prim.pad]
  omega

theorem cnt_init (M : ℕ) (t : Tape.Store 15) : cnt M init t = 5 * (2 * M + 3) := by
  simp only [init, seqs, cnt, Prim.pad]
  ring

theorem cnt_fin (M : ℕ) (t : Tape.Store 15) : cnt M fin t = 18 * (2 * M + 3) := by
  simp only [fin, clears, seqs, List.cons_append, List.nil_append, cnt, Prim.pad]
  ring

theorem cnt_main_bounds (M : ℕ) (t : Tape.Store 15) :
    (t 13).length * (2 * M + 4 + (t 7).length * (4 * M + 7)) ≤ cnt M main t ∧
      cnt M main t ≤ 2 + (t 13).length *
        (2 * M + 4 + (6 * (2 * M + 3) + 3 + (t 7).length * (4 * M + 7))) := by
  refine cnt_loop_bounds M 13 body t fun j _ => ?_
  have h := cnt_body_bounds M (tailAt 13 ((roundStep 13 body)^[j] t))
  rwa [tailAt_iter_preserved (show body.CoinFree from rfl)
    (show body.Preserves 7 from preserves_of_preservesB rfl) (by decide)] at h

theorem noGrow_rest : (Prog.seq pad (.seq init (.seq main fin))).NoGrow := by decide

theorem steps_le (A B bb rr mb : List Bool) (hmb : mb.length = 1) :
    exactTime prog (S15 A B bb rr mb [] [] [] [] [] [] [] [] [] []) ≤
      20 * (B.length + bitsVal B + 1) *
          (A.length + B.length + bb.length + rr.length + 1 + bitsVal B + 1) +
        cnt (A.length + B.length + bb.length + rr.length + 1 + bitsVal B)
          (.seq pad (.seq init (.seq main fin)))
          (S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] []) := by
  set M := A.length + B.length + bb.length + rr.length + 1 + bitsVal B
  have h0 : maxLen (S15 A B bb rr mb [] [] [] [] [] [] [] [] [] [] : Tape.Store 15) ≤ M :=
    (maxLen_le_iff _ _).mpr fun i => by fin_cases i <;> simp [M, hmb] <;> omega
  have h1 : maxLen (S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] [] :
      Tape.Store 15) ≤ M :=
    (maxLen_le_iff _ _).mpr fun i => by fin_cases i <;> simp [M, hmb] <;> omega
  rw [prog, exactTime_seq', run_setup]
  refine Nat.add_le_add ?_ (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_rest _ h1))
  have hs := exactTime_le_cnt setup _ (maxLe_unaryB (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl
    rfl rfl h0 (by simp [M]))
  have hc := cnt_unaryB_le (src := 1) (rem := 5) (cnt := 6) (dst := 7) (tmp := 8) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (S15 A B bb rr mb [] [] [] [] [] [] [] [] [] [] : Tape.Store 15) rfl rfl rfl rfl M
  simp only [ofList_apply] at hc
  exact hs.trans hc

theorem cnt_rest_le (A B bb rr mb : List Bool) (M : ℕ) :
    cnt M (.seq pad (.seq init (.seq main fin)))
        (S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] []) ≤
      (2 * M + 5 + bitsVal B * (4 * M + 7)) + 5 * (2 * M + 3) +
        (2 + rr.length * (2 * M + 4 + (6 * (2 * M + 3) + 3 + bitsVal B * (4 * M + 7)))) +
        18 * (2 * M + 3) := by
  have hp := (cnt_pad_bounds M (S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] []
    [] [] [] [] [])).2
  have hm := (cnt_main_bounds M (Function.update (G A B bb rr mb 0) 13 rr)).2
  have e13 : (Function.update (G A B bb rr mb 0) 13 rr 13).length = rr.length := by simp
  have e7 : (Function.update (G A B bb rr mb 0) 13 rr 7).length = bitsVal B := by simp
  rw [e13, e7] at hm
  have e7' : ((S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] [] :
      Tape.Store 15) 7).length = bitsVal B := by simp
  rw [e7'] at hp
  simp only [cnt_seq, run_pad, run_init, cnt_init, cnt_fin]
  omega

theorem preserves_list {p : Prog 15} (h : ∀ c : Fin 15, c ∈ [0, 1, 2, 3, 4, 7] → p.preservesB c = true) :
    ∀ c ∈ ([0, 1, 2, 3, 4, 7] : List (Fin 15)), p.Preserves c :=
  fun c hc => preserves_of_preservesB (h c hc)

theorem steps_ge (A B bb rr mb : List Bool) (hmb : mb.length = 1) :
    bitsVal B * (4 * max A.length (max B.length (max bb.length (max rr.length (max 1 (bitsVal B)))))
        + 7) + 5 * (2 * max A.length (max B.length (max bb.length (max rr.length
          (max 1 (bitsVal B))))) + 3) +
      rr.length * (2 * max A.length (max B.length (max bb.length (max rr.length
        (max 1 (bitsVal B))))) + 4 + bitsVal B * (4 * max A.length (max B.length
          (max bb.length (max rr.length (max 1 (bitsVal B))))) + 7)) ≤
      exactTime prog (S15 A B bb rr mb [] [] [] [] [] [] [] [] [] []) := by
  rw [prog, exactTime_seq', run_setup, exactTime_seq', run_pad, exactTime_seq', run_init,
    exactTime_seq']
  set m0 := max A.length (max B.length (max bb.length (max rr.length (max 1 (bitsVal B)))))
  set s1 : Tape.Store 15 :=
    S15 A B bb rr mb [] [] (List.replicate (bitsVal B) true) [] [] [] [] [] [] []
  set s3 := Function.update (G A B bb rr mb 0) 13 rr
  have mp : MaxGe m0 pad s1 := (maxGe_of_preserves_list (p := pad) rfl s1 _
    (preserves_list (by decide))).mono (by simp [s1, m0, hmb])
  have mi : MaxGe m0 init s1 := (maxGe_of_preserves_list (p := init) rfl s1 _
    (preserves_list (by decide))).mono (by simp [s1, m0, hmb])
  have mm : MaxGe m0 main s3 := (maxGe_of_preserves_list (p := main) rfl s3 _
    (preserves_list (by decide))).mono (by simp [s3, m0, hmb])
  have lp := (cnt_pad_bounds m0 s1).1.trans (cnt_le_exactTime pad s1 mp)
  have li := cnt_le_exactTime init s1 mi
  have lm := (cnt_main_bounds m0 s3).1.trans (cnt_le_exactTime main s3 mm)
  have e13 : (s3 13).length = rr.length := by simp [s3]
  have e7 : (s3 7).length = bitsVal B := by simp [s3]
  have e7' : (s1 7).length = bitsVal B := by simp [s1]
  rw [e7'] at lp
  rw [e13, e7] at lm
  rw [cnt_init] at li
  omega

theorem arith_upper (S M w b m T : ℕ) (hM1 : M + 1 ≤ S + 3) (hb : b + w + 1 ≤ S + 1)
    (hm : m ≤ S) (hw : w ≤ S) (hmw : m * w ≤ S) (hS : 1 ≤ S)
    (hT : T ≤ 20 * (b + w + 1) * (M + 1) + ((2 * M + 5 + w * (4 * M + 7)) + 5 * (2 * M + 3) +
      (2 + m * (2 * M + 4 + (6 * (2 * M + 3) + 3 + w * (4 * M + 7)))) + 18 * (2 * M + 3))) :
    T ≤ 1000 * (S * S + 1) := by
  have p1 : 20 * (b + w + 1) * (M + 1) ≤ 20 * (S + 1) * (S + 3) := Nat.mul_le_mul (by omega) hM1
  have p2 : w * (4 * M + 7) ≤ S * (4 * S + 15) := Nat.mul_le_mul hw (by omega)
  have p3 : m * (2 * M + 4 + (6 * (2 * M + 3) + 3 + w * (4 * M + 7))) =
      m * (14 * M + 25) + (m * w) * (4 * M + 7) := by ring
  have p4 : m * (14 * M + 25) ≤ S * (14 * S + 53) := Nat.mul_le_mul hm (by omega)
  have p5 : (m * w) * (4 * M + 7) ≤ S * (4 * S + 15) := Nat.mul_le_mul hmw (by omega)
  nlinarith

theorem arith_lower (S m0 w m T : ℕ) (h1 : S ≤ 2 * (m * w + m + w + 1)) (h2 : S ≤ 6 * m0)
    (hT : w * (4 * m0 + 7) + 5 * (2 * m0 + 3) + m * (2 * m0 + 4 + w * (4 * m0 + 7)) ≤ T) :
    S * S ≤ 12 * T := by
  have q1 : S * S ≤ (2 * (m * w + m + w + 1)) * (6 * m0) := Nat.mul_le_mul h1 h2
  have q2 : w * m0 ≤ w * (4 * m0 + 7) := Nat.mul_le_mul_left _ (by omega)
  have q3 : m * (m0 + w * m0) ≤ m * (2 * m0 + 4 + w * (4 * m0 + 7)) :=
    Nat.mul_le_mul_left _ (by have := Nat.mul_le_mul_left w (show m0 ≤ 4 * m0 + 7 by omega); omega)
  nlinarith

theorem canon_eq (m w : ℕ) :
    canon MaskDot 15 [m, w] =
      S15 (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w)
        ((List.replicate m 0).flatMap (Component.bitsBE w)) ((List.replicate m 0).flatMap (Component.bitsBE 1))
        ([0].flatMap (Component.bitsBE 1)) [] [] [] [] [] [] [] [] [] [] := by
  rw [canon, show MaskDot.zeroInputs [m, w] = [List.replicate m 0, List.replicate m 0, [0]] by
    simp [Component.zeroInputs, MaskDot, pt, Component.env, Size.eval], inputStore_eq]

/-- The size of the problem: `m w + m + w + ⌈log₂ m⌉ + ⌈log₂ w⌉ + 1`. -/
def S (m w : ℕ) : ℕ := m * w + m + w + Nat.clog 2 m + Nat.clog 2 w + 1

theorem steps_bounds (m w : ℕ) :
    exactTime prog (canon MaskDot 15 [m, w]) ≤ 1000 * (S m w * S m w + 1) ∧
      S m w * S m w ≤ 12 * exactTime prog (canon MaskDot 15 [m, w]) := by
  rw [canon_eq]
  have hca := clog_le_size m
  have hcb := clog_le_size w
  have hsa := size_le_clog m
  have hsb := size_le_clog w
  have hcm : Nat.clog 2 m ≤ m := hca.trans (size_le_self m)
  have hcw : Nat.clog 2 w ≤ w := hcb.trans (size_le_self w)
  have hw := bitsVal_bitsBE_size w
  have hlb : ((List.replicate m 0).flatMap (Component.bitsBE w)).length = m * w := by simp
  have hlr : ((List.replicate m 0).flatMap (Component.bitsBE 1)).length = m := by simp
  have hlmu : ([0].flatMap (Component.bitsBE 1)).length = 1 := by simp
  have hmwS : m * w ≤ S m w := by simp only [S]; omega
  constructor
  · have hu := steps_le (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w)
      ((List.replicate m 0).flatMap (Component.bitsBE w)) ((List.replicate m 0).flatMap (Component.bitsBE 1))
      ([0].flatMap (Component.bitsBE 1)) hlmu
    have hr := cnt_rest_le (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w)
      ((List.replicate m 0).flatMap (Component.bitsBE w)) ((List.replicate m 0).flatMap (Component.bitsBE 1))
      ([0].flatMap (Component.bitsBE 1))
      ((Component.bitsBE (Nat.size m) m).length + (Component.bitsBE (Nat.size w) w).length +
        ((List.replicate m 0).flatMap (Component.bitsBE w)).length +
        ((List.replicate m 0).flatMap (Component.bitsBE 1)).length + 1 + bitsVal (Component.bitsBE (Nat.size w) w))
    simp only [Component.length_bitsBE, hlb, hlr, hw] at hu hr
    refine arith_upper (S m w) (Nat.size m + Nat.size w + m * w + m + 1 + w) w (Nat.size w) m _
      (by simp only [S]; omega) (by simp only [S]; omega) (by simp only [S]; omega)
      (by simp only [S]; omega) hmwS (by simp only [S]; omega) (hu.trans ?_)
    omega
  · have hl := steps_ge (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w)
      ((List.replicate m 0).flatMap (Component.bitsBE w)) ((List.replicate m 0).flatMap (Component.bitsBE 1))
      ([0].flatMap (Component.bitsBE 1)) hlmu
    simp only [Component.length_bitsBE, hlb, hlr, hw] at hl
    refine arith_lower (S m w) _ w m _ (by simp only [S]; omega) ?_ hl
    simp only [S]
    omega

end MaskDotTM

/-- **`MaskDot` on column primitives**, `Θ(S²)` steps for
`S = m w + m + w + ⌈log₂ m⌉ + ⌈log₂ w⌉ + 1`. -/
def MaskDot.tm : Circuit.Impl MaskDot :=
  progImpl MaskDot MaskDot.shaped MaskDotTM.prog
    (.mul (.add (.mul "m" "w") (.add "m" (.add "w" (.add (.clog2 "m") (.add (.clog2 "w") 1)))))
    (.add (.mul "m" "w") (.add "m" (.add "w" (.add (.clog2 "m") (.add (.clog2 "w") 1))))))
    MaskDotTM.implements (by decide)
    ⟨1000, by norm_num, fun ps hps => by
    match ps, hps with
    | [m, w], _ =>
      have h := MaskDotTM.steps_bounds m w
      have e1 : MaskDot.env [m, w] "m" = m := rfl
      have e2 : MaskDot.env [m, w] "w" = w := rfl
      have e : (Size.mul (.add (.mul "m" "w") (.add "m" (.add "w" (.add (.clog2 "m")
          (.add (.clog2 "w") 1))))) (.add (.mul "m" "w") (.add "m" (.add "w" (.add (.clog2 "m")
          (.add (.clog2 "w") 1)))))).eval 0 (MaskDot.env [m, w]) =
          MaskDotTM.S m w * MaskDotTM.S m w := by
        simp only [Size.eval, e1, e2, MaskDotTM.S]
        ring
      rw [e]
      exact ⟨h.1, by omega⟩⟩

end SigabaNeo.Lattices.PKE.Regev
