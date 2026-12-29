import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.PortBlocks

/-!
# `PortRead` on column primitives

`PortRead⟨c, w, h, L, W⟩` turns the region `x` of `c w` bits, cut at the length `l` when `h ≠ 0`,
into `L` bits and the length modulo `2^W`. On `24` tapes (`0`–`4` the parameters, `5` the word of
`x`, `6` the word of the lengths):

1. `W` and `L` in unary (`unaryB`, tapes `10`, `11`);
2. the limit `λ`, the first `W` bits of tape `6` (tape `12`);
3. the cutting pass (`PortTM.body`) for `L` rounds over the bits of `x`: the output bits;
4. the cutting pass for `c w` rounds: the number of bits before the cut, modulo `2^W`;
5. the outputs on tapes `0`, `1`, every other tape cleared.

The cut never decides the running time: every round of the pass runs the same primitives, and its
bit branches choose between primitives with the same skeleton. The running time is
`Θ((c w + L + W + 1) (c w + h W + L + W + log c + log w + log h + log L + log W + 1))`.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.PortTM

namespace PortReadTM

/-- The loop shifting the first `W` bits of tape `23` into tape `12`. -/
def extBody : Prog 24 := seq (push 12 23) (prim (.tail 23))

/-- Set up the limit loop. -/
def extPre : Prog 24 :=
  seqs (prim (.copy 12 10)) [setZero 12, prim (.copy 23 6), prim (.copy 17 10)]

/-- The limit: tape `12` gets the first `W` bits of tape `6`. -/
def ext : Prog 24 := seq extPre (seq (loop 17 extBody) (prim (.clear 23)))

/-- The registers of the first pass. -/
def init : Prog 24 :=
  seqs (prim (.copy 13 10)) [setZero 13, sin true 13, prim (.copy 14 10), setZero 14,
    prim (.copy 22 10), setZero 22, prim (.eq 8 8 15), setZero 15, prim (.copy 20 2),
    prim (.copy 18 5), prim (.copy 21 11), setZero 21, prim (.copy 17 11)]

/-- Between the passes: keep the output bits on tape `23`, reset the registers. -/
def mid : Prog 24 :=
  seqs (prim (.copy 23 21)) [prim (.clear 21), setZero 14, setZero 15, setZero 22,
    prim (.copy 18 5), prim (.copy 17 5)]

/-- The outputs on tapes `0`, `1`; every other tape cleared. -/
def fin : Prog 24 :=
  seqs (prim (.copy 0 23)) [prim (.copy 1 22), prim (.clear 2), prim (.clear 3), prim (.clear 4),
    prim (.clear 5), prim (.clear 6), prim (.clear 7), prim (.clear 8), prim (.clear 9),
    prim (.clear 10), prim (.clear 11), prim (.clear 12), prim (.clear 13), prim (.clear 14),
    prim (.clear 15), prim (.clear 16), prim (.clear 17), prim (.clear 18), prim (.clear 19),
    prim (.clear 20), prim (.clear 21), prim (.clear 22), prim (.clear 23)]

/-- The phases after the unary conversions. -/
def main : Prog 24 := seqs ext [init, loop 17 body, mid, loop 17 body]

/-- The machine program. -/
def prog : Prog 24 := seqs (unaryB 4 7 8 10 9) [unaryB 3 7 8 11 9, main, fin]

/-! ### Runs -/

/-- The first `j` bits of a word, padded with `false`. -/
def pd (S : List Bool) (j : ℕ) : List Bool := (List.range j).map (S.getD · false)

theorem length_pd (S : List Bool) (j : ℕ) : (pd S j).length = j := by simp [pd]

theorem pd_succ (S : List Bool) (j : ℕ) : pd S (j + 1) = pd S j ++ [S.getD j false] := by
  simp [pd, List.range_succ]

theorem shift_gen {O l : List Bool} {j : ℕ} (hl : l.length = j) (x : Bool) :
    ((O ++ l).drop j ++ [x]).tail = (O ++ (l ++ [x])).drop (j + 1) := by
  rw [← List.append_assoc, ← List.drop_append_of_le_length (by simp [hl]), ← List.tail_drop]

/-- The store after `j` rounds of the limit loop. -/
def GE (s : Tape.Store 24) (j : ℕ) : Tape.Store 24 :=
  Function.update (Function.update s 12 ((s 12 ++ pd (s 23) j).drop j)) 23 ((s 23).drop j)

theorem run_extLoop (s : Tape.Store 24) (w : List Bool) :
    run (loop 17 extBody) (Function.update (GE s 0) 17 w) =
      Function.update (GE s w.length) 17 [] := by
  have h := run_loop_iter (σ := ℕ) 17 extBody (GE s) (· + 1) (fun _ => True)
    (fun j w _ => by
      have hd : hd ((s 23).drop j) = (s 23).getD j false := by
        rcases h : (s 23).drop j with _ | ⟨x, r⟩
        · have := List.drop_eq_nil_iff.mp h
          simp [List.getD_eq_getElem?_getD, this]
        · have : (s 23)[j]? = some x := by rw [← List.head?_drop, h]; rfl
          simp [List.getD_eq_getElem?_getD, this]
      funext t
      fin_cases t <;> simp [extBody, GE, run_prim, Prim.apply, hd, pd_succ, ← List.tail_drop,
        shift_gen (length_pd (s 23) j)]) (fun _ _ => trivial) w 0 trivial
  rw [h]
  congr 2
  clear h
  induction w.length with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

section Run

variable (bc bw bh bL bW X Lw : List Bool)

/-- The store at the start. -/
abbrev S0 : Tape.Store 24 := ofList [bc, bw, bh, bL, bW, X, Lw]

theorem run_uW : run (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw) =
    ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate (bitsVal bW) true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t
  fin_cases t <;> rfl

theorem run_uL : run (unaryB 3 7 8 11 9)
    (ofList (k := 24) [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate (bitsVal bW) true]) =
    ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate (bitsVal bW) true,
      List.replicate (bitsVal bL) true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t
  fin_cases t <;> rfl

theorem run_ext (W L : ℕ) : run ext
    (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
      List.replicate L true]) =
    ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
      List.replicate L true, pd Lw W] := by
  have e : run (seqs (prim (.copy 12 10)) [setZero 12, prim (.copy 23 6), prim (.copy 17 10)])
      (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
        List.replicate L true]) =
      Function.update (GE (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
        List.replicate L true, List.replicate W false, [], [], [], [], [], [], [], [], [], [], Lw])
        0) 17 (List.replicate W true) := by
    funext t
    fin_cases t <;> simp [GE, pd, run_prim, Prim.apply]
  have e2 : run ext (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
      List.replicate L true]) = run (prim (.clear 23)) (run (loop 17 extBody)
        (run (seqs (prim (.copy 12 10)) [setZero 12, prim (.copy 23 6), prim (.copy 17 10)])
          (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
            List.replicate L true]))) := rfl
  rw [e2, e, run_extLoop, List.length_replicate]
  funext t
  fin_cases t <;> simp [GE, run_prim, Prim.apply]

theorem run_rest (W L : ℕ) (hW : (pd Lw W).length = W) :
    run (seqs init [loop 17 body, mid, loop 17 body, fin])
      (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
        List.replicate L true, pd Lw W]) =
    ofList [outs X (!bh.isEmpty) (bitsVal (pd Lw W)) L,
      Component.bitsBE W (nval X (!bh.isEmpty) (bitsVal (pd Lw W)) X.length)] := by
  set en := !bh.isEmpty
  set lam := bitsVal (pd Lw W)
  set E := (List.replicate W false ++ [true]).tail
  have hE : E.length = W := length_E W
  have hEv : bitsVal E = 1 % 2 ^ W := bitsVal_E W
  -- the registers of the first pass
  have h4 : run init (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
      List.replicate L true, pd Lw W]) =
      ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true, List.replicate L true,
        pd Lw W, E, List.replicate W false, [false], [], List.replicate L true, X, [], bh,
        List.replicate L false, List.replicate W false] := by
    funext t
    fin_cases t <;> simp [init, seqs, run_prim, Prim.apply, E]
  set S4 : Tape.Store 24 := ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
    List.replicate L true, pd Lw W, E, List.replicate W false, [false], [], List.replicate L true,
    X, [], bh, List.replicate L false, List.replicate W false] with hS4
  -- the first pass
  have h5 : run (loop 17 body) S4 = Function.update (G S4 W L) 17 [] := by
    have := run_loop_body (s := S4) (W := W) (by simp [hS4, hW]) (by simp [hS4, hE])
      (by simp [hS4, hEv]) (by simp [hS4]) (List.replicate L true)
    rw [List.length_replicate] at this
    rw [← this]
    congr 1
    exact (G_zero (by simp [hS4]) (by simp [hS4]) (by simp [hS4]) (by simp [hS4])
      (by simp [hS4])).symm
  -- between the passes
  set O := outs X en lam L
  have h6 : run mid (Function.update (G S4 W L) 17 []) =
      ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true, List.replicate L true,
        pd Lw W, E, List.replicate W false, [false], [], X, X, [], bh, [],
        List.replicate W false, O] := by
    have hO : (List.replicate L false ++ outs X en lam L).drop L = O := by
      rw [List.drop_append_of_le_length (by simp)]; simp [O]
    funext t
    fin_cases t <;> simp [mid, seqs, run_prim, Prim.apply, G, hS4, hO, length_outs, en, lam]
  set S6 : Tape.Store 24 := ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
    List.replicate L true, pd Lw W, E, List.replicate W false, [false], [], X, X, [], bh, [],
    List.replicate W false, O] with hS6
  -- the second pass
  have h7 : run (loop 17 body) S6 = Function.update (G S6 W X.length) 17 [] := by
    have := run_loop_body (s := S6) (W := W) (by simp [hS6, hW]) (by simp [hS6, hE])
      (by simp [hS6, hEv]) (by simp [hS6]) X
    rw [← this]
    congr 1
    exact (G_zero (by simp [hS6]) (by simp [hS6]) (by simp [hS6]) (by simp [hS6])
      (by simp [hS6])).symm
  have e : run (seqs init [loop 17 body, mid, loop 17 body, fin])
      (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
        List.replicate L true, pd Lw W]) =
      run fin (run (loop 17 body) (run mid (run (loop 17 body) (run init
        (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate W true,
        List.replicate L true, pd Lw W]))))) := rfl
  rw [e, h4, h5, h6, h7]
  funext t
  fin_cases t <;> simp [fin, seqs, run_prim, Prim.apply, G, hS6, en, lam]

end Run

/-- **The program**: the output bits of the first pass and the count of the second. -/
theorem run_prog (bc bw bh bL bW X Lw : List Bool) :
    run prog (S0 bc bw bh bL bW X Lw) =
      ofList [outs X (!bh.isEmpty) (bitsVal (pd Lw (bitsVal bW))) (bitsVal bL),
        Component.bitsBE (bitsVal bW) (nval X (!bh.isEmpty) (bitsVal (pd Lw (bitsVal bW))) X.length)] := by
  have e : run prog (S0 bc bw bh bL bW X Lw) =
      run (seqs init [loop 17 body, mid, loop 17 body, fin])
        (run ext (run (unaryB 3 7 8 11 9) (run (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw)))) :=
    rfl
  rw [e, run_uW, run_uL, run_ext, run_rest _ _ _ _ _ _ _ _ _ (length_pd _ _)]

/-! ### The meaning -/

theorem fit_bitsToNats (bs : List Bool) (L : ℕ) :
    (fit L (bitsToNats bs)).flatMap (Component.bitsBE 1) = (List.range L).map (bs.getD · false) := by
  have : fit L (bitsToNats bs) = ((bs ++ List.replicate L false).take L).map Bool.toNat := by
    simp [fit, bitsToNats, List.map_take]
  rw [this, take_append_replicate, List.map_map]
  induction (List.range L) with
  | nil => rfl
  | cons i l ih =>
    simp only [List.map_cons, List.flatMap_cons, ih, Function.comp_apply]
    cases bs.getD i false <;> rfl

theorem nval_eq (X : List Bool) (en : Bool) (lam : ℕ) :
    nval X en lam X.length = if en then min lam X.length else X.length := by
  unfold nval valid
  have : ∀ i ∈ List.range X.length, (decide (i < X.length) && !(en && decide (lam ≤ i))) =
      (!en || decide (i < lam)) := by
    intro i hi
    rw [List.mem_range] at hi
    cases en
    · simp [hi]
    · by_cases h : lam ≤ i <;> simp [hi, h] <;> omega
  rw [List.filter_congr this]
  cases en
  · simp
  · simpa using length_filter_lt lam X.length

theorem pd_eq_take {S : List Bool} {W : ℕ} (h : W ≤ S.length) : pd S W = S.take W := by
  refine List.ext_getElem (by simp [length_pd]; omega) fun i h₁ h₂ => ?_
  simp [pd, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < S.length by
    simp [length_pd] at h₁; omega)]

theorem en_eq (h : ℕ) : (!(Component.bitsBE (Nat.size h) h).isEmpty) = decide (h ≠ 0) := by
  have : (Component.bitsBE (Nat.size h) h).isEmpty = true ↔ h = 0 := by
    rw [List.isEmpty_iff, ← List.length_eq_zero_iff, Component.length_bitsBE, Nat.size_eq_zero]
  by_cases h0 : h = 0
  · subst h0; rfl
  · have : (Component.bitsBE (Nat.size h) h).isEmpty = false := by
      cases e : (Component.bitsBE (Nat.size h) h).isEmpty
      · rfl
      · exact absurd (this.mp e) h0
    simp [this, h0]

theorem inputStore_eq (c w h L W : ℕ) (x lp : List ℕ) :
    PortRead.inputStore 24 [c, w, h, L, W] [x, lp] =
      S0 (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size h) h)
        (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) (x.flatMap (Component.bitsBE w))
        (lp.flatMap (Component.bitsBE W)) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, PortRead, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (hx : PortRead.Admissible ps xs) :
    ∃ c w h L W x lp, ps = [c, w, h, L, W] ∧ xs = [x, lp] ∧ x.length = c ∧
      (∀ y ∈ x, y < 2 ^ w) ∧ lp.length = h ∧ ∀ y ∈ lp, y < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := hx
  match ps, xs, hps, hxl with
  | [c, w, h, L, W], [x, lp], _, _ =>
    simp only [PortRead, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    refine ⟨c, w, h, L, W, x, lp, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1.1
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1.2
    · simpa [Component.env, Size.eval, List.lookup] using hsh.2.1
    · simpa [Component.env, Size.eval, List.lookup] using hsh.2.2

theorem outputStore_eq (c w h L W : ℕ) (ys : List Bool) (k : ℕ) :
    PortRead.outputStore0 24 [c, w, h, L, W] [fit L (bitsToNats ys), [k]] =
      ofList [(fit L (bitsToNats ys)).flatMap (Component.bitsBE 1), Component.bitsBE W k] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, PortRead, pt, Component.env, Size.eval, List.lookup]

/-- **Correctness**: the program maps the input words to the output words. -/
theorem run_correct (c w h L W : ℕ) (x lp : List ℕ) (hxl : x.length = c)
    (hlp : lp.length = h) (hlpv : ∀ y ∈ lp, y < 2 ^ W) :
    run prog (PortRead.inputStore 24 [c, w, h, L, W] [x, lp]) =
      PortRead.outputStore0 24 [c, w, h, L, W] (PortRead.meaning [c, w, h, L, W] [x, lp] []) := by
  rw [inputStore_eq, run_prog, bitsVal_bitsBE_size, bitsVal_bitsBE_size, en_eq]
  set X := x.flatMap (Component.bitsBE w)
  set bs := portWord w h (fit c x) (elem [x, lp] 1) with hbs
  have hm : PortRead.meaning [c, w, h, L, W] [x, lp] [] =
      [fit L (bitsToNats bs), [bs.length % 2 ^ W]] := rfl
  rw [hm, outputStore_eq, fit_bitsToNats, bitsBE_mod]
  -- the bit string and the limit
  have hbs' : bs = if decide (h ≠ 0) then X.take (bitsVal (pd (lp.flatMap (Component.bitsBE W)) W))
      else X := by
    rw [hbs, portWord, fit_of_length hxl]
    by_cases h0 : h = 0
    · simp [h0, unchunk, X]
    · obtain ⟨l0, r, rfl⟩ : ∃ l0 r, lp = l0 :: r := by
        cases lp with
        | nil => simp at hlp; omega
        | cons l0 r => exact ⟨l0, r, rfl⟩
      have hl0 : l0 < 2 ^ W := hlpv l0 (by simp)
      have : pd ((l0 :: r).flatMap (Component.bitsBE W)) W = Component.bitsBE W l0 := by
        rw [pd_eq_take (by simp), List.flatMap_cons, List.take_left' (by simp)]
      rw [List.flatMap_cons] at this
      simp [h0, unchunk, X, elem, port, this, bitsVal_bitsBE, Nat.mod_eq_of_lt hl0]
  congr 2
  · simp only [outs, List.map_inj_left, outBit_eq_getD, hbs']
    intro i _; trivial
  · rw [nval_eq, hbs']
    split_ifs <;> simp

/-! ### The machine -/

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

theorem obl_main : main.Obl := by
  simp only [main, ext, extPre, init, mid, seqs, extBody, push, sin, setZero]
  repeat' first
    | exact obl_body
    | apply Obl.prim
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank
    | (apply Obl.ifBit <;> [skip; skip; rfl])

/-- The public tapes: `L`, `W` and the scratch tape of `unaryB`. -/
abbrev P : Finset (Fin 24) := {3, 4, 7}

theorem obp : ObP P prog := by
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) (.seq ?_ ?_))
  · refine ObP.of_obl obl_main rfl fun t ht => ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  · simp only [fin, seqs]
    obp_tac

theorem hP : ∀ i ∈ P, ParamOrBlank PortRead i.val := by
  intro i hi
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [ParamOrBlank, PortRead]

theorem implements :
    (toComponent (progM (relay PortRead prog))).Implements PortRead
      fun ps => exactTime (relay PortRead prog) (canon PortRead 24 ps) :=
  implements_prog PortRead prog wf coinFree hP obp (fun _ => rfl) (by decide) fun ps xs hx => by
    obtain ⟨c, w, h, L, W, x, lp, rfl, rfl, hxl, -, hlp, hlpv⟩ := admissible hx
    exact run_correct c w h L W x lp hxl hlp hlpv

/-! ### Running time: upper bound -/

theorem cntU_extBody (M : ℕ) : cntU M extBody = 4 * M + 7 := by
  simp only [cntU, extBody, push, sin, Prim.pad, max_self]; ring

theorem f1_tail : F1 (seq main fin) := rfl

theorem cntU_extPre (M : ℕ) : cntU M extPre = 8 * M + 12 := by
  simp only [extPre, cntU, seqs, setZero, Prim.pad]; ring
theorem cntU_init (M : ℕ) : cntU M init = 28 * M + 42 := by
  simp only [init, cntU, seqs, setZero, sin, Prim.pad]; ring
theorem cntU_mid (M : ℕ) : cntU M mid = 14 * M + 21 := by
  simp only [mid, cntU, seqs, setZero, Prim.pad]; ring
theorem cntU_fin (M : ℕ) : cntU M fin = 48 * M + 72 := by
  simp only [fin, cntU, seqs, Prim.pad]; ring

/-- The charged time of the phases after the unary conversions. -/
theorem cnt_tail_le (M : ℕ) (s : Tape.Store 24) :
    cnt M (seq main fin) s ≤
      (1 + (s 10).length + (s 11).length + (s 5).length) * (100 * M + 160) := by
  set pre : Prog 24 := extPre
  have hpre : cnt M pre s ≤ 8 * M + 12 := (cnt_le_cntU M pre rfl s).trans (cntU_extPre M).le
  set s1 := run ext s
  set s2 := run init s1
  set s3 := run (loop 17 body) s2
  set s4 := run mid s3
  have hcs : ∀ (p q : Prog 24) (t : Tape.Store 24), cnt M (seq p q) t = cnt M p t + cnt M q (run p t) :=
    fun _ _ _ => rfl
  have hm : main = seq (seq pre (seq (loop 17 extBody) (prim (.clear 23))))
      (seq init (seq (loop 17 body) (seq mid (loop 17 body)))) := rfl
  have e : cnt M (seq main fin) s = (cnt M pre s + (cnt M (loop 17 extBody) (run pre s) +
      cnt M (prim (.clear 23)) (run (loop 17 extBody) (run pre s)))) +
      (cnt M init s1 + (cnt M (loop 17 body) s2 + (cnt M mid s3 + cnt M (loop 17 body) s4))) +
      cnt M fin (run (loop 17 body) s4) := by
    have h1 : s1 = run (seq pre (seq (loop 17 extBody) (prim (.clear 23)))) s := rfl
    rw [hcs, hm, hcs, hcs, hcs, hcs, hcs, hcs, ← h1]
    rfl
  -- the loop counters
  have c1 : (run pre s 17).length = (s 10).length := by simp [pre, extPre, seqs, run_prim, Prim.apply]
  have c2 : (s2 17).length = (s 11).length := by
    have : s1 11 = s 11 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
    simp [s2, init, seqs, run_prim, Prim.apply, this]
  have c3 : (s4 17).length = (s 5).length := by
    have h1 : s1 5 = s 5 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
    have h2 : s2 5 = s1 5 := run_eq_of_preserves init rfl (preserves_of_preservesB rfl) s1
    have h3 : s3 5 = s2 5 :=
      run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) s2
    simp [s4, mid, seqs, run_prim, Prim.apply, h1, h2, h3]
  -- the loops
  have l1 := cnt_loop_le M 17 extBody (run pre s) (R := 4 * M + 7)
    fun j _ => (cnt_le_cntU M extBody rfl _).trans (cntU_extBody M).le
  have l2 := cnt_loop_le M 17 body s2 (R := 22 * M + 36)
    fun j _ => (cnt_le_cntU M body rfl _).trans (cntU_body M).le
  have l3 := cnt_loop_le M 17 body s4 (R := 22 * M + 36)
    fun j _ => (cnt_le_cntU M body rfl _).trans (cntU_body M).le
  rw [c1] at l1; rw [c2] at l2; rw [c3] at l3
  -- the straight parts
  have k1 : cnt M (prim (.clear 23) : Prog 24) (run (loop 17 extBody) (run pre s)) ≤ 2 * M + 3 :=
    le_refl _
  have k2 : cnt M init s1 ≤ 28 * M + 42 := (cnt_le_cntU M init rfl s1).trans (cntU_init M).le
  have k3 : cnt M mid s3 ≤ 14 * M + 21 := (cnt_le_cntU M mid rfl s3).trans (cntU_mid M).le
  have k4 : cnt M fin (run (loop 17 body) s4) ≤ 48 * M + 72 :=
    (cnt_le_cntU M fin rfl _).trans (cntU_fin M).le
  rw [e]
  nlinarith

section Time

variable (bc bw bh bL bW X Lw : List Bool)

theorem maxLen_S0_le :
    maxLen (S0 bc bw bh bL bW X Lw) ≤
      bc.length + bw.length + bh.length + bL.length + bW.length + X.length + Lw.length := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Upper bound** on the running time. -/
theorem time_upper (hW : bW.length ≤ bitsVal bW) (hL : bL.length ≤ bitsVal bL) :
    exactTime prog (S0 bc bw bh bL bW X Lw) ≤
      800 * (X.length + bitsVal bL + bitsVal bW + 1) *
        (bc.length + bw.length + bh.length + bL.length + bW.length + X.length + Lw.length +
          bitsVal bL + bitsVal bW + 1) := by
  have h0 := maxLen_S0_le bc bw bh bL bW X Lw
  have e : exactTime prog (S0 bc bw bh bL bW X Lw) =
      exactTime (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw) +
        (exactTime (unaryB 3 7 8 11 9) (run (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw)) +
          exactTime (seq main fin) (run (unaryB 3 7 8 11 9)
            (run (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw)))) := rfl
  rw [e, run_uW, run_uL]
  generalize hA : bc.length + bw.length + bh.length + bL.length + bW.length + X.length +
    Lw.length = A at h0
  generalize hM : A + bitsVal bW + bitsVal bL + 1 = M
  have u1 := exactTime_unaryB_le (src := 4) (dst := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (S0 bc bw bh bL bW X Lw) rfl rfl rfl rfl
    (M := M) (by omega) (by simp; omega)
  have u2 := exactTime_unaryB_le (src := 3) (dst := 11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate (bitsVal bW) true]) rfl rfl
    rfl rfl (M := M) (by
      refine maxLen_ofList_le fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp) <;> omega) (by simp; omega)
  have S2le : maxLen (ofList (k := 24) [bc, bw, bh, bL, bW, X, Lw, [], [], [],
      List.replicate (bitsVal bW) true, List.replicate (bitsVal bL) true]) ≤ M := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp) <;> omega
  have u3 := (exactTime_le_cnt _ _ (maxLe_of_f1 (by omega) _ f1_tail _ S2le)).trans
    (cnt_tail_le M (ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [],
      List.replicate (bitsVal bW) true, List.replicate (bitsVal bL) true]))
  simp at u1 u2 u3
  subst hM
  nlinarith

end Time

/-! ### Running time: lower bound -/

/-- The tapes whose words stay in place during the passes. -/
def kept (t : Fin 24) : Prop := t.val < 7 ∨ t = 10 ∨ t = 11

/-- Every round of the three loops sweeps the kept words. -/
theorem tail_lower (s : Tape.Store 24) (t : Fin 24) (ht : kept t) :
    ((s 10).length + (s 11).length + (s 5).length) * (2 * (s t).length + 4) ≤
      exactTime (seq main fin) s := by
  have hp : ∀ p : Prog 24, preservesB t p = true → p.Preserves t := fun _ h =>
    preserves_of_preservesB h
  have pre_t : ∀ p : Prog 24, p.CoinFree → preservesB t p = true → ∀ u, run p u t = u t :=
    fun p hc h u => run_eq_of_preserves p hc (hp p h) u
  have ht' : t ≠ 17 ∧ t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 16 ∧ t ≠ 18 ∧ t ≠ 19 ∧ t ≠ 20 ∧
      t ≠ 21 ∧ t ≠ 22 ∧ t ≠ 23 := by
    unfold kept at ht
    rcases ht with ht | rfl | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;>
        simp at ht
    · decide
    · decide
  obtain ⟨h17, h12, h13, h14, h15, h16, h18, h19, h20, h21, h22, h23⟩ := ht'
  have hne := And.intro h17 (And.intro h12 (And.intro h13 (And.intro h14 (And.intro h15
    (And.intro h16 (And.intro h18 (And.intro h19 (And.intro h20 (And.intro h21
    (And.intro h22 h23))))))))))
  have bExtPre : preservesB t extPre = true := by
    simp [extPre, seqs, preservesB, Prim.writes, setZero, h12, h23, h17, h12, Ne.symm h12,
      h23, Ne.symm h23, h17, Ne.symm h17]
  have bExtBody : preservesB t extBody = true := by
    simp [extBody, push, sin, preservesB, Prim.writes, h12, h23, h12, Ne.symm h12, h23, Ne.symm h23]
  have bExt : preservesB t ext = true := by
    simp only [ext, preservesB, bExtPre, bExtBody, Bool.true_and, Bool.and_true]
    simp [Prim.writes, h17, h23, h17, Ne.symm h17, h23, Ne.symm h23]
  have bInit : preservesB t init = true := by
    simp [init, seqs, preservesB, Prim.writes, setZero, sin, h13, Ne.symm h13, h14, Ne.symm h14,
      h15, Ne.symm h15, h17, Ne.symm h17, h18, Ne.symm h18, h20, Ne.symm h20, h21, Ne.symm h21, h22, Ne.symm h22]
  have bBody : preservesB t body = true := by
    simp [body, seqs, preservesB, Prim.writes, nop, push, sin, h14, Ne.symm h14, h15, Ne.symm h15,
      h16, Ne.symm h16, h18, Ne.symm h18, h19, Ne.symm h19, h21, Ne.symm h21, h22, Ne.symm h22]
  have bLoop : preservesB t (loop 17 body) = true := by
    simp [preservesB, bBody, h17, Ne.symm h17]
  set q1 := run extPre s
  set q2 := run init (run ext s)
  set q3 := run mid (run (loop 17 body) q2)
  have e : exactTime (seq main fin) s =
      exactTime extPre s + (exactTime (loop 17 extBody) q1 + exactTime (prim (.clear 23))
        (run (loop 17 extBody) q1)) + (exactTime init (run ext s) +
        (exactTime (loop 17 body) q2 + (exactTime mid (run (loop 17 body) q2) +
          exactTime (loop 17 body) q3))) + exactTime fin (run (loop 17 body) q3) := by
    have hm : main = seq (seq extPre (seq (loop 17 extBody) (prim (.clear 23))))
        (seq init (seq (loop 17 body) (seq mid (loop 17 body)))) := rfl
    rw [exactTime_seq', hm]
    simp only [exactTime_seq']
    rfl
  have l1 := le_exactTime_loop 17 t extBody rfl h17 (hp _ bExtBody) q1
  have l2 := le_exactTime_loop 17 t body rfl h17 (hp _ bBody) q2
  have l3 := le_exactTime_loop 17 t body rfl h17 (hp _ bBody) q3
  have q1t : q1 t = s t := pre_t extPre rfl bExtPre s
  have q2t : q2 t = s t := by
    simp only [q2]; rw [pre_t init rfl bInit, pre_t ext rfl bExt]
  have q3t : q3 t = s t := by
    simp only [q3]
    rw [pre_t mid rfl (by simp [mid, seqs, preservesB, Prim.writes, setZero, h14, Ne.symm h14,
      h15, Ne.symm h15, h17, Ne.symm h17, h18, Ne.symm h18, h21, Ne.symm h21, h22, Ne.symm h22, h23, Ne.symm h23]),
      pre_t (loop 17 body) rfl bLoop, q2t]
  have c1 : (q1 17).length = (s 10).length := by simp [q1, extPre, seqs, run_prim, Prim.apply]
  have c2 : (q2 17).length = (s 11).length := by
    have : run ext s 11 = s 11 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
    simp [q2, init, seqs, run_prim, Prim.apply, this]
  have c3 : (q3 17).length = (s 5).length := by
    have h1 : run ext s 5 = s 5 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
    have h2 : q2 5 = run ext s 5 :=
      run_eq_of_preserves init rfl (preserves_of_preservesB rfl) _
    have h3 : run (loop 17 body) q2 5 = q2 5 :=
      run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) q2
    simp [q3, mid, seqs, run_prim, Prim.apply, h1, h2, h3]
  rw [q1t, c1] at l1; rw [q2t, c2] at l2; rw [q3t, c3] at l3
  rw [e]
  nlinarith

/-- **Lower bound** on the running time. -/
theorem time_lower (bc bw bh bL bW X Lw : List Bool) :
    (X.length + bitsVal bL + bitsVal bW + 1) *
        (bc.length + bw.length + bh.length + bL.length + bW.length + X.length + Lw.length +
          bitsVal bL + bitsVal bW + 1) ≤ 10 * exactTime prog (S0 bc bw bh bL bW X Lw) := by
  have e : exactTime prog (S0 bc bw bh bL bW X Lw) =
      exactTime (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw) +
        (exactTime (unaryB 3 7 8 11 9) (run (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw)) +
          exactTime (seq main fin) (run (unaryB 3 7 8 11 9)
            (run (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw)))) := rfl
  have f : 2 * maxLen (S0 bc bw bh bL bW X Lw) + 3 ≤
      exactTime (unaryB 4 7 8 10 9) (S0 bc bw bh bL bW X Lw) :=
    (le_exactTime_seq_left (prim (.copy 7 4)) _ _).trans' (by simp [exactTime, Prim.pad])
  have m : ∀ t : Fin 24, (S0 bc bw bh bL bW X Lw t).length ≤ maxLen (S0 bc bw bh bL bW X Lw) :=
    length_le_maxLen _
  have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3; have m4 := m 4
  have m5 := m 5; have m6 := m 6
  rw [e, run_uW, run_uL]
  set s2 : Tape.Store 24 := ofList [bc, bw, bh, bL, bW, X, Lw, [], [], [], List.replicate (bitsVal bW) true,
    List.replicate (bitsVal bL) true]
  have t0 := tail_lower s2 0 (by unfold kept; decide)
  have t1 := tail_lower s2 1 (by unfold kept; decide)
  have t2 := tail_lower s2 2 (by unfold kept; decide)
  have t3 := tail_lower s2 3 (by unfold kept; decide)
  have t4 := tail_lower s2 4 (by unfold kept; decide)
  have t5 := tail_lower s2 5 (by unfold kept; decide)
  have t6 := tail_lower s2 6 (by unfold kept; decide)
  have t10 := tail_lower s2 10 (by unfold kept; decide)
  have t11 := tail_lower s2 11 (by unfold kept; decide)
  simp [s2] at t0 t1 t2 t3 t4 t5 t6 t10 t11
  simp at m0 m1 m2 m3 m4 m5 m6
  nlinarith

/-! ### The implementation -/

theorem canon_eq (c w h L W : ℕ) :
    canon PortRead 24 [c, w, h, L, W] =
      S0 (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size h) h)
        (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        ((List.replicate c 0).flatMap (Component.bitsBE w)) ((List.replicate h 0).flatMap (Component.bitsBE W)) := by
  rw [canon, show PortRead.zeroInputs [c, w, h, L, W] = [List.replicate c 0, List.replicate h 0] by
    simp [Component.zeroInputs, PortRead, pt, Component.env, Size.eval, List.lookup], inputStore_eq]

/-- The order of the running time. -/
def cost : Size :=
  .mul (.add (.add (.add (.mul "c" "w") "L") "W") 1)
    (.add (.add (.add (.add (.add (.add (.add (.add (.add (.mul "c" "w") (.mul "h" "W")) "L") "W")
      (.clog2 "c")) (.clog2 "w")) (.clog2 "h")) (.clog2 "L")) (.clog2 "W")) 1)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = PortRead.params.length →
    exactTime prog (canon PortRead 24 ps) ≤ C * (cost.eval 0 (PortRead.env ps) + 1) ∧
      cost.eval 0 (PortRead.env ps) ≤ C * exactTime prog (canon PortRead 24 ps) := by
  refine ⟨4800, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [c, w, h, L, W], _ =>
    have ev : cost.eval 0 (PortRead.env [c, w, h, L, W]) =
        (c * w + L + W + 1) * (c * w + h * W + L + W + Nat.clog 2 c + Nat.clog 2 w +
          Nat.clog 2 h + Nat.clog 2 L + Nat.clog 2 W + 1) := rfl
    rw [ev, canon_eq]
    have hu := time_upper (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w)
      (Component.bitsBE (Nat.size h) h) (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
      ((List.replicate c 0).flatMap (Component.bitsBE w)) ((List.replicate h 0).flatMap (Component.bitsBE W))
      (by simp [bitsVal_bitsBE_size, size_le_self]) (by simp [bitsVal_bitsBE_size, size_le_self])
    have hl := time_lower (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w)
      (Component.bitsBE (Nat.size h) h) (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
      ((List.replicate c 0).flatMap (Component.bitsBE w)) ((List.replicate h 0).flatMap (Component.bitsBE W))
    simp only [Component.length_bitsBE, bitsVal_bitsBE_size, List.length_flatMap, List.map_replicate,
      List.sum_replicate, smul_eq_mul] at hu hl
    generalize exactTime prog _ = T at hu hl ⊢
    have a1 := clog_le_size c; have a2 := clog_le_size w; have a3 := clog_le_size h
    have a4 := clog_le_size L; have a5 := clog_le_size W
    have b1 := size_le_clog c; have b2 := size_le_clog w; have b3 := size_le_clog h
    have b4 := size_le_clog L; have b5 := size_le_clog W
    obtain ⟨n, hn⟩ : ∃ n, c * w = n := ⟨_, rfl⟩
    obtain ⟨g, hg⟩ : ∃ g, h * W = g := ⟨_, rfl⟩
    rw [hn, hg] at hu hl ⊢
    constructor
    · have hB : Nat.size c + Nat.size w + Nat.size h + Nat.size L + Nat.size W + n + g + L + W + 1
          ≤ 6 * (n + g + L + W + Nat.clog 2 c + Nat.clog 2 w + Nat.clog 2 h + Nat.clog 2 L +
            Nat.clog 2 W + 1) := by omega
      have := Nat.mul_le_mul_left (n + L + W + 1) hB
      rw [Nat.mul_left_comm] at this
      rw [Nat.mul_assoc] at hu
      generalize (n + L + W + 1) * (Nat.size c + Nat.size w + Nat.size h + Nat.size L +
        Nat.size W + n + g + L + W + 1) = X at hu this
      generalize (n + L + W + 1) * (n + g + L + W + Nat.clog 2 c + Nat.clog 2 w + Nat.clog 2 h +
        Nat.clog 2 L + Nat.clog 2 W + 1) = Y at this ⊢
      omega
    · have hB : n + g + L + W + Nat.clog 2 c + Nat.clog 2 w + Nat.clog 2 h + Nat.clog 2 L +
          Nat.clog 2 W + 1 ≤
          Nat.size c + Nat.size w + Nat.size h + Nat.size L + Nat.size W + n + g + L + W + 1 := by
        omega
      have := Nat.mul_le_mul_left (n + L + W + 1) hB
      generalize (n + L + W + 1) * (Nat.size c + Nat.size w + Nat.size h + Nat.size L +
        Nat.size W + n + g + L + W + 1) = X at hl this
      generalize (n + L + W + 1) * (n + g + L + W + Nat.clog 2 c + Nat.clog 2 w + Nat.clog 2 h +
        Nat.clog 2 L + Nat.clog 2 W + 1) = Y at this ⊢
      omega

end PortReadTM

/-- **`PortRead` on column primitives**, `Θ((c w + L + W + 1) (c w + h W + L + W + log c + log w +
log h + log L + log W + 1))` steps. -/
def PortRead.tm : Impl PortRead :=
  progImpl PortRead PortRead.shaped PortReadTM.prog PortReadTM.cost PortReadTM.implements rfl PortReadTM.tight

end SigabaNeo.Circuit.Ops
