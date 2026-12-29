import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.PortBlocks
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# `PortWrite` on column primitives

`PortWrite⟨c, w, L, W⟩` writes the first `k` of the `L` bits `y` into a region of `c` elements of
`w` bits, and gives the length `min (min k L) (c w)` modulo `2^W`. On `24` tapes (`0`–`3` the
parameters, `4` the word of `y`, `5` the word of `k`):

1. `c` and `w` in unary (`unaryB`, tapes `10`, `11`), then a template of `c w` bits (tape `23`);
2. the cutting pass (`PortTM.body`) for `c w` rounds over the bits of `y`, cut at `k`: the output
   region (tape `21`) and the number of bits before the cut (tape `22`);
3. a loop of `w` rounds that does nothing (it charges the unary conversion of `w`);
4. the outputs on tapes `0`, `1`, every other tape cleared.

This is `prog0`. The machine (on `26` tapes) first reads the words of `c` and `w`: when one is
blank the region is empty and it runs `dg`, which only writes the length `0`, on the tapes without
the words of `c` and `w`, so it pays for neither. The cut never decides the running time. The
running time is `Θ((c w + 1) (c w + L + W + log L + log W + 1))`.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.PortTM

namespace PortWriteTM

/-- One round of the template loop: append `w` bits. -/
def ob : Prog 24 := seq (prim (.copy 16 11)) (loop 16 (prim (.snoc 23 false)))

/-- The template of `c w` bits on tape `23`. -/
def tmpl : Prog 24 := seq (prim (.copy 17 10)) (loop 17 ob)

/-- The registers of the pass. -/
def init : Prog 24 :=
  seqs (prim (.copy 12 5)) [prim (.copy 13 5), setZero 13, sin true 13, prim (.copy 14 5),
    setZero 14, prim (.copy 22 5), setZero 22, prim (.eq 8 8 15), setZero 15, prim (.eq 8 8 20),
    prim (.copy 18 4), prim (.copy 21 23), prim (.copy 17 23)]

/-- The pass, then `w` rounds that do nothing. -/
def main : Prog 24 :=
  seq init (seq (loop 17 body) (seq (prim (.copy 17 11)) (loop 17 (nop 16))))

/-- The outputs on tapes `0`, `1`; every other tape cleared. -/
def fin : Prog 24 :=
  seqs (prim (.copy 0 21)) [prim (.copy 1 22), prim (.clear 2), prim (.clear 3), prim (.clear 4),
    prim (.clear 5), prim (.clear 6), prim (.clear 7), prim (.clear 8), prim (.clear 9),
    prim (.clear 10), prim (.clear 11), prim (.clear 12), prim (.clear 13), prim (.clear 14),
    prim (.clear 15), prim (.clear 16), prim (.clear 17), prim (.clear 18), prim (.clear 19),
    prim (.clear 20), prim (.clear 21), prim (.clear 22), prim (.clear 23)]

/-- Everything but the outputs. -/
def pre : Prog 24 := seqs (unaryB 0 7 8 10 9) [unaryB 1 7 8 11 9, tmpl, main]

/-- The machine program. -/
def prog0 : Prog 24 := seq pre fin

/-! ### The template -/

theorem iter_snoc (t : Tape.Store 24) : ∀ i,
    (roundStep 16 (prim (.snoc 23 false)))^[i] t =
      Function.update (Function.update t 16 ((t 16).drop i)) 23 (t 23 ++ List.replicate i false)
  | 0 => by funext u; by_cases h1 : u = 16 <;> by_cases h2 : u = 23 <;> simp_all
  | i + 1 => by
    rw [Function.iterate_succ_apply', iter_snoc t i]
    funext u
    by_cases h1 : u = 16
    · subst h1; simp [roundStep, run_prim, Prim.apply, tailAt, List.tail_drop]
    · by_cases h2 : u = 23
      · subst h2; simp [roundStep, run_prim, Prim.apply, tailAt, List.replicate_succ']
      · simp [roundStep, run_prim, Prim.apply, tailAt, h1, h2]

theorem iter_ob (s : Tape.Store 24) (h16 : s 16 = []) : ∀ j,
    (roundStep 17 ob)^[j] s =
      Function.update (Function.update s 17 ((s 17).drop j)) 23
        (s 23 ++ List.replicate (j * (s 11).length) false)
  | 0 => by funext u; by_cases h1 : u = 17 <;> by_cases h2 : u = 23 <;> simp_all
  | j + 1 => by
    rw [Function.iterate_succ_apply', iter_ob s h16 j]
    have e : ∀ x : Tape.Store 24, roundStep 17 ob x =
        (roundStep 16 (prim (.snoc 23 false)))^[(x 11).length]
          (Function.update (tailAt 17 x) 16 (x 11)) := by
      intro x
      simp only [roundStep, ob, run_seq, run_prim, Prim.apply, run_loop_roundStep,
        Function.update_self]
      simp [tailAt]
    rw [e, iter_snoc]
    funext u
    by_cases h1 : u = 16
    · subst h1; simp [tailAt, h16]
    · by_cases h2 : u = 17
      · subst h2; simp [tailAt, List.tail_drop]
      · by_cases h3 : u = 23
        · subst h3; simp [tailAt, Nat.succ_mul]
        · simp [tailAt, h1, h2, h3]

theorem run_tmpl (s : Tape.Store 24) (h16 : s 16 = []) :
    run tmpl s = Function.update (Function.update s 17 []) 23
      (s 23 ++ List.replicate ((s 10).length * (s 11).length) false) := by
  have := iter_ob (Function.update s 17 (s 10)) (by simp [h16]) (s 10).length
  simp only [tmpl, run_seq, run_prim, Prim.apply, run_loop_roundStep, Function.update_self]
  rw [this]
  funext u
  by_cases h2 : u = 17
  · subst h2; simp
  · simp [h2]

theorem run_nopLoop (s : Tape.Store 24) (w : List Bool) :
    run (loop 17 (nop 16)) (Function.update s 17 w) = Function.update s 17 [] :=
  run_loop_iter (σ := Unit) 17 (nop 16) (fun _ => s) id (fun _ => True)
    (fun _ w _ => run_nop _ _) (fun _ _ => trivial) w () trivial

/-! ### Runs -/

section Run

variable (bc bw bL bW Y K : List Bool)

/-- The store at the start. -/
abbrev S0 : Tape.Store 24 := ofList [bc, bw, bL, bW, Y, K]

theorem run_uC : run (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K) =
    ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate (bitsVal bc) true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t
  fin_cases t <;> rfl

theorem run_uw : run (unaryB 1 7 8 11 9)
    (ofList (k := 24) [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate (bitsVal bc) true]) =
    ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate (bitsVal bc) true,
      List.replicate (bitsVal bw) true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t
  fin_cases t <;> rfl

theorem run_tmpl' (c w : ℕ) : run tmpl
    (ofList (k := 24) [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
      List.replicate w true]) =
    ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true, List.replicate w true,
      [], [], [], [], [], [], [], [], [], [], [], List.replicate (c * w) false] := by
  rw [run_tmpl _ rfl]
  funext t
  fin_cases t <;> simp

theorem run_rest (c w : ℕ) :
    run (seq main fin)
      (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true, List.replicate w true,
        [], [], [], [], [], [], [], [], [], [], [], List.replicate (c * w) false]) =
    ofList [outs Y true (bitsVal K) (c * w),
      Component.bitsBE K.length (nval Y true (bitsVal K) (c * w))] := by
  set E := (List.replicate K.length false ++ [true]).tail
  have hE : E.length = K.length := length_E K.length
  have hEv : bitsVal E = 1 % 2 ^ K.length := bitsVal_E K.length
  set T := List.replicate (c * w) false
  have h4 : run init (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
      List.replicate w true, [], [], [], [], [], [], [], [], [], [], [], T]) =
      ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true, List.replicate w true,
        K, E, List.replicate K.length false, [false], [], T, Y, [], [true], T,
        List.replicate K.length false, T] := by
    funext t
    fin_cases t <;> simp [init, seqs, run_prim, Prim.apply, E]
  set S4 : Tape.Store 24 := ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
    List.replicate w true, K, E, List.replicate K.length false, [false], [], T, Y, [], [true], T,
    List.replicate K.length false, T] with hS4
  have h5 : run (loop 17 body) S4 = Function.update (G S4 K.length (c * w)) 17 [] := by
    have := run_loop_body (s := S4) (W := K.length) (by simp [hS4]) (by simp [hS4, hE])
      (by simp [hS4, hEv]) (by simp [hS4]) T
    rw [show T.length = c * w by simp [T]] at this
    rw [← this]
    congr 1
    exact (G_zero (by simp [hS4]) (by simp [hS4]) (by simp [hS4]) (by simp [hS4])
      (by simp [hS4])).symm
  have e : run (seq main fin) (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
      List.replicate w true, [], [], [], [], [], [], [], [], [], [], [], T]) =
      run fin (run (loop 17 (nop 16)) (run (prim (.copy 17 11)) (run (loop 17 body)
        (run init (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
          List.replicate w true, [], [], [], [], [], [], [], [], [], [], [], T]))))) := rfl
  rw [e, h4, h5]
  have h6 : run (prim (.copy 17 11)) (Function.update (G S4 K.length (c * w)) 17 []) =
      Function.update (G S4 K.length (c * w)) 17 (List.replicate w true) := by
    funext t
    by_cases h : t = 17
    · subst h; simp [run_prim, Prim.apply, G, hS4]
    · simp [run_prim, Prim.apply, h]
  rw [h6, run_nopLoop]
  have hO : (T ++ outs Y true (bitsVal K) (c * w)).drop (c * w) = outs Y true (bitsVal K) (c * w) := by
    rw [List.drop_append_of_le_length (by simp [T])]; simp [T]
  funext t
  fin_cases t <;> simp [fin, seqs, run_prim, Prim.apply, G, hS4, hO]

/-- **The program**: the output bits and the count of the pass. -/
theorem run_prog : run prog0 (S0 bc bw bL bW Y K) =
    ofList [outs Y true (bitsVal K) (bitsVal bc * bitsVal bw),
      Component.bitsBE K.length (nval Y true (bitsVal K) (bitsVal bc * bitsVal bw))] := by
  have e : run prog0 (S0 bc bw bL bW Y K) = run (seq main fin) (run tmpl (run (unaryB 1 7 8 11 9)
      (run (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K)))) := rfl
  rw [e, run_uC, run_uw, run_tmpl', run_rest]

end Run

/-! ### The meaning -/

theorem padded (l : List Bool) (a w : ℕ) :
    (l.drop a).take w ++ List.replicate (w - ((l.drop a).take w).length) false =
      (List.range w).map fun i => l.getD (a + i) false := by
  refine List.ext_getElem (by simp only [List.length_append, List.length_take, List.length_drop,
    List.length_replicate, List.length_map, List.length_range]; omega) fun i h₁ h₂ => ?_
  simp only [List.length_map, List.length_range] at h₂
  simp only [List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem_append]
  split_ifs with h
  · simp [List.getElem_take, List.getElem_drop, List.getElem?_eq_getElem (show a + i < l.length by
      simp at h; omega)]
  · simp only [List.length_take, List.length_drop] at h
    simp [List.getElem?_eq_none (show l.length ≤ a + i by omega)]

theorem chunks_congr {c w : ℕ} {bs bs' : List Bool}
    (h : ∀ i < c * w, bs.getD i false = bs'.getD i false) : chunks c w bs = chunks c w bs' := by
  unfold chunks
  refine List.map_congr_left fun k hk => ?_
  rw [List.mem_range] at hk
  simp only [padded]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  exact h _ (by nlinarith)

theorem unchunk_chunks_take (c w : ℕ) (bs : List Bool) :
    unchunk w (chunks c w bs) = (List.range (c * w)).map (bs.getD · false) := by
  rw [← take_append_replicate]
  rw [chunks_congr (bs' := (bs ++ List.replicate (c * w) false).take (c * w)), unchunk_chunks_of_length]
  · simp
  · intro i hi
    simp only [List.getD_eq_getElem?_getD, List.getElem?_take, hi, ite_true]
    rw [List.getElem?_append]
    split_ifs with h
    · rfl
    · rw [List.getElem?_replicate]
      simp [List.getElem?_eq_none (show bs.length ≤ i by omega)]
      split_ifs <;> rfl

theorem nval_true (S : List Bool) (lam n : ℕ) :
    nval S true lam n = min (min lam S.length) n := by
  unfold nval valid
  have : ∀ i ∈ List.range n, (decide (i < S.length) && !(true && decide (lam ≤ i))) =
      decide (i < min lam S.length) := by
    intro i _
    by_cases h1 : i < S.length <;> by_cases h2 : lam ≤ i <;> simp [h1, h2] <;> omega
  rw [List.filter_congr this, length_filter_lt]

theorem inputStore_eq (c w L W : ℕ) (y kp : List ℕ) :
    PortWrite.inputStore 24 [c, w, L, W] [y, kp] =
      S0 (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) (y.flatMap (Component.bitsBE 1)) (kp.flatMap (Component.bitsBE W)) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, PortWrite, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (hx : PortWrite.Admissible ps xs) :
    ∃ c w L W y k, ps = [c, w, L, W] ∧ xs = [y, [k]] ∧ y.length = L ∧
      (∀ v ∈ y, v < 2) ∧ k < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := hx
  match ps, xs, hps, hxl with
  | [c, w, L, W], [y, kp], _, _ =>
    simp only [PortWrite, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    have hk : kp.length = 1 := by simpa [Component.env, Size.eval, List.lookup] using hsh.2.1
    obtain ⟨k, rfl⟩ : ∃ k, kp = [k] := by
      match kp, hk with
      | [k], _ => exact ⟨k, rfl⟩
    refine ⟨c, w, L, W, y, k, rfl, rfl, ?_, ?_, ?_⟩
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1.1
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1.2
    · simpa [Component.env, Size.eval, List.lookup] using hsh.2.2

theorem outputStore_eq (c w L W : ℕ) (x : List ℕ) (l : ℕ) :
    PortWrite.outputStore0 24 [c, w, L, W] [x, [l]] =
      ofList [x.flatMap (Component.bitsBE w), Component.bitsBE W l] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, PortWrite, pt, Component.env, Size.eval, List.lookup]

/-- **Correctness**: the program maps the input words to the output words. -/
theorem run_correct (c w L W : ℕ) (y : List ℕ) (k : ℕ) (hyl : y.length = L)
    (hy : ∀ v ∈ y, v < 2) (hk : k < 2 ^ W) :
    run prog0 (PortWrite.inputStore 24 [c, w, L, W] [y, [k]]) =
      PortWrite.outputStore0 24 [c, w, L, W] (PortWrite.meaning [c, w, L, W] [y, [k]] []) := by
  rw [inputStore_eq, run_prog, bitsVal_bitsBE_size, bitsVal_bitsBE_size]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, Component.length_bitsBE,
    bitsVal_bitsBE, Nat.mod_eq_of_lt hk]
  rw [flatMap_bitsBE_one hy]
  set bs := (natsToBits (fit L y)).take (elem [y, [k]] 1) with hbs
  have hm : PortWrite.meaning [c, w, L, W] [y, [k]] [] =
      [chunks c w bs, [min bs.length (c * w) % 2 ^ W]] := rfl
  have hbs' : bs = (natsToBits y).take k := by simp [hbs, fit_of_length hyl, elem, port]
  rw [hm, outputStore_eq, bitsBE_mod]
  have e1 : (chunks c w bs).flatMap (Component.bitsBE w) = unchunk w (chunks c w bs) := rfl
  rw [e1, unchunk_chunks_take, hbs']
  congr 2
  · simp only [outs, List.map_inj_left, outBit_eq_getD, ite_true]
    intro i _; trivial
  · rw [nval_true]; simp [Nat.min_comm]

/-! ### The machine -/

theorem wf : prog0.WF := wf_of_wfB rfl
theorem coinFree : prog0.CoinFree := rfl

theorem obl_main : main.Obl := by
  simp only [main, init, seqs, sin, setZero, nop]
  repeat' first
    | exact obl_body
    | apply Obl.prim
    | apply Obl.seq
    | apply Obl.loop

/-- The public tapes: `c`, `w` and the scratch tape of `unaryB`. -/
abbrev P : Finset (Fin 24) := {0, 1, 7}

theorem obp_pre : ObP P pre := by
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
      (.seq ?_ ?_))
  · simp only [tmpl, ob]
    obp_tac
  · refine ObP.of_obl obl_main rfl fun t ht => ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl

/-- The outputs overwrite the public tapes `0`, `1`: no public tape is left. -/
theorem obp_fin : ObP ∅ fin := by
  simp only [fin, seqs]
  obp_tac

theorem hP : ∀ i ∈ P, ParamOrBlank PortWrite i.val := by
  intro i hi
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [ParamOrBlank, PortWrite]

/-! ### The template: lengths and time -/

theorem maxLen_update2 {s : Tape.Store 24} {M : ℕ} (hs : maxLen s ≤ M) (i j : Fin 24)
    {a b : List Bool} (ha : a.length ≤ M) (hb : b.length ≤ M) :
    maxLen (Function.update (Function.update s i a) j b) ≤ M :=
  maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs ha) hb

theorem maxLe_tmpl (s : Tape.Store 24) (h16 : s 16 = []) (h23 : s 23 = []) {M : ℕ}
    (hM : maxLen s ≤ M) (hcw : (s 10).length * (s 11).length ≤ M) : MaxLe M tmpl s := by
  have h10 : (s 10).length ≤ M := (length_le_maxLen s 10).trans hM
  have h11 : (s 11).length ≤ M := (length_le_maxLen s 11).trans hM
  refine ⟨hM, fun j hj => ?_⟩
  set s1 := Function.update s 17 (s 10)
  have hj' : j < (s 10).length := by simpa [s1] using hj
  have hit := iter_ob s1 (by simp [s1, h16]) j
  have hs1 : maxLen s1 ≤ M := maxLen_update_le _ _ _ hM h10
  have hjw : j * (s 11).length + (s 11).length ≤ M := by
    have := Nat.mul_le_mul_right (s 11).length (show j + 1 ≤ (s 10).length by omega)
    rw [Nat.succ_mul] at this; omega
  have hX : maxLen ((roundStep 17 ob)^[j] s1) ≤ M := by
    rw [hit]
    refine maxLen_update2 hs1 _ _ ?_ ?_
    · simp [s1]; omega
    · simp [s1, h23]; omega
  refine ⟨hX, ?_, fun i hi => ?_⟩
  · exact (maxLen_tailAt _ _).trans hX
  · set x := tailAt 17 ((roundStep 17 ob)^[j] s1)
    have hx : maxLen x ≤ M := (maxLen_tailAt _ _).trans hX
    have hx11 : x 11 = s 11 := by simp [x, hit, s1, tailAt]
    have hx23 : x 23 = List.replicate (j * (s 11).length) false := by
      simp [x, hit, s1, tailAt, h23]
    have hi' : i < (s 11).length := by rw [← hx11]; exact hi
    have hit2 := iter_snoc (Function.update x 16 (x 11)) i
    have hY : maxLen ((roundStep 16 (prim (.snoc 23 false)))^[i] (Function.update x 16 (x 11)))
        ≤ M := by
      rw [hit2]
      refine maxLen_update2 (maxLen_update_le _ _ _ hx (by rw [hx11]; exact h11)) _ _ ?_ ?_
      · simp [hx11]; omega
      · simp [hx23]; omega
    refine ⟨hY, ?_⟩
    show maxLen (tailAt 16 _) ≤ M
    exact (maxLen_tailAt _ _).trans hY

theorem cnt_tmpl_le (s : Tape.Store 24) (h16 : s 16 = []) (M : ℕ) :
    cnt M tmpl s ≤ 2 * M + 5 +
      (s 10).length * (4 * M + 9 + (s 11).length * (4 * M + 9)) := by
  have e : cnt M tmpl s = 2 * M + 3 + cnt M (loop 17 ob) (Function.update s 17 (s 10)) := by
    simp [tmpl, cnt, Prim.pad, run_prim, Prim.apply]
  rw [e]
  have := cnt_loop_le M 17 ob (Function.update s 17 (s 10))
    (R := 2 * M + 5 + (s 11).length * (4 * M + 9)) fun j hj => by
      set x := tailAt 17 ((roundStep 17 ob)^[j] (Function.update s 17 (s 10)))
      have hx11 : x 11 = s 11 := by
        simp [x, iter_ob _ (show Function.update s 17 (s 10) 16 = [] by simp [h16]), tailAt]
      have e2 : cnt M ob x = 2 * M + 3 + cnt M (loop 16 (prim (.snoc 23 false)))
          (Function.update x 16 (s 11)) := by
        simp [ob, cnt, Prim.pad, run_prim, Prim.apply, hx11]
      have l := cnt_loop_le M 16 (prim (.snoc 23 false)) (Function.update x 16 (s 11))
        (R := 2 * M + 5) fun _ _ => by simp [cnt, Prim.pad]; omega
      simp only [Function.update_self] at l
      rw [show 2 * M + 4 + (2 * M + 5) = 4 * M + 9 by ring] at l
      omega
  simp only [Function.update_self] at this
  rw [show 2 * M + 4 + (2 * M + 5 + (s 11).length * (4 * M + 9)) =
    4 * M + 9 + (s 11).length * (4 * M + 9) by ring] at this
  omega

/-! ### Running time: upper bound -/

theorem f1_tail : F1 (seq main fin) := rfl

theorem cntU_init (M : ℕ) : cntU M init = 28 * M + 42 := by
  simp only [init, cntU, seqs, setZero, sin, Prim.pad]; ring
theorem cntU_fin (M : ℕ) : cntU M fin = 48 * M + 72 := by
  simp only [fin, cntU, seqs, Prim.pad]; ring
theorem cntU_nop (M : ℕ) : cntU M (nop 16 : Prog 24) = 2 * M + 3 := by
  simp only [nop, cntU, Prim.pad]; ring

/-- The charged time of the pass and the outputs. -/
theorem cnt_tail_le (M : ℕ) (s : Tape.Store 24) :
    cnt M (seq main fin) s ≤ (1 + (s 23).length + (s 11).length) * (100 * M + 160) := by
  set s2 := run init s
  set s3 := run (loop 17 body) s2
  set s4 := run (prim (.copy 17 11)) s3
  have e : cnt M (seq main fin) s = (cnt M init s + (cnt M (loop 17 body) s2 +
      (cnt M (prim (.copy 17 11)) s3 + cnt M (loop 17 (nop 16)) s4))) +
      cnt M fin (run (loop 17 (nop 16)) s4) := rfl
  have c2 : (s2 17).length = (s 23).length := by simp [s2, init, seqs, run_prim, Prim.apply]
  have c4 : (s4 17).length = (s 11).length := by
    have h2 : s2 11 = s 11 := run_eq_of_preserves init rfl (preserves_of_preservesB rfl) s
    have h3 : s3 11 = s2 11 :=
      run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) s2
    simp [s4, run_prim, Prim.apply, h2, h3]
  have l2 := cnt_loop_le M 17 body s2 (R := 22 * M + 36)
    fun j _ => (cnt_le_cntU M body rfl _).trans (cntU_body M).le
  have l4 := cnt_loop_le M 17 (nop 16) s4 (R := 2 * M + 3)
    fun j _ => (cnt_le_cntU M (nop 16) rfl _).trans (cntU_nop M).le
  rw [c2] at l2; rw [c4] at l4
  have k1 : cnt M init s ≤ 28 * M + 42 := (cnt_le_cntU M init rfl s).trans (cntU_init M).le
  have k2 : cnt M (prim (.copy 17 11) : Prog 24) s3 ≤ 2 * M + 3 := le_refl _
  have k3 : cnt M fin (run (loop 17 (nop 16)) s4) ≤ 48 * M + 72 :=
    (cnt_le_cntU M fin rfl _).trans (cntU_fin M).le
  rw [e]
  nlinarith

/-- The arithmetic of the upper bound. -/
theorem arith_upper {A c w n M K T1 T2 T3 T4 a b : ℕ} (hM : A + c + w + n + 1 = M)
    (hK : c + w + n + 1 = K) (hc : a ≤ c) (hw : b ≤ w) (u1 : T1 ≤ 20 * (a + c + 1) * (M + 1))
    (u2 : T2 ≤ 20 * (b + w + 1) * (M + 1))
    (u3 : T3 ≤ 2 * M + 5 + (c * (4 * M + 9) + n * (4 * M + 9)))
    (u4 : T4 ≤ (1 + n + w) * (100 * M + 160)) : T1 + (T2 + (T3 + T4)) ≤ 800 * K * M := by
  have hM1 : 1 ≤ M := by omega
  have b1 : T1 ≤ 80 * (K * M) := by
    have := Nat.mul_le_mul (show a + c + 1 ≤ 2 * K by omega) (show M + 1 ≤ 2 * M by omega)
    rw [Nat.mul_assoc] at u1
    have e : 2 * K * (2 * M) = 4 * (K * M) := by ring
    omega
  have b2 : T2 ≤ 80 * (K * M) := by
    have := Nat.mul_le_mul (show b + w + 1 ≤ 2 * K by omega) (show M + 1 ≤ 2 * M by omega)
    rw [Nat.mul_assoc] at u2
    have e : 2 * K * (2 * M) = 4 * (K * M) := by ring
    omega
  have b3 : T3 ≤ 13 * (K * M) := by
    have h1 := Nat.mul_le_mul_left c (show 4 * M + 9 ≤ 13 * M by omega)
    have h2 := Nat.mul_le_mul_left n (show 4 * M + 9 ≤ 13 * M by omega)
    have h3 := Nat.mul_le_mul_right (13 * M) (show 1 + c + n ≤ K by omega)
    have e : (1 + c + n) * (13 * M) = 13 * M + c * (13 * M) + n * (13 * M) := by ring
    have e' : K * (13 * M) = 13 * (K * M) := by ring
    omega
  have b4 : T4 ≤ 260 * (K * M) := by
    have h1 := Nat.mul_le_mul_left (1 + n + w) (show 100 * M + 160 ≤ 260 * M by omega)
    have h2 := Nat.mul_le_mul_right (260 * M) (show 1 + n + w ≤ K by omega)
    have e' : K * (260 * M) = 260 * (K * M) := by ring
    omega
  rw [Nat.mul_assoc]
  omega

section Time

variable (bc bw bL bW Y K : List Bool)

theorem exactTime_prog_eq : exactTime prog0 (S0 bc bw bL bW Y K) =
    exactTime (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K) +
      (exactTime (unaryB 1 7 8 11 9) (run (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K)) +
        (exactTime tmpl (run (unaryB 1 7 8 11 9) (run (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K))) +
          exactTime (seq main fin) (run tmpl (run (unaryB 1 7 8 11 9)
            (run (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K)))))) := by
  simp only [prog0, pre, seqs, exactTime_seq', run_seq, Nat.add_assoc]

/-- **Upper bound** on the running time. -/
theorem time_upper (hc : bc.length ≤ bitsVal bc) (hw : bw.length ≤ bitsVal bw) :
    exactTime prog0 (S0 bc bw bL bW Y K) ≤
      800 * (bitsVal bc + bitsVal bw + bitsVal bc * bitsVal bw + 1) *
        (bc.length + bw.length + bL.length + bW.length + Y.length + K.length +
          bitsVal bc + bitsVal bw + bitsVal bc * bitsVal bw + 1) := by
  rw [exactTime_prog_eq, run_uC, run_uw, run_tmpl']
  generalize hA : bc.length + bw.length + bL.length + bW.length + Y.length + K.length = A
  generalize hc' : bitsVal bc = c at hc ⊢
  generalize hw' : bitsVal bw = w at hw ⊢
  obtain ⟨n, hn⟩ : ∃ n, c * w = n := ⟨_, rfl⟩
  generalize hM : A + c + w + n + 1 = M
  have h0 : maxLen (S0 bc bw bL bW Y K) ≤ M := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> omega
  have u1 := exactTime_unaryB_le (src := 0) (dst := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (S0 bc bw bL bW Y K) rfl rfl rfl rfl
    (M := M) h0 (by simp; omega)
  have u2 := exactTime_unaryB_le (src := 1) (dst := 11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate (bitsVal bc) true]) rfl rfl
    rfl rfl (M := M) (by
      refine maxLen_ofList_le fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp) <;> omega) (by simp; omega)
  have S2le : maxLen (ofList (k := 24) [bc, bw, bL, bW, Y, K, [], [], [], [],
      List.replicate c true, List.replicate w true]) ≤ M := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp) <;> omega
  have u3 := (exactTime_le_cnt _ _ (maxLe_tmpl _ rfl rfl S2le (by simp; omega))).trans
    (cnt_tmpl_le (ofList (k := 24) [bc, bw, bL, bW, Y, K, [], [], [], [],
      List.replicate c true, List.replicate w true]) rfl M)
  have S3le : maxLen (ofList (k := 24) [bc, bw, bL, bW, Y, K, [], [], [], [],
      List.replicate c true, List.replicate w true, [], [], [], [], [], [], [], [], [], [], [],
      List.replicate (c * w) false]) ≤ M := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> (try simp) <;> omega
  have u4 := (exactTime_le_cnt _ _ (maxLe_of_f1 (by omega) _ f1_tail _ S3le)).trans
    (cnt_tail_le M (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
      List.replicate w true, [], [], [], [], [], [], [], [], [], [], [],
      List.replicate (c * w) false]))
  simp [hc', hw'] at u1 u2 u3 u4
  rw [hn] at u4 ⊢
  have e3 : c * (4 * M + 9 + w * (4 * M + 9)) = c * (4 * M + 9) + n * (4 * M + 9) := by
    rw [← hn]; ring
  rw [hM]
  rw [e3] at u3
  generalize exactTime (unaryB (k := 24) 0 7 8 10 9) _ = T1 at *
  generalize exactTime (unaryB (k := 24) 1 7 8 11 9) _ = T2 at *
  generalize exactTime tmpl _ = T3 at *
  generalize exactTime (seq main fin) _ = T4 at *
  exact arith_upper hM rfl hc hw u1 u2 u3 u4

end Time

/-! ### Running time: lower bound -/

/-- Every round of the template loop sweeps the words of `tmpl`'s untouched tapes. -/
theorem tmpl_lower (s : Tape.Store 24) (t : Fin 24) (h16 : t ≠ 16) (h17 : t ≠ 17)
    (h23 : t ≠ 23) : (s 10).length * (2 * (s t).length + 4) ≤ exactTime tmpl s := by
  have hp : ob.Preserves t := preserves_of_preservesB (by
    simp [ob, preservesB, Prim.writes, h16, Ne.symm h16, h23, Ne.symm h23])
  have l := le_exactTime_loop 17 t ob rfl h17 hp (Function.update s 17 (s 10))
  simp only [Function.update_self, Function.update_of_ne h17] at l
  have e : exactTime tmpl s = exactTime (prim (.copy 17 10)) s +
      exactTime (loop 17 ob) (Function.update s 17 (s 10)) := by
    simp [tmpl, exactTime_seq', run_prim, Prim.apply]
  omega

/-- The tapes whose words stay in place during the pass. -/
def kept (t : Fin 24) : Prop := t.val < 12 ∨ t = 23

/-- Every round of the two loops after the template sweeps the kept words. -/
theorem tail_lower (s : Tape.Store 24) (t : Fin 24) (ht : kept t) :
    ((s 23).length + (s 11).length) * (2 * (s t).length + 4) ≤
      exactTime (seq main fin) s := by
  have pre_t : ∀ p : Prog 24, p.CoinFree → preservesB t p = true → ∀ u, run p u t = u t :=
    fun p hc h u => run_eq_of_preserves p hc (preserves_of_preservesB h) u
  have ht' : t ≠ 12 ∧ t ≠ 13 ∧ t ≠ 14 ∧ t ≠ 15 ∧ t ≠ 16 ∧ t ≠ 17 ∧ t ≠ 18 ∧ t ≠ 19 ∧
      t ≠ 20 ∧ t ≠ 21 ∧ t ≠ 22 := by
    unfold kept at ht
    rcases ht with ht | rfl
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro e <;> subst e <;>
        simp at ht
    · decide
  obtain ⟨h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22⟩ := ht'
  have bInit : preservesB t init = true := by
    simp [init, seqs, preservesB, Prim.writes, setZero, sin, h12, Ne.symm h12, h13, Ne.symm h13,
      h14, Ne.symm h14, h15, Ne.symm h15, h17, Ne.symm h17, h18, Ne.symm h18, h20, Ne.symm h20,
      h21, Ne.symm h21, h22, Ne.symm h22]
  have bBody : preservesB t body = true := by
    simp [body, seqs, preservesB, Prim.writes, nop, push, sin, h14, Ne.symm h14, h15, Ne.symm h15,
      h16, Ne.symm h16, h18, Ne.symm h18, h19, Ne.symm h19, h21, Ne.symm h21, h22, Ne.symm h22]
  have bLoop : preservesB t (loop 17 body) = true := by
    simp [preservesB, bBody, h17, Ne.symm h17]
  have bNop : preservesB t (nop 16 : Prog 24) = true := by
    simp [nop, preservesB, Prim.writes, h16, Ne.symm h16]
  set q2 := run init s
  set q3 := run (prim (.copy 17 11)) (run (loop 17 body) q2)
  have e : exactTime (seq main fin) s = (exactTime init s + (exactTime (loop 17 body) q2 +
      (exactTime (prim (.copy 17 11)) (run (loop 17 body) q2) +
        exactTime (loop 17 (nop 16)) q3))) + exactTime fin (run (loop 17 (nop 16)) q3) := rfl
  have l2 := le_exactTime_loop 17 t body rfl h17 (preserves_of_preservesB bBody) q2
  have l3 := le_exactTime_loop 17 t (nop 16) rfl h17 (preserves_of_preservesB bNop) q3
  have q2t : q2 t = s t := pre_t init rfl bInit s
  have q3t : q3 t = s t := by
    simp only [q3]
    rw [pre_t (prim (.copy 17 11)) rfl (by simp [preservesB, Prim.writes, h17, Ne.symm h17]),
      pre_t (loop 17 body) rfl bLoop, q2t]
  have c2 : (q2 17).length = (s 23).length := by simp [q2, init, seqs, run_prim, Prim.apply]
  have c3 : (q3 17).length = (s 11).length := by
    have h2 : q2 11 = s 11 := run_eq_of_preserves init rfl (preserves_of_preservesB rfl) s
    have h3 : run (loop 17 body) q2 11 = q2 11 :=
      run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) q2
    simp [q3, run_prim, Prim.apply, h2, h3]
  rw [q2t, c2] at l2; rw [q3t, c3] at l3
  rw [e]
  nlinarith

section Lower

variable (bc bw bL bW Y K : List Bool)

theorem tmpl_lower' (c w : ℕ) :
    c * (2 * (bc.length + bw.length + bL.length + bW.length + Y.length + K.length) + 2 * c +
      2 * w + 32) ≤ 8 * exactTime tmpl (ofList [bc, bw, bL, bW, Y, K, [], [], [], [],
        List.replicate c true, List.replicate w true]) := by
  set s2 : Tape.Store 24 := ofList [bc, bw, bL, bW, Y, K, [], [], [], [],
    List.replicate c true, List.replicate w true]
  have p0 := tmpl_lower s2 0 (by decide) (by decide) (by decide)
  have p1 := tmpl_lower s2 1 (by decide) (by decide) (by decide)
  have p2 := tmpl_lower s2 2 (by decide) (by decide) (by decide)
  have p3 := tmpl_lower s2 3 (by decide) (by decide) (by decide)
  have p4 := tmpl_lower s2 4 (by decide) (by decide) (by decide)
  have p5 := tmpl_lower s2 5 (by decide) (by decide) (by decide)
  have p10 := tmpl_lower s2 10 (by decide) (by decide) (by decide)
  have p11 := tmpl_lower s2 11 (by decide) (by decide) (by decide)
  simp [s2] at p0 p1 p2 p3 p4 p5 p10 p11
  generalize exactTime tmpl _ = T at *
  nlinarith

theorem tail_lower' (c w : ℕ) :
    (c * w + w) * (2 * (bc.length + bw.length + bL.length + bW.length + Y.length + K.length) +
      2 * c + 2 * w + 2 * (c * w) + 36) ≤ 9 * exactTime (seq main fin)
        (ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
          List.replicate w true, [], [], [], [], [], [], [], [], [], [], [],
          List.replicate (c * w) false]) := by
  set s3 : Tape.Store 24 := ofList [bc, bw, bL, bW, Y, K, [], [], [], [], List.replicate c true,
    List.replicate w true, [], [], [], [], [], [], [], [], [], [], [], List.replicate (c * w) false]
  have t0 := tail_lower s3 0 (by unfold kept; decide)
  have t1 := tail_lower s3 1 (by unfold kept; decide)
  have t2 := tail_lower s3 2 (by unfold kept; decide)
  have t3 := tail_lower s3 3 (by unfold kept; decide)
  have t4 := tail_lower s3 4 (by unfold kept; decide)
  have t5 := tail_lower s3 5 (by unfold kept; decide)
  have t10 := tail_lower s3 10 (by unfold kept; decide)
  have t11 := tail_lower s3 11 (by unfold kept; decide)
  have t23 := tail_lower s3 23 (by unfold kept; decide)
  simp [s3] at t0 t1 t2 t3 t4 t5 t10 t11 t23
  generalize exactTime (seq main fin) _ = T at *
  obtain ⟨n, hn⟩ : ∃ n, c * w = n := ⟨_, rfl⟩
  rw [hn] at t0 t1 t2 t3 t4 t5 t10 t11 t23 ⊢
  nlinarith

/-- **Lower bound** on the running time. -/
theorem time_lower :
    (bitsVal bc + bitsVal bw + bitsVal bc * bitsVal bw + 1) *
        (bc.length + bw.length + bL.length + bW.length + Y.length + K.length +
          bitsVal bc + bitsVal bw + bitsVal bc * bitsVal bw + 1) ≤
      10 * exactTime prog0 (S0 bc bw bL bW Y K) := by
  have f : 2 * maxLen (S0 bc bw bL bW Y K) + 3 ≤
      exactTime (unaryB 0 7 8 10 9) (S0 bc bw bL bW Y K) :=
    (le_exactTime_seq_left (prim (.copy 7 0)) _ _).trans' (by simp [exactTime, Prim.pad])
  have m : ∀ t : Fin 24, (S0 bc bw bL bW Y K t).length ≤ maxLen (S0 bc bw bL bW Y K) :=
    length_le_maxLen _
  have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3; have m4 := m 4
  have m5 := m 5
  rw [exactTime_prog_eq, run_uC, run_uw, run_tmpl']
  have p := tmpl_lower' bc bw bL bW Y K (bitsVal bc) (bitsVal bw)
  have q := tail_lower' bc bw bL bW Y K (bitsVal bc) (bitsVal bw)
  simp at m0 m1 m2 m3 m4 m5
  generalize exactTime (unaryB (k := 24) 0 7 8 10 9) _ = T1 at *
  generalize exactTime (unaryB (k := 24) 1 7 8 11 9) _ = T2
  generalize exactTime tmpl _ = T3 at *
  generalize exactTime (seq main fin) _ = T4 at *
  generalize maxLen _ = X at *
  generalize bitsVal bc = c at *
  generalize bitsVal bw = w at *
  obtain ⟨n, hn⟩ : ∃ n, c * w = n := ⟨_, rfl⟩
  have hcw : c * n ≤ n * n := by
    rw [← hn]
    rcases Nat.eq_zero_or_pos w with rfl | hw
    · simp
    · exact Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right c hw)
  rw [hn] at q ⊢
  nlinarith

end Lower

/-! ### The implementation -/

theorem canon_eq (c w L W : ℕ) :
    canon PortWrite 24 [c, w, L, W] =
      S0 (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) ((List.replicate L 0).flatMap (Component.bitsBE 1))
        ([0].flatMap (Component.bitsBE W)) := by
  rw [canon, show PortWrite.zeroInputs [c, w, L, W] = [List.replicate L 0, List.replicate 1 0] by
    simp [Component.zeroInputs, PortWrite, pt, Component.env, Size.eval, List.lookup], inputStore_eq]
  rfl

/-! ### The empty region

When `c = 0` or `w = 0` the region holds no bit: the output word is empty and the length is `0`.
The machine reads the parameter tapes `0`, `1` first (`MultiTapeTM.branch`) and then runs `dg` on
the tapes without them (`MultiTapeTM.extendTapes` through `hideLow`): it never converts a huge `c`
or `w` to unary, nor pays the length of their words. Both programs end with `relayC`: the outputs
moved past the parameter tapes, their first copies cleared. -/

/-- The outputs of an empty region: no bit, and the length `0` in `W` bits. -/
def dg : Prog 24 :=
  seqs (prim (.copy 1 5)) [setZero 1, prim (.clear 0), prim (.clear 2), prim (.clear 3),
    prim (.clear 4), prim (.clear 5)]

theorem bitsBE_zero (n : ℕ) : Component.bitsBE n 0 = List.replicate n false := by
  have : Nat.testBit 0 = fun _ => false := funext Nat.zero_testBit
  simp [Component.bitsBE, this]

theorem bitsBE_size_eq_nil {c : ℕ} : Component.bitsBE (Nat.size c) c = [] ↔ c = 0 := by
  rw [← List.length_eq_zero_iff, Component.length_bitsBE, Nat.size_eq_zero]

theorem run_dg (bc bw bL bW Y K : List Bool) :
    run dg (S0 bc bw bL bW Y K) = ofList [[], List.replicate K.length false] := by
  funext t
  fin_cases t <;> simp [dg, seqs, run_prim, Prim.apply]

theorem run_prog0_zero (bc bw bL bW Y K : List Bool) (h : bitsVal bc * bitsVal bw = 0) :
    run prog0 (S0 bc bw bL bW Y K) = ofList [[], List.replicate K.length false] := by
  rw [run_prog, h]
  simp [outs, nval, bitsBE_zero]

theorem obp_dg : ObP ∅ dg := by
  simp only [dg, seqs, setZero]
  obp_tac

theorem wfD : dg.WF := wf_of_wfB rfl
theorem coinFreeD : dg.CoinFree := rfl

/-- The two programs, with the outputs after the parameter tapes. -/
def pF : Prog 24 := relayC PortWrite prog0
def pD : Prog 24 := relayC PortWrite dg

/-- The tapes the two programs see: all first `24`, resp. all but the words of `c` and `w`. -/
def eF : Fin 24 ↪ Fin 26 := hideLow 24 0 2 (by norm_num)
def eD : Fin 24 ↪ Fin 26 := hideLow 24 2 2 le_rfl

theorem eF_val (j : Fin 24) : (eF j).val = j.val := by
  rw [show (eF j).val = if j.val < 0 then 24 + j.val else j.val from hideLow_val 24 0 2 _ j]
  simp

theorem eD_val (j : Fin 24) : (eD j).val = if j.val < 2 then 24 + j.val else j.val :=
  hideLow_val 24 2 2 _ j

/-- **The machine**. -/
noncomputable def tm :
    Turing.MultiTapeTM 26 Bool (Option (Option (pF.State ⊕ pD.State) ⊕ pD.State)) :=
  Turing.MultiTapeTM.branch 0
    (Turing.MultiTapeTM.branch 1 ((Exact.detOf (compile pF)).extendTapes eF)
      ((Exact.detOf (compile pD)).extendTapes eD))
    ((Exact.detOf (compile pD)).extendTapes eD)

/-- The steps: one or two to read the words of `c` and `w`, then the selected program. -/
def steps (ps : List ℕ) : ℕ :=
  if ps.getD 0 0 = 0 then exactTime pD (fun j => canon PortWrite 26 ps (eD j)) + 1
  else if ps.getD 1 0 = 0 then exactTime pD (fun j => canon PortWrite 26 ps (eD j)) + 1 + 1
  else exactTime pF (fun j => canon PortWrite 26 ps (eF j)) + 1 + 1

theorem inputStore_eF (ps : List ℕ) (xs : List (List ℕ)) :
    (fun j => PortWrite.inputStore 26 ps xs (eF j)) = PortWrite.inputStore 24 ps xs := by
  funext j
  simp only [Component.inputStore, eF_val]

theorem canon_eF (ps : List ℕ) : (fun j => canon PortWrite 26 ps (eF j)) = canon PortWrite 24 ps :=
  inputStore_eF ps _

theorem inputStore_eD (c w L W : ℕ) (y kp : List ℕ) :
    (fun j => PortWrite.inputStore 26 [c, w, L, W] [y, kp] (eD j)) =
      S0 [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) (y.flatMap (Component.bitsBE 1))
        (kp.flatMap (Component.bitsBE W)) := by
  funext j
  simp only [Component.inputStore, eD_val]
  fin_cases j <;> simp [Component.words, PortWrite, pt, Component.env, Size.eval, List.lookup]

theorem zeroInputs_eq (c w L W : ℕ) :
    PortWrite.zeroInputs [c, w, L, W] = [List.replicate L 0, List.replicate 1 0] := by
  simp [Component.zeroInputs, PortWrite, pt, Component.env, Size.eval, List.lookup]

theorem blank_after (ps : List ℕ) (xs : List (List ℕ)) (hps : ps.length = 4)
    (hxs : xs.length = 2) (l : Fin 26) (hl : 24 ≤ l.val) :
    PortWrite.inputStore 26 ps xs l = [] := by
  simp only [Component.inputStore, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp [Component.words, PortWrite, hps, hxs]; omega)]; rfl

theorem implements :
    (toComponent (Turing.MultiTapePTM.ofDeterministic tm :
      PM 26 (Option (Option (pF.State ⊕ pD.State) ⊕ pD.State)))).Implements PortWrite steps := by
  refine implements_det tm PortWrite steps (fun _ => rfl) fun ps xs hx => ?_
  have hps : ps.length = 4 := hx.1
  have hxs : xs.length = 2 := hx.2.1.1
  have hs0 := blank_after ps xs hps hxs
  have hF := exactTime_seq_canon (k := 24) PortWrite hP obp_pre obp_fin ps xs hx
  have hFl := sameLens_seq_canon (k := 24) PortWrite hP obp_pre obp_fin ps xs hx
  have haD := agree_canon_comp PortWrite eD (P := ∅) (by simp) hx
  have htD : exactTime pD (fun j => PortWrite.inputStore 26 ps xs (eD j)) =
      exactTime pD (fun j => canon PortWrite 26 ps (eD j)) :=
    exactTime_relayC_congr PortWrite dg (obp_dg.agree haD).1 (obp_dg.agree haD).2.1
  obtain ⟨c, w, L, W, y, k, rfl, rfl, hyl, hy, hk⟩ := admissible hx
  have hrun := run_correct c w L W y k hyl hy hk
  have hD : c * w = 0 → run dg (fun j => PortWrite.inputStore 26 [c, w, L, W] [y, [k]] (eD j)) =
      PortWrite.outputStore0 24 [c, w, L, W] (PortWrite.meaning [c, w, L, W] [y, [k]] []) := by
    intro h
    rw [inputStore_eD, run_dg, ← run_prog0_zero (Component.bitsBE (Nat.size c) c)
      (Component.bitsBE (Nat.size w) w) _ _ _ _ (by simp [bitsVal_bitsBE_size, h]), ← inputStore_eq]
    exact hrun
  have outD : ∀ h : c * w = 0, ∀ i : Fin 26, [c, w, L, W].length ≤ i.val →
      place eD (PortWrite.inputStore 26 [c, w, L, W] [y, [k]])
        (run pD (fun j => PortWrite.inputStore 26 [c, w, L, W] [y, [k]] (eD j))) i =
      PortWrite.outputStore 26 [c, w, L, W] (PortWrite.meaning [c, w, L, W] [y, [k]] []) i :=
    fun h i hi => place_hideLow_relayC PortWrite (k := 24) (m := 2) (d := 2) le_rfl (by decide)
      (by decide) (by decide) dg hps _ _ hs0 _ (hD h) i hi
  have runD := detRun_progE eD pD (wf_relayC _ wfD) (coinFree_relayC _ coinFreeD)
    (PortWrite.inputStore 26 [c, w, L, W] [y, [k]])
  rw [htD] at runD
  have ins0 : PortWrite.inputStore 26 [c, w, L, W] [y, [k]] 0 = Component.bitsBE (Nat.size c) c := by
    simp [Component.inputStore]
  have ins1 : PortWrite.inputStore 26 [c, w, L, W] [y, [k]] 1 = Component.bitsBE (Nat.size w) w := by
    simp [Component.inputStore]
  by_cases hc : c = 0
  · subst hc
    refine ⟨_, ?_, outD (Nat.zero_mul w)⟩
    rw [steps, if_pos (show [0, w, L, W].getD 0 0 = 0 from rfl)]
    exact detRun_branch_eq (by rw [ins0]; rfl) runD
  by_cases hw : w = 0
  · subst hw
    refine ⟨_, ?_, outD (Nat.mul_zero c)⟩
    rw [steps, if_neg (show ¬[c, 0, L, W].getD 0 0 = 0 from hc),
      if_pos (show [c, 0, L, W].getD 1 0 = 0 from rfl)]
    exact detRun_branch_ne (by rw [ins0, Ne, bitsBE_size_eq_nil]; exact hc)
      (detRun_branch_eq (by rw [ins1]; rfl) runD)
  · refine ⟨_, ?_, fun i hi => place_hideLow_relayC PortWrite (k := 24) (m := 0) (d := 2)
      (by norm_num) (by decide) (by decide) (by decide) prog0 hps _ _ hs0
      (fun j => PortWrite.inputStore 26 [c, w, L, W] [y, [k]] (eF j))
      (by rw [inputStore_eF]; exact hrun) i hi⟩
    rw [steps, if_neg (show ¬[c, w, L, W].getD 0 0 = 0 from hc),
      if_neg (show ¬[c, w, L, W].getD 1 0 = 0 from hw)]
    have runF := detRun_progE eF pF (wf_relayC _ wf) (coinFree_relayC _ coinFree)
      (PortWrite.inputStore 26 [c, w, L, W] [y, [k]])
    have htF : exactTime pF (fun j => PortWrite.inputStore 26 [c, w, L, W] [y, [k]] (eF j)) =
        exactTime pF (fun j => canon PortWrite 26 [c, w, L, W] (eF j)) := by
      rw [inputStore_eF, canon_eF]
      exact exactTime_relayC_congr PortWrite prog0 hF hFl
    rw [htF] at runF
    exact detRun_branch_ne (by rw [ins0, Ne, bitsBE_size_eq_nil]; exact hc)
      (detRun_branch_ne (by rw [ins1, Ne, bitsBE_size_eq_nil]; exact hw) runF)

/-! ### Running time -/

theorem dg_upper (s : Tape.Store 24) {M : ℕ} (hM : 1 ≤ M) (hs : maxLen s ≤ M) :
    exactTime dg s ≤ 14 * M + 40 :=
  (exactTime_le_cnt _ _ (maxLe_of_f1 hM dg rfl s hs)).trans
    ((cnt_le_cntU M dg rfl s).trans (by simp [dg, cntU, seqs, setZero, Prim.pad]; omega))

theorem dg_lower (s : Tape.Store 24) : 2 * maxLen s + 3 ≤ exactTime dg s :=
  (le_exactTime_seq_left (prim (.copy 1 5)) _ _).trans' (by simp [exactTime, Prim.pad])

theorem charges0 : prog0.charges = true := rfl
theorem chargesD : dg.charges = true := rfl

/-- The time of `dg` on the tapes without `c`, `w`. -/
theorem boundD (L W : ℕ) :
    exactTime dg (S0 [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        ((List.replicate L 0).flatMap (Component.bitsBE 1)) ([0].flatMap (Component.bitsBE W))) ≤
        14 * (2 * L + 2 * W + 1) + 40 ∧
      L + W ≤ exactTime dg (S0 [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        ((List.replicate L 0).flatMap (Component.bitsBE 1)) ([0].flatMap (Component.bitsBE W))) := by
  set s := S0 [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
    ((List.replicate L 0).flatMap (Component.bitsBE 1)) ([0].flatMap (Component.bitsBE W)) with hs
  have sL := size_le_self L; have sW := size_le_self W
  have hlen : maxLen s ≤ 2 * L + 2 * W + 1 := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp <;> omega
  have l4 : (s 4).length = L := by rw [hs]; simp
  have l5 : (s 5).length = W := by rw [hs]; simp
  have m4 := length_le_maxLen s 4; have m5 := length_le_maxLen s 5
  have u := dg_upper s (by omega) hlen
  have l := dg_lower s
  omega

/-- The time of `prog0` on a nonempty region. -/
theorem boundF (c w L W : ℕ) (hc : c ≠ 0) (hw : w ≠ 0) :
    exactTime prog0 (canon PortWrite 24 [c, w, L, W]) ≤
        12000 * ((c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) ∧
      (c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) ≤
        10 * exactTime prog0 (canon PortWrite 24 [c, w, L, W]) := by
  rw [canon_eq]
  have a4 := clog_le_size L; have a5 := clog_le_size W
  have b4 := size_le_clog L; have b5 := size_le_clog W
  have hu := time_upper (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w)
    (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
    ((List.replicate L 0).flatMap (Component.bitsBE 1)) ([0].flatMap (Component.bitsBE W))
    (by simp [bitsVal_bitsBE_size, size_le_self]) (by simp [bitsVal_bitsBE_size, size_le_self])
  have hl := time_lower (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w)
    (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
    ((List.replicate L 0).flatMap (Component.bitsBE 1)) ([0].flatMap (Component.bitsBE W))
  generalize exactTime prog0 _ = T at hu hl ⊢
  simp only [Component.length_bitsBE, bitsVal_bitsBE_size, List.length_flatMap, List.map_replicate,
    List.sum_replicate, smul_eq_mul, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    mul_one] at hu hl
  have sc := size_le_self c; have sw := size_le_self w
  have sL := size_le_self L; have sW := size_le_self W
  have hcn : c ≤ c * w := Nat.le_mul_of_pos_right c (Nat.pos_of_ne_zero hw)
  have hwn : w ≤ c * w := Nat.le_mul_of_pos_left w (Nat.pos_of_ne_zero hc)
  obtain ⟨n, hn⟩ : ∃ n, c * w = n := ⟨_, rfl⟩
  rw [hn] at hu hl hcn hwn ⊢
  generalize hB : n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1 = B
  constructor
  · have h1 : c + w + n + 1 ≤ 3 * (n + 1) := by omega
    have h2 : Nat.size c + Nat.size w + Nat.size L + Nat.size W + L + W + c + w + n + 1 ≤
        5 * B := by omega
    have := Nat.mul_le_mul h1 h2
    have e : 3 * (n + 1) * (5 * B) = 15 * ((n + 1) * B) := by ring
    rw [Nat.mul_assoc] at hu
    generalize (c + w + n + 1) * (Nat.size c + Nat.size w + Nat.size L + Nat.size W + L + W +
      c + w + n + 1) = X at hu this
    generalize (n + 1) * B = Y at e ⊢
    omega
  · have h2 : B ≤ Nat.size c + Nat.size w + Nat.size L + Nat.size W + L + W + c + w + n + 1 := by
      omega
    have := Nat.mul_le_mul (show n + 1 ≤ c + w + n + 1 by omega) h2
    generalize (c + w + n + 1) * (Nat.size c + Nat.size w + Nat.size L + Nat.size W + L + W +
      c + w + n + 1) = X at hl this
    generalize (n + 1) * B = Y at this ⊢
    omega

/-- The order of the running time: no stand-alone term in `c` or `w`. -/
def cost : Size :=
  .mul (.add (.mul "c" "w") 1)
    (.add (.add (.add (.add (.add (.mul "c" "w") "L") "W") (.clog2 "L")) (.clog2 "W")) 1)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = PortWrite.params.length →
    steps ps ≤ C * (cost.eval 0 (PortWrite.env ps) + 1) ∧
      cost.eval 0 (PortWrite.env ps) ≤ C * steps ps := by
  refine ⟨10 ^ 7, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [c, w, L, W], _ =>
    have ev : cost.eval 0 (PortWrite.env [c, w, L, W]) =
        (c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) := rfl
    rw [ev]
    have hO : PortWrite.outputs.length = 2 := rfl
    have a4 := clog_le_size L; have a5 := clog_le_size W
    have sL := size_le_self L; have sW := size_le_self W
    have cD : (fun j => canon PortWrite 26 [c, w, L, W] (eD j)) =
        S0 [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
          ((List.replicate L 0).flatMap (Component.bitsBE 1)) ([0].flatMap (Component.bitsBE W)) := by
      simp only [canon, zeroInputs_eq, inputStore_eD]; rfl
    -- the empty region
    have degen : c * w = 0 → ∀ T, exactTime pD (fun j => canon PortWrite 26 [c, w, L, W] (eD j)) + 1
          ≤ T → T ≤ exactTime pD (fun j => canon PortWrite 26 [c, w, L, W] (eD j)) + 2 →
        T ≤ 10 ^ 7 * ((c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) + 1) ∧
          (c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) ≤ 10 ^ 7 * T := by
      intro h0 T h1 h2
      rw [h0, zero_add, one_mul, zero_add]
      rw [cD] at h1 h2
      obtain ⟨u, l⟩ := boundD L W
      have r1 := le_exactTime_relayC PortWrite dg (S0 [] [] (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) ((List.replicate L 0).flatMap (Component.bitsBE 1))
        ([0].flatMap (Component.bitsBE W)))
      have r2 := exactTime_relayC_le PortWrite chargesD (S0 [] [] (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) ((List.replicate L 0).flatMap (Component.bitsBE 1))
        ([0].flatMap (Component.bitsBE W)))
      rw [hO] at r2
      rw [pD] at h1 h2
      generalize exactTime (relayC PortWrite dg) _ = T' at r1 r2 h1 h2
      generalize exactTime dg _ = T0 at u l r1 r2
      constructor <;> omega
    by_cases hc : c = 0
    · subst hc
      have := degen (Nat.zero_mul w) (steps [0, w, L, W])
        (by rw [steps, if_pos (show [0, w, L, W].getD 0 0 = 0 from rfl)])
        (by rw [steps, if_pos (show [0, w, L, W].getD 0 0 = 0 from rfl)]; omega)
      exact ⟨by omega, this.2⟩
    by_cases hw : w = 0
    · subst hw
      have e : steps [c, 0, L, W] =
          exactTime pD (fun j => canon PortWrite 26 [c, 0, L, W] (eD j)) + 1 + 1 := by
        rw [steps, if_neg (show ¬[c, 0, L, W].getD 0 0 = 0 from hc),
          if_pos (show [c, 0, L, W].getD 1 0 = 0 from rfl)]
      have := degen (Nat.mul_zero c) (steps [c, 0, L, W]) (by omega) (by omega)
      exact ⟨by omega, this.2⟩
    have e : steps [c, w, L, W] = exactTime pF (canon PortWrite 24 [c, w, L, W]) + 1 + 1 := by
      rw [steps, if_neg (show ¬[c, w, L, W].getD 0 0 = 0 from hc),
        if_neg (show ¬[c, w, L, W].getD 1 0 = 0 from hw), canon_eF]
    rw [e]
    obtain ⟨u, l⟩ := boundF c w L W hc hw
    have r1 := le_exactTime_relayC PortWrite prog0 (canon PortWrite 24 [c, w, L, W])
    have r2 := exactTime_relayC_le PortWrite charges0 (canon PortWrite 24 [c, w, L, W])
    rw [hO] at r2
    rw [pF]
    generalize exactTime (relayC PortWrite prog0) _ = T' at r1 r2 ⊢
    generalize exactTime prog0 _ = T at u l r1 r2
    generalize (c * w + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) = F at u l ⊢
    constructor <;> omega

end PortWriteTM

/-- **`PortWrite` on column primitives**: `Θ((c w + 1) (c w + L + W + log L + log W + 1))` steps;
an empty region (`c w = 0`) takes `Θ(L + W + 1)`. -/
def PortWrite.tm : Impl PortWrite where
  label := "tm"
  cost := PortWriteTM.cost
  steps := PortWriteTM.steps
  size := 6 * (PortWriteTM.pF.size + PortWriteTM.pD.size + 1 + PortWriteTM.pD.size + 1) * 3 ^ 26 *
    ComponentMachine.entryBits 26 (PortWriteTM.pF.size + PortWriteTM.pD.size + 1 + PortWriteTM.pD.size + 1)
  shaped := PortWrite.shaped
  machine := ⟨_, PortWriteTM.implements, by decide, by
    rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, Fintype.card_option,
      Fintype.card_sum, card_state, card_state]⟩
  tight := PortWriteTM.tight

end SigabaNeo.Circuit.Ops
