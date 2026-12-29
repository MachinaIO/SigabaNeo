import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.PortRead
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# `QueryRead` on column primitives

`QueryRead⟨c, w, h, v, L, W⟩` is `PortRead` with a length region of width `v`: the region `x` of
`c w` bits, cut at the first element `l` of the second region when `h ≠ 0`, as `L` bits and its
length modulo `2^W`. On `24` tapes (`0`–`5` the parameters, `6` the word of `x`, `7` the word of
the lengths):

1. `W`, `L` and `v` in unary (`unaryB`, tapes `10`, `11`, `9`); tape `10` is then widened to
   `1^(W+v)`: the cutting pass counts in `U = W + v` bits, so that the limit (`< 2^v`) is
   reached before the counter wraps;
2. the limit `λ`, the first `v` bits of tape `7`, as a `U`-bit word on tape `12`;
3. a loop of `U` empty rounds (so that the time is at least linear in `W`);
4. the cutting pass (`PortTM.body`) for `L` rounds over the bits of `x`: the output bits;
5. the cutting pass for `c w` rounds: the number of bits before the cut, modulo `2^U`;
6. the first `v` bits of that count dropped: the count modulo `2^W`;
7. the outputs on tapes `0`, `1`, every other tape cleared.

This is `prog1`. The machine (`prog`) first clears the words of `c` and `w` and tests the word of
`h` (see `guardH`). Every round of the passes runs the same primitives, and their bit branches choose between
primitives with the same skeleton, so the time does not depend on the data.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.PortTM

namespace QueryReadTM

/-- Tape `10` from `1^W` to `1^(W+v)`. -/
def widen : Prog 24 := seq (prim (.copy 23 9)) (loop 23 (prim (.snoc 10 true)))

/-- Set up the limit loop. -/
def extPre : Prog 24 :=
  seqs (prim (.copy 12 10)) [setZero 12, prim (.copy 23 7), prim (.copy 17 9)]

/-- The limit: tape `12` gets `0^W` and the first `v` bits of tape `7`. -/
def ext : Prog 24 := seq extPre (seq (loop 17 PortReadTM.extBody) (prim (.clear 23)))

/-- `U` empty rounds. -/
def pad : Prog 24 := seq (prim (.copy 17 10)) (loop 17 (nop 16))

/-- The registers of the first pass. -/
def init : Prog 24 :=
  seqs (prim (.copy 13 10)) [setZero 13, sin true 13, prim (.copy 14 10), setZero 14,
    prim (.copy 22 10), setZero 22, prim (.eq 8 8 15), setZero 15, prim (.copy 20 2),
    prim (.copy 18 6), prim (.copy 21 11), setZero 21, prim (.copy 17 11)]

/-- Between the passes: keep the output bits on tape `23`, reset the registers. -/
def mid : Prog 24 :=
  seqs (prim (.copy 23 21)) [prim (.clear 21), setZero 14, setZero 15, setZero 22,
    prim (.copy 18 6), prim (.copy 17 6)]

/-- Drop the first `v` bits of the count. -/
def dropv : Prog 24 := seq (prim (.copy 17 9)) (loop 17 (prim (.tail 22)))

/-- The outputs on tapes `0`, `1`; every other tape cleared. -/
def fin : Prog 24 :=
  seqs (prim (.copy 0 23)) [prim (.copy 1 22), prim (.clear 2), prim (.clear 3), prim (.clear 4),
    prim (.clear 5), prim (.clear 6), prim (.clear 7), prim (.clear 8), prim (.clear 9),
    prim (.clear 10), prim (.clear 11), prim (.clear 12), prim (.clear 13), prim (.clear 14),
    prim (.clear 15), prim (.clear 16), prim (.clear 17), prim (.clear 18), prim (.clear 19),
    prim (.clear 20), prim (.clear 21), prim (.clear 22), prim (.clear 23)]

/-- The phases after the widening. -/
def main : Prog 24 := seqs ext [pad, init, loop 17 body, mid, loop 17 body, dropv]

/-- The unary conversions. -/
def uW : Prog 24 := unaryB 5 8 14 10 15
def uL : Prog 24 := unaryB 4 8 14 11 15
def uv : Prog 24 := unaryB 3 8 14 9 15

/-- The machine program. -/
def prog1 : Prog 24 := seqs uW [uL, uv, widen, main, fin]

/-! ### Runs -/

open PortReadTM (pd length_pd GE run_extLoop pd_eq_take en_eq)

theorem drop_bitsBE (W : ℕ) : ∀ v n : ℕ, (Component.bitsBE (W + v) n).drop v = Component.bitsBE W n
  | 0, _ => rfl
  | v + 1, n => by
    rw [← Nat.add_assoc, bitsBE_succ, List.drop_succ_cons, drop_bitsBE W v n]

theorem drop_replicate_append (W v : ℕ) (l : List Bool) :
    (List.replicate (W + v) false ++ l).drop v = List.replicate W false ++ l := by
  rw [Nat.add_comm, List.replicate_add, List.append_assoc, List.drop_left' (by simp)]

theorem bitsVal_replicate_false_append (n : ℕ) (l : List Bool) :
    bitsVal (List.replicate n false ++ l) = bitsVal l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

section Run

variable (bc bw bh bv bL bW X Lw : List Bool)

/-- The store at the start. -/
abbrev S0 : Tape.Store 24 := ofList [bc, bw, bh, bv, bL, bW, X, Lw]

/-- The store after the unary conversions. -/
abbrev S3 (v W L : ℕ) : Tape.Store 24 :=
  ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true, List.replicate W true,
    List.replicate L true]

/-- The store after the widening. -/
abbrev S4 (v U L : ℕ) : Tape.Store 24 :=
  ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true, List.replicate U true,
    List.replicate L true]

theorem run_units : run (seq uW (seq uL uv)) (S0 bc bw bh bv bL bW X Lw) =
    S3 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW) (bitsVal bL) := by
  have e1 : run uW (S0 bc bw bh bv bL bW X Lw) =
      ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], [], List.replicate (bitsVal bW) true] := by
    rw [uW, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
    funext t; fin_cases t <;> rfl
  have e2 : run uL (ofList (k := 24) [bc, bw, bh, bv, bL, bW, X, Lw, [], [],
      List.replicate (bitsVal bW) true]) =
      ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], [], List.replicate (bitsVal bW) true,
        List.replicate (bitsVal bL) true] := by
    rw [uL, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
    funext t; fin_cases t <;> rfl
  have e3 : run uv (ofList (k := 24) [bc, bw, bh, bv, bL, bW, X, Lw, [], [],
      List.replicate (bitsVal bW) true, List.replicate (bitsVal bL) true]) =
      S3 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW) (bitsVal bL) := by
    rw [uv, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
    funext t; fin_cases t <;> rfl
  show run uv (run uL (run uW _)) = _
  rw [e1, e2, e3]

theorem run_widen (v W L : ℕ) :
    run widen (S3 bc bw bh bv bL bW X Lw v W L) = S4 bc bw bh bv bL bW X Lw v (W + v) L := by
  have e : run (prim (.copy 23 9)) (S3 bc bw bh bv bL bW X Lw v W L) =
      Function.update (Function.update (S3 bc bw bh bv bL bW X Lw v W L) 10
        (List.replicate W true)) 23 (List.replicate v true) := by
    funext t; fin_cases t <;> simp [run_prim, Prim.apply]
  show run (loop 23 (prim (.snoc 10 true))) (run (prim (.copy 23 9)) _) = _
  rw [e, run_inner (by decide), List.length_replicate]
  funext t; fin_cases t <;> simp

theorem run_ext (v U L : ℕ) : run ext (S4 bc bw bh bv bL bW X Lw v U L) =
    ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true, List.replicate U true,
      List.replicate L true, (List.replicate U false ++ pd Lw v).drop v] := by
  have e : run extPre (S4 bc bw bh bv bL bW X Lw v U L) =
      Function.update (GE (ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true,
        List.replicate U true, List.replicate L true, List.replicate U false, [], [], [], [], [],
        [], [], [], [], [], Lw]) 0) 17 (List.replicate v true) := by
    funext t
    fin_cases t <;> simp [extPre, GE, pd, seqs, run_prim, Prim.apply]
  have e2 : run ext (S4 bc bw bh bv bL bW X Lw v U L) = run (prim (.clear 23))
      (run (loop 17 PortReadTM.extBody) (run extPre (S4 bc bw bh bv bL bW X Lw v U L))) := rfl
  rw [e2, e, run_extLoop, List.length_replicate]
  funext t
  fin_cases t <;> simp [GE, run_prim, Prim.apply]

theorem run_pad (s : Tape.Store 24) (h17 : s 17 = []) : run pad s = s := by
  have h := run_loop_iter (σ := Unit) 17 (nop 16) (fun _ => s) id (fun _ => True)
    (fun _ w _ => by
      funext t; by_cases ht : t = 16
      · subst ht; simp [nop, run_prim, Prim.apply]
      · simp [nop, run_prim, Prim.apply, ht]) (fun _ _ => trivial) (s 10) () trivial
  have e : run (prim (.copy 17 10)) s = Function.update s 17 (s 10) := by
    simp [run_prim, Prim.apply]
  show run (loop 17 (nop 16)) (run (prim (.copy 17 10)) s) = s
  rw [e, h, ← h17]
  simp

theorem run_dropv (s : Tape.Store 24) : run dropv s =
    Function.update (Function.update s 22 ((s 22).drop (s 9).length)) 17 [] := by
  have h := run_loop_iter (σ := ℕ) 17 (prim (.tail 22))
    (fun j => Function.update s 22 ((s 22).drop j)) (· + 1) (fun _ => True)
    (fun j w _ => by
      funext t; by_cases ht : t = 22
      · subst ht; simp [run_prim, Prim.apply, List.tail_drop]
      · by_cases h17 : t = 17
        · subst h17; simp [run_prim, Prim.apply]
        · simp [run_prim, Prim.apply, ht, h17]) (fun _ _ => trivial) (s 9) 0 trivial
  have hi : ∀ n d, (fun x => x + 1)^[n] d = d + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro d; rw [Function.iterate_succ_apply', ih]; ring
  have e : run (prim (.copy 17 9)) s = Function.update (Function.update s 22 ((s 22).drop 0)) 17
      (s 9) := by
    funext t; by_cases ht : t = 17
    · subst ht; simp [run_prim, Prim.apply]
    · simp [run_prim, Prim.apply, ht]
  show run (loop 17 (prim (.tail 22))) (run (prim (.copy 17 9)) s) = _
  rw [e, h, hi, Nat.zero_add]

theorem run_rest (v W L : ℕ) (Lim : List Bool) (hW : Lim.length = W + v) :
    run (seqs pad [init, loop 17 body, mid, loop 17 body, dropv, fin])
      (ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true,
        List.replicate (W + v) true, List.replicate L true, Lim]) =
    ofList [outs X (!bh.isEmpty) (bitsVal Lim) L,
      Component.bitsBE W (nval X (!bh.isEmpty) (bitsVal Lim) X.length)] := by
  set U := W + v
  set en := !bh.isEmpty
  set lam := bitsVal Lim
  set E := (List.replicate U false ++ [true]).tail
  have hE : E.length = U := length_E U
  have hEv : bitsVal E = 1 % 2 ^ U := bitsVal_E U
  set S5 : Tape.Store 24 := ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true,
    List.replicate U true, List.replicate L true, Lim] with hS5
  have hp : run pad S5 = S5 := run_pad S5 rfl
  have h4 : run init S5 =
      ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true, List.replicate U true,
        List.replicate L true, Lim, E, List.replicate U false, [false], [], List.replicate L true,
        X, [], bh, List.replicate L false, List.replicate U false] := by
    funext t
    fin_cases t <;> simp [hS5, init, seqs, run_prim, Prim.apply, E]
  set S6 : Tape.Store 24 := ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true,
    List.replicate U true, List.replicate L true, Lim, E, List.replicate U false, [false], [],
    List.replicate L true, X, [], bh, List.replicate L false, List.replicate U false] with hS6
  have h5 : run (loop 17 body) S6 = Function.update (G S6 U L) 17 [] := by
    have := run_loop_body (s := S6) (W := U) (by simp [hS6, hW, U]) (by simp [hS6, hE])
      (by simp [hS6, hEv]) (by simp [hS6]) (List.replicate L true)
    rw [List.length_replicate] at this
    rw [← this]
    congr 1
    exact (G_zero (by simp [hS6]) (by simp [hS6]) (by simp [hS6]) (by simp [hS6])
      (by simp [hS6])).symm
  set O := outs X en lam L
  have h6 : run mid (Function.update (G S6 U L) 17 []) =
      ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true, List.replicate U true,
        List.replicate L true, Lim, E, List.replicate U false, [false], [], X, X, [], bh, [],
        List.replicate U false, O] := by
    have hO : (List.replicate L false ++ outs X en lam L).drop L = O := by
      rw [List.drop_append_of_le_length (by simp)]; simp [O]
    funext t
    fin_cases t <;> simp [mid, seqs, run_prim, Prim.apply, G, hS6, hO, en, lam]
  set S7 : Tape.Store 24 := ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], List.replicate v true,
    List.replicate U true, List.replicate L true, Lim, E, List.replicate U false, [false], [], X,
    X, [], bh, [], List.replicate U false, O] with hS7
  have h7 : run (loop 17 body) S7 = Function.update (G S7 U X.length) 17 [] := by
    have := run_loop_body (s := S7) (W := U) (by simp [hS7, hW, U]) (by simp [hS7, hE])
      (by simp [hS7, hEv]) (by simp [hS7]) X
    rw [← this]
    congr 1
    exact (G_zero (by simp [hS7]) (by simp [hS7]) (by simp [hS7]) (by simp [hS7])
      (by simp [hS7])).symm
  have e : run (seqs pad [init, loop 17 body, mid, loop 17 body, dropv, fin]) S5 =
      run fin (run dropv (run (loop 17 body) (run mid (run (loop 17 body) (run init
        (run pad S5)))))) := rfl
  rw [e, hp, h4, h5, h6, h7, run_dropv]
  have hd := drop_bitsBE W v (nval X en lam X.length)
  funext t
  fin_cases t <;> simp [fin, seqs, run_prim, Prim.apply, G, hS7, en, lam, hd, U]

end Run

/-- **The program**: the output bits of the first pass and the count of the second. -/
theorem run_prog (bc bw bh bv bL bW X Lw : List Bool) :
    run prog1 (S0 bc bw bh bv bL bW X Lw) =
      ofList [outs X (!bh.isEmpty) (bitsVal (pd Lw (bitsVal bv))) (bitsVal bL),
        Component.bitsBE (bitsVal bW) (nval X (!bh.isEmpty) (bitsVal (pd Lw (bitsVal bv))) X.length)] := by
  have e : run prog1 (S0 bc bw bh bv bL bW X Lw) =
      run (seqs pad [init, loop 17 body, mid, loop 17 body, dropv, fin])
        (run ext (run widen (run (seq uW (seq uL uv)) (S0 bc bw bh bv bL bW X Lw)))) := rfl
  rw [e, run_units, run_widen, run_ext, drop_replicate_append,
    run_rest _ _ _ _ _ _ _ _ _ _ _ _ (by simp [length_pd]), bitsVal_replicate_false_append]

/-! ### The meaning -/

theorem inputStore_eq (c w h v L W : ℕ) (x lp : List ℕ) :
    QueryRead.inputStore 24 [c, w, h, v, L, W] [x, lp] =
      S0 (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size h) h)
        (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        (x.flatMap (Component.bitsBE w)) (lp.flatMap (Component.bitsBE v)) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, QueryRead, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (hx : QueryRead.Admissible ps xs) :
    ∃ c w h v L W x lp, ps = [c, w, h, v, L, W] ∧ xs = [x, lp] ∧ x.length = c ∧
      (∀ y ∈ x, y < 2 ^ w) ∧ lp.length = h ∧ ∀ y ∈ lp, y < 2 ^ v := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := hx
  match ps, xs, hps, hxl with
  | [c, w, h, v, L, W], [x, lp], _, _ =>
    simp only [QueryRead, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    refine ⟨c, w, h, v, L, W, x, lp, rfl, rfl, ?_, ?_, ?_, ?_⟩
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1.1
    · simpa [Component.env, Size.eval, List.lookup] using hsh.1.2
    · simpa [Component.env, Size.eval, List.lookup] using hsh.2.1
    · simpa [Component.env, Size.eval, List.lookup] using hsh.2.2

theorem outputStore_eq (c w h v L W : ℕ) (ys : List Bool) (k : ℕ) :
    QueryRead.outputStore0 24 [c, w, h, v, L, W] [fit L (bitsToNats ys), [k]] =
      ofList [(fit L (bitsToNats ys)).flatMap (Component.bitsBE 1), Component.bitsBE W k] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, QueryRead, pt, Component.env, Size.eval, List.lookup]

/-- **Correctness**: the program maps the input words to the output words. -/
theorem run_correct (c w h v L W : ℕ) (x lp : List ℕ) (hxl : x.length = c)
    (hlp : lp.length = h) (hlpv : ∀ y ∈ lp, y < 2 ^ v) :
    run prog1 (QueryRead.inputStore 24 [c, w, h, v, L, W] [x, lp]) =
      QueryRead.outputStore0 24 [c, w, h, v, L, W]
        (QueryRead.meaning [c, w, h, v, L, W] [x, lp] []) := by
  rw [inputStore_eq, run_prog, bitsVal_bitsBE_size, bitsVal_bitsBE_size, bitsVal_bitsBE_size, en_eq]
  set X := x.flatMap (Component.bitsBE w)
  set bs := portWord w h (fit c x) (elem [x, lp] 1) with hbs
  have hm : QueryRead.meaning [c, w, h, v, L, W] [x, lp] [] =
      [fit L (bitsToNats bs), [bs.length % 2 ^ W]] := rfl
  rw [hm, outputStore_eq, PortReadTM.fit_bitsToNats, bitsBE_mod]
  have hbs' : bs = if decide (h ≠ 0) then X.take (bitsVal (pd (lp.flatMap (Component.bitsBE v)) v))
      else X := by
    rw [hbs, portWord, fit_of_length hxl]
    by_cases h0 : h = 0
    · simp [h0, unchunk, X]
    · obtain ⟨l0, r, rfl⟩ : ∃ l0 r, lp = l0 :: r := by
        cases lp with
        | nil => simp at hlp; omega
        | cons l0 r => exact ⟨l0, r, rfl⟩
      have hl0 : l0 < 2 ^ v := hlpv l0 (by simp)
      have : pd ((l0 :: r).flatMap (Component.bitsBE v)) v = Component.bitsBE v l0 := by
        rw [pd_eq_take (by simp), List.flatMap_cons, List.take_left' (by simp)]
      rw [List.flatMap_cons] at this
      simp [h0, unchunk, X, elem, port, this, bitsVal_bitsBE, Nat.mod_eq_of_lt hl0]
  congr 2
  · simp only [outs, List.map_inj_left, outBit_eq_getD, hbs']
    intro i _; trivial
  · rw [PortReadTM.nval_eq, hbs']
    split_ifs <;> simp

/-! ### The machine -/

theorem wf : prog1.WF := wf_of_wfB rfl
theorem coinFree : prog1.CoinFree := rfl

theorem obl_widen : widen.Obl := .seq (.prim _) (.loop _ (.prim _))

theorem obl_main : main.Obl := by
  simp only [main, ext, extPre, pad, init, mid, dropv, seqs, PortReadTM.extBody, push, sin,
    setZero, nop]
  repeat' first
    | exact obl_body
    | apply Obl.prim
    | apply Obl.seq
    | apply Obl.loop
    | (apply Obl.ifBit <;> [skip; skip; rfl])

/-- The public tapes: `h`, `v`, `L`, `W` and the scratch tape of `unaryB`. -/
abbrev P : Finset (Fin 24) := {2, 3, 4, 5, 8}

theorem obp : ObP P prog1 := by
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_))
  have h0 : ObP P widen := by
    refine ObP.of_obl obl_widen rfl fun t ht => ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  have h1 : ObP P main := by
    refine ObP.of_obl obl_main rfl fun t ht => ?_
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  have h2 : ObP P fin := by
    simp only [fin, seqs]
    obp_tac
  exact .seq h0 (.seq h1 h2)

theorem hP : ∀ i ∈ P, ParamOrBlank QueryRead i.val := by
  intro i hi
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, QueryRead]

/-! ### Running time: upper bound -/

theorem f1_tail : F1 (seq main fin) := rfl

theorem cntU_extPre (M : ℕ) : cntU M extPre = 8 * M + 12 := by
  simp only [extPre, cntU, seqs, setZero, Prim.pad]; ring
theorem cntU_init (M : ℕ) : cntU M init = 28 * M + 42 := by
  simp only [init, cntU, seqs, setZero, sin, Prim.pad]; ring
theorem cntU_mid (M : ℕ) : cntU M mid = 14 * M + 21 := by
  simp only [mid, cntU, seqs, setZero, Prim.pad]; ring
theorem cntU_fin (M : ℕ) : cntU M fin = 48 * M + 72 := by
  simp only [fin, cntU, seqs, Prim.pad]; ring

/-- The charged time of the phases after the widening. -/
theorem cnt_tail_le (M : ℕ) (s : Tape.Store 24) :
    cnt M (seq main fin) s ≤
      (1 + (s 9).length + (s 10).length + (s 11).length + (s 6).length) * (200 * M + 400) := by
  set r0 := run extPre s
  set s1 := run ext s
  set r1 := run (prim (.copy 17 10)) s1
  set s2 := run init (run pad s1)
  set s3 := run (loop 17 body) s2
  set s4 := run mid s3
  set s5 := run (loop 17 body) s4
  set r5 := run (prim (.copy 17 9)) s5
  have e : cnt M (seq main fin) s = (cnt M extPre s + (cnt M (loop 17 PortReadTM.extBody) r0 +
      cnt M (prim (.clear 23)) (run (loop 17 PortReadTM.extBody) r0))) +
      ((cnt M (prim (.copy 17 10)) s1 + cnt M (loop 17 (nop 16)) r1) +
      (cnt M init (run pad s1) + (cnt M (loop 17 body) s2 + (cnt M mid s3 +
      (cnt M (loop 17 body) s4 + (cnt M (prim (.copy 17 9)) s5 +
        cnt M (loop 17 (prim (.tail 22))) r5)))))) + cnt M fin (run dropv s5) := rfl
  -- the loop counters
  have p10 : s1 10 = s 10 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have p11 : s1 11 = s 11 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have p6 : s1 6 = s 6 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have p9 : s1 9 = s 9 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have q11 : run pad s1 11 = s1 11 := run_eq_of_preserves pad rfl (preserves_of_preservesB rfl) s1
  have q6 : run pad s1 6 = s1 6 := run_eq_of_preserves pad rfl (preserves_of_preservesB rfl) s1
  have q9 : run pad s1 9 = s1 9 := run_eq_of_preserves pad rfl (preserves_of_preservesB rfl) s1
  have i6 : s2 6 = run pad s1 6 := run_eq_of_preserves init rfl (preserves_of_preservesB rfl) _
  have i9 : s2 9 = run pad s1 9 := run_eq_of_preserves init rfl (preserves_of_preservesB rfl) _
  have l6 : s3 6 = s2 6 := run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) _
  have l9 : s3 9 = s2 9 := run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) _
  have m9 : s4 9 = s3 9 := run_eq_of_preserves mid rfl (preserves_of_preservesB rfl) _
  have n9 : s5 9 = s4 9 := run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) _
  have c0 : (r0 17).length = (s 9).length := by simp [r0, extPre, seqs, run_prim, Prim.apply]
  have c1 : (r1 17).length = (s 10).length := by simp [r1, run_prim, Prim.apply, p10]
  have c2 : (s2 17).length = (s 11).length := by
    simp [s2, init, seqs, run_prim, Prim.apply, q11, p11]
  have c4 : (s4 17).length = (s 6).length := by
    simp [s4, mid, seqs, run_prim, Prim.apply, l6, i6, q6, p6]
  have c5 : (r5 17).length = (s 9).length := by
    simp [r5, run_prim, Prim.apply, n9, m9, l9, i9, q9, p9]
  -- the loops
  have l0 := cnt_loop_le M 17 PortReadTM.extBody r0 (R := 4 * M + 7)
    fun j _ => (cnt_le_cntU M _ rfl _).trans (PortReadTM.cntU_extBody M).le
  have l1 := cnt_loop_le M 17 (nop 16) r1 (R := 2 * M + 3)
    fun j _ => (cnt_le_cntU M _ rfl _).trans (by simp [cntU, nop, Prim.pad])
  have l2 := cnt_loop_le M 17 body s2 (R := 22 * M + 36)
    fun j _ => (cnt_le_cntU M body rfl _).trans (cntU_body M).le
  have l4 := cnt_loop_le M 17 body s4 (R := 22 * M + 36)
    fun j _ => (cnt_le_cntU M body rfl _).trans (cntU_body M).le
  have l5 := cnt_loop_le M 17 (prim (.tail 22)) r5 (R := 2 * M + 3)
    fun j _ => (cnt_le_cntU M _ rfl _).trans (by simp [cntU, Prim.pad])
  rw [c0] at l0; rw [c1] at l1; rw [c2] at l2; rw [c4] at l4; rw [c5] at l5
  -- the straight parts
  have k0 : cnt M extPre s ≤ 8 * M + 12 :=
    (cnt_le_cntU M extPre rfl s).trans (cntU_extPre M).le
  have k1 : cnt M init (run pad s1) ≤ 28 * M + 42 :=
    (cnt_le_cntU M init rfl (run pad s1)).trans (cntU_init M).le
  have k2 : cnt M mid s3 ≤ 14 * M + 21 :=
    (cnt_le_cntU M mid rfl s3).trans (cntU_mid M).le
  have k3 : cnt M fin (run dropv s5) ≤ 48 * M + 72 :=
    (cnt_le_cntU M fin rfl (run dropv s5)).trans (cntU_fin M).le
  have kp : ∀ (q : Prim 24) (u : Tape.Store 24), q.pad = 0 → cnt M (prim q) u ≤ 2 * M + 3 :=
    fun q u h => by simp only [cnt, h]; omega
  have k4 := kp (.clear 23) (run (loop 17 PortReadTM.extBody) r0) rfl
  have k5 := kp (.copy 17 10) s1 rfl
  have k6 := kp (.copy 17 9) s5 rfl
  rw [e]
  nlinarith

/-- The time of a unary conversion, charged at `M`. -/
theorem exactTime_unaryB_le {src dst : Fin 24} (h1 : src ≠ 8) (h2 : src ≠ 14) (h3 : src ≠ dst)
    (h4 : src ≠ 15) (h6 : (8 : Fin 24) ≠ dst) (h8 : (14 : Fin 24) ≠ dst) (h10 : dst ≠ 15)
    (s : Tape.Store 24) (hrem : s 8 = []) (hcnt : s 14 = []) (hdst : s dst = []) (htmp : s 15 = [])
    {M : ℕ} (hM : maxLen s ≤ M) (hv : bitsVal (s src) ≤ M) :
    exactTime (unaryB src 8 14 dst 15) s ≤ 20 * ((s src).length + bitsVal (s src) + 1) * (M + 1) :=
  (exactTime_le_cnt _ s (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 s
    hrem hcnt hdst htmp hM hv)).trans
    (cnt_unaryB_le h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 s hrem hcnt hdst htmp M)

theorem iter_widen (X : Tape.Store 24) (d : ℕ) (w : List Bool) : ∀ j,
    (roundStep 23 (prim (.snoc 10 true)))^[j]
      (Function.update (Function.update X 10 (List.replicate d true)) 23 w) =
      Function.update (Function.update X 10 (List.replicate (d + j) true)) 23 (w.drop j)
  | 0 => by simp
  | j + 1 => by
    rw [Function.iterate_succ_apply', iter_widen X d w j, roundStep]
    funext t
    by_cases h23 : t = 23
    · subst h23; simp [tailAt, run_prim, Prim.apply, List.tail_drop]
    · by_cases h10 : t = 10
      · subst h10; simp [tailAt, run_prim, Prim.apply, List.replicate_succ', ← Nat.add_assoc]
      · simp [tailAt, run_prim, Prim.apply, h10, h23]

theorem time_widen (X : Tape.Store 24) (v W : ℕ) (h9 : X 9 = List.replicate v true)
    (h10 : X 10 = List.replicate W true) {M : ℕ} (hM : maxLen X ≤ M) (hWv : W + v ≤ M) :
    exactTime widen X ≤ 2 * M + 5 + v * (4 * M + 9) := by
  have e : run (prim (.copy 23 9)) X =
      Function.update (Function.update X 10 (List.replicate W true)) 23 (List.replicate v true) := by
    funext t; by_cases h : t = 23
    · subst h; simp [run_prim, Prim.apply, h9]
    · by_cases h' : t = 10
      · subst h'; simp [run_prim, Prim.apply, h10]
      · simp [run_prim, Prim.apply, h, h']
  have hml : MaxLe M widen X := by
    refine ⟨hM, ?_⟩
    show MaxLe M (loop 23 (prim (.snoc 10 true))) (run (prim (.copy 23 9)) X)
    rw [e]
    intro j hj
    simp only [Function.update_self, List.length_replicate] at hj
    rw [iter_widen]
    have hb : maxLen (Function.update (Function.update X 10 (List.replicate (W + j) true)) 23
        ((List.replicate v true).drop j)) ≤ M :=
      maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hM (by simp; omega)) (by simp; omega)
    exact ⟨hb, (maxLen_tailAt _ _).trans hb⟩
  refine (exactTime_le_cnt _ _ hml).trans ?_
  have hl := cnt_loop_le M 23 (prim (.snoc 10 true)) (run (prim (.copy 23 9)) X) (R := 2 * M + 5)
    fun j _ => by simp only [cnt, Prim.pad]; omega
  have hc : (run (prim (.copy 23 9)) X 23).length = v := by rw [e]; simp
  rw [hc] at hl
  show cnt M (prim (.copy 23 9)) X + cnt M (loop 23 (prim (.snoc 10 true))) _ ≤ _
  simp only [cnt, Prim.pad] at hl ⊢
  nlinarith

section Time

variable (bc bw bh bv bL bW X Lw : List Bool)

theorem run_uW : run uW (S0 bc bw bh bv bL bW X Lw) =
    ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], [], List.replicate (bitsVal bW) true] := by
  rw [uW, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> rfl

theorem run_uL : run uL (ofList (k := 24) [bc, bw, bh, bv, bL, bW, X, Lw, [], [],
    List.replicate (bitsVal bW) true]) =
    ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], [], List.replicate (bitsVal bW) true,
      List.replicate (bitsVal bL) true] := by
  rw [uL, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> rfl

theorem run_uv : run uv (ofList (k := 24) [bc, bw, bh, bv, bL, bW, X, Lw, [], [],
    List.replicate (bitsVal bW) true, List.replicate (bitsVal bL) true]) =
    S3 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW) (bitsVal bL) := by
  rw [uv, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> rfl

theorem maxLen_S0_le :
    maxLen (S0 bc bw bh bv bL bW X Lw) ≤
      bc.length + bw.length + bh.length + bv.length + bL.length + bW.length + X.length +
        Lw.length := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

/-- **Upper bound** on the running time. -/
theorem time_upper (hW : bW.length ≤ bitsVal bW) (hL : bL.length ≤ bitsVal bL)
    (hv : bv.length ≤ bitsVal bv) :
    exactTime prog1 (S0 bc bw bh bv bL bW X Lw) ≤
      3000 * (X.length + bitsVal bL + bitsVal bW + bitsVal bv + 1) *
        (bc.length + bw.length + bh.length + bv.length + bL.length + bW.length + X.length +
          Lw.length + bitsVal bL + bitsVal bW + bitsVal bv + 1) := by
  have h0 := maxLen_S0_le bc bw bh bv bL bW X Lw
  have e : exactTime prog1 (S0 bc bw bh bv bL bW X Lw) =
      exactTime uW (S0 bc bw bh bv bL bW X Lw) +
        (exactTime uL (run uW (S0 bc bw bh bv bL bW X Lw)) +
          (exactTime uv (run uL (run uW (S0 bc bw bh bv bL bW X Lw))) +
            (exactTime widen (run uv (run uL (run uW (S0 bc bw bh bv bL bW X Lw)))) +
              exactTime (seq main fin) (run widen (run uv (run uL (run uW
                (S0 bc bw bh bv bL bW X Lw)))))))) := rfl
  rw [e, run_uW, run_uL, run_uv, run_widen]
  generalize hA : bc.length + bw.length + bh.length + bv.length + bL.length + bW.length +
    X.length + Lw.length = A at h0
  generalize hM : A + bitsVal bW + bitsVal bL + bitsVal bv + 1 = M
  have u1 := exactTime_unaryB_le (src := 5) (dst := 10) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (S0 bc bw bh bv bL bW X Lw) rfl rfl rfl rfl
    (M := M) (by omega) (by simp; omega)
  have u2 := exactTime_unaryB_le (src := 4) (dst := 11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], [], List.replicate (bitsVal bW) true]) rfl rfl
    rfl rfl (M := M) (by
      refine maxLen_ofList_le fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp) <;> omega) (by simp; omega)
  have u3 := exactTime_unaryB_le (src := 3) (dst := 9) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (ofList [bc, bw, bh, bv, bL, bW, X, Lw, [], [], List.replicate (bitsVal bW) true,
      List.replicate (bitsVal bL) true]) rfl rfl rfl rfl (M := M) (by
      refine maxLen_ofList_le fun x hx => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        (try simp) <;> omega) (by simp; omega)
  have S3le : maxLen (S3 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW) (bitsVal bL)) ≤ M := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp) <;> omega
  have u4 := time_widen (S3 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW) (bitsVal bL))
    (bitsVal bv) (bitsVal bW) rfl rfl S3le (by omega)
  have S4le : maxLen (S4 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW + bitsVal bv)
      (bitsVal bL)) ≤ M := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      (try simp) <;> omega
  have u5 := (exactTime_le_cnt _ _ (maxLe_of_f1 (by omega) _ f1_tail _ S4le)).trans
    (cnt_tail_le M (S4 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW + bitsVal bv)
      (bitsVal bL)))
  simp at u1 u2 u3 u5
  subst hM
  simp only [uW, uL, uv]
  generalize exactTime (unaryB (k := 24) 5 8 14 10 15) _ = T1 at u1 ⊢
  generalize exactTime (unaryB (k := 24) 4 8 14 11 15) _ = T2 at u2 ⊢
  generalize exactTime (unaryB (k := 24) 3 8 14 9 15) _ = T3 at u3 ⊢
  generalize exactTime widen _ = T4 at u4 ⊢
  generalize exactTime (seq main fin) _ = T5 at u5 ⊢
  generalize bitsVal bW = W at *
  generalize bitsVal bL = L at *
  generalize bitsVal bv = v at *
  generalize X.length = x at *
  nlinarith

end Time

/-! ### Running time: lower bound -/

/-- The tapes whose words stay in place during the passes. -/
def keptB (t : Fin 24) : Bool := decide (t.val < 8) || t.val == 10 || t.val == 11

theorem kept_ext : ∀ t : Fin 24, keptB t = true → preservesB t ext = true := by decide
theorem kept_init : ∀ t : Fin 24, keptB t = true → preservesB t init = true := by decide
theorem kept_mid : ∀ t : Fin 24, keptB t = true → preservesB t mid = true := by decide
theorem kept_body : ∀ t : Fin 24, keptB t = true → preservesB t body = true := by decide
theorem kept_copy : ∀ t : Fin 24, keptB t = true →
    preservesB t (prim (.copy 17 10) : Prog 24) = true := by decide
theorem kept_nop : ∀ t : Fin 24, keptB t = true → preservesB t (nop 16 : Prog 24) = true := by
  decide
theorem kept_pad : ∀ t : Fin 24, keptB t = true → preservesB t pad = true := by decide
theorem kept_ne : ∀ t : Fin 24, keptB t = true → t ≠ 17 := by decide

/-- Three loops of the tail sweep every kept word. -/
theorem tail_lower (s : Tape.Store 24) (t : Fin 24) (ht : keptB t = true) :
    ((s 10).length + (s 11).length + (s 6).length) * (2 * (s t).length + 4) ≤
      exactTime (seq main fin) s := by
  have pr : ∀ p : Prog 24, p.CoinFree → preservesB t p = true → ∀ u, run p u t = u t :=
    fun p hc h u => run_eq_of_preserves p hc (preserves_of_preservesB h) u
  have h17 := kept_ne t ht
  set s1 := run ext s
  set r1 := run (prim (.copy 17 10)) s1
  set s2 := run init (run pad s1)
  set s3 := run (loop 17 body) s2
  set s4 := run mid s3
  have e : exactTime (seq main fin) s = exactTime ext s +
      ((exactTime (prim (.copy 17 10)) s1 + exactTime (loop 17 (nop 16)) r1) +
      (exactTime init (run pad s1) + (exactTime (loop 17 body) s2 + (exactTime mid s3 +
      (exactTime (loop 17 body) s4 + exactTime dropv (run (loop 17 body) s4)))))) +
      exactTime fin (run dropv (run (loop 17 body) s4)) := rfl
  have l1 := le_exactTime_loop 17 t (nop 16) rfl h17
    (preserves_of_preservesB (kept_nop t ht)) r1
  have l2 := le_exactTime_loop 17 t body rfl h17 (preserves_of_preservesB (kept_body t ht)) s2
  have l3 := le_exactTime_loop 17 t body rfl h17 (preserves_of_preservesB (kept_body t ht)) s4
  have a1 : s1 t = s t := pr ext rfl (kept_ext t ht) s
  have a2 : r1 t = s t := by rw [← a1]; exact pr (prim (.copy 17 10)) rfl (kept_copy t ht) s1
  have a3 : s2 t = s t := by
    simp only [s2]; rw [pr init rfl (kept_init t ht), pr pad rfl (kept_pad t ht), a1]
  have a4 : s4 t = s t := by
    simp only [s4, s3]; rw [pr mid rfl (kept_mid t ht),
      pr (loop 17 body) rfl (by simp [preservesB, kept_body t ht, Ne.symm h17]), a3]
  have p10 : s1 10 = s 10 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have p11 : s1 11 = s 11 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have p6 : s1 6 = s 6 := run_eq_of_preserves ext rfl (preserves_of_preservesB rfl) s
  have q11 : run pad s1 11 = s1 11 := run_eq_of_preserves pad rfl (preserves_of_preservesB rfl) s1
  have q6 : run pad s1 6 = s1 6 := run_eq_of_preserves pad rfl (preserves_of_preservesB rfl) s1
  have i6 : s2 6 = run pad s1 6 := run_eq_of_preserves init rfl (preserves_of_preservesB rfl) _
  have l6 : s3 6 = s2 6 := run_eq_of_preserves (loop 17 body) rfl (preserves_of_preservesB rfl) _
  have c1 : (r1 17).length = (s 10).length := by simp [r1, run_prim, Prim.apply, p10]
  have c2 : (s2 17).length = (s 11).length := by
    simp [s2, init, seqs, run_prim, Prim.apply, q11, p11]
  have c4 : (s4 17).length = (s 6).length := by
    simp [s4, mid, seqs, run_prim, Prim.apply, l6, i6, q6, p6]
  rw [a2, c1] at l1; rw [a3, c2] at l2; rw [a4, c4] at l3
  rw [e]
  nlinarith

/-- **Lower bound** on the running time. -/
theorem time_lower (bc bw bh bv bL bW X Lw : List Bool) :
    (X.length + bitsVal bL + bitsVal bW + bitsVal bv + 1) *
        (bc.length + bw.length + bh.length + bv.length + bL.length + bW.length + X.length +
          Lw.length + bitsVal bL + bitsVal bW + bitsVal bv + 1) ≤
      20 * exactTime prog1 (S0 bc bw bh bv bL bW X Lw) := by
  have e : exactTime prog1 (S0 bc bw bh bv bL bW X Lw) =
      exactTime uW (S0 bc bw bh bv bL bW X Lw) +
        (exactTime uL (run uW (S0 bc bw bh bv bL bW X Lw)) +
          (exactTime uv (run uL (run uW (S0 bc bw bh bv bL bW X Lw))) +
            (exactTime widen (run uv (run uL (run uW (S0 bc bw bh bv bL bW X Lw)))) +
              exactTime (seq main fin) (run widen (run uv (run uL (run uW
                (S0 bc bw bh bv bL bW X Lw)))))))) := rfl
  have f : 2 * maxLen (S0 bc bw bh bv bL bW X Lw) + 3 ≤
      exactTime uW (S0 bc bw bh bv bL bW X Lw) :=
    (le_exactTime_seq_left (prim (.copy 8 5)) _ _).trans' (by simp [exactTime, Prim.pad])
  have m : ∀ t : Fin 24, (S0 bc bw bh bv bL bW X Lw t).length ≤
      maxLen (S0 bc bw bh bv bL bW X Lw) := length_le_maxLen _
  have m0 := m 0; have m1 := m 1; have m2 := m 2; have m3 := m 3; have m4 := m 4
  have m5 := m 5; have m6 := m 6; have m7 := m 7
  rw [e, run_uW, run_uL, run_uv, run_widen]
  set s4 := S4 bc bw bh bv bL bW X Lw (bitsVal bv) (bitsVal bW + bitsVal bv) (bitsVal bL)
  have t0 := tail_lower s4 0 rfl
  have t1 := tail_lower s4 1 rfl
  have t2 := tail_lower s4 2 rfl
  have t3 := tail_lower s4 3 rfl
  have t4 := tail_lower s4 4 rfl
  have t5 := tail_lower s4 5 rfl
  have t6 := tail_lower s4 6 rfl
  have t7 := tail_lower s4 7 rfl
  have t10 := tail_lower s4 10 rfl
  have t11 := tail_lower s4 11 rfl
  simp [s4] at t0 t1 t2 t3 t4 t5 t6 t7 t10 t11
  simp at m0 m1 m2 m3 m4 m5 m6 m7
  generalize exactTime uW _ = T1 at f ⊢
  generalize exactTime (seq main fin) _ = T5 at t0 t1 t2 t3 t4 t5 t6 t7 t10 t11 ⊢
  generalize maxLen _ = Q at f m0 m1 m2 m3 m4 m5 m6 m7
  nlinarith

/-! ### The implementation -/

theorem canon_eq (c w h v L W : ℕ) :
    canon QueryRead 24 [c, w, h, v, L, W] =
      S0 (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size h) h)
        (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        ((List.replicate c 0).flatMap (Component.bitsBE w))
        ((List.replicate h 0).flatMap (Component.bitsBE v)) := by
  rw [canon, show QueryRead.zeroInputs [c, w, h, v, L, W] =
    [List.replicate c 0, List.replicate h 0] by
    simp [Component.zeroInputs, QueryRead, pt, Component.env, Size.eval, List.lookup], inputStore_eq]

/-! ### The machine

The machine first reads the word of `h` (`MultiTapeTM.branch`), then runs one of two programs on
`24` of its `28` tapes (`MultiTapeTM.extendTapes`, through `hideLow`): the tapes `0`–`3` (resp.
`0`–`2`) of the program are blank extra tapes, so it never sees the words of `c`, `w`, `h` (and
`v` when `h = 0`), whose lengths it would otherwise pay on every sweep.

* `h = 0`: `prog1` with the words of `c`, `w`, `h`, `v` blank, so that it counts in `W` bits and
  never converts `v` to unary;
* `h ≠ 0`: the word of `h` replaced by the one-bit word `1`, a loop of `h v` empty rounds over
  the word of the length region, then `prog1`; it sees `v`, where `v ≤ h v`.

Both end with `relayC`: the outputs moved past the parameter tapes, their first copies cleared. -/

/-- `h v` empty rounds. -/
def padL : Prog 24 := seq (prim (.copy 17 7)) (loop 17 (nop 16))

theorem run_padL (s : Tape.Store 24) (h17 : s 17 = []) : run padL s = s := by
  have h := run_loop_iter (σ := Unit) 17 (nop 16) (fun _ => s) id (fun _ => True)
    (fun _ w _ => by
      funext t; by_cases ht : t = 16
      · subst ht; simp [nop, run_prim, Prim.apply]
      · simp [nop, run_prim, Prim.apply, ht]) (fun _ _ => trivial) (s 7) () trivial
  have e : run (prim (.copy 17 7)) s = Function.update s 17 (s 7) := by
    simp [run_prim, Prim.apply]
  show run (loop 17 (nop 16)) (run (prim (.copy 17 7)) s) = s
  rw [e, h, ← h17]
  simp

theorem run_mark (bh bv bL bW X Lw : List Bool) :
    run (prim (.eq 8 8 2)) (S0 [] [] bh bv bL bW X Lw) = S0 [] [] [true] bv bL bW X Lw := by
  funext t; fin_cases t <;> simp [run_prim, Prim.apply]

/-- The program when `h ≠ 0`. -/
def progB : Prog 24 := seq (prim (.eq 8 8 2)) (seq padL prog1)

/-- The two programs, with the outputs after the parameter tapes. -/
def pA : Prog 24 := relayC QueryRead prog1
def pB : Prog 24 := relayC QueryRead progB

/-- The tapes the two programs see. -/
def eA : Fin 24 ↪ Fin 28 := hideLow 24 4 4 le_rfl
def eB : Fin 24 ↪ Fin 28 := hideLow 24 3 4 (by norm_num)

theorem eA_val (j : Fin 24) : (eA j).val = if j.val < 4 then 24 + j.val else j.val :=
  hideLow_val 24 4 4 _ j

theorem eB_val (j : Fin 24) : (eB j).val = if j.val < 3 then 24 + j.val else j.val :=
  hideLow_val 24 3 4 _ j

/-- **The machine**. -/
noncomputable def tm : Turing.MultiTapeTM 28 Bool (Option (pB.State ⊕ pA.State)) :=
  Turing.MultiTapeTM.branch 2 ((Exact.detOf (compile pB)).extendTapes eB)
    ((Exact.detOf (compile pA)).extendTapes eA)

/-- The steps: one to read the word of `h`, then the selected program. -/
def steps (ps : List ℕ) : ℕ :=
  if ps.getD 2 0 = 0 then exactTime pA (fun j => canon QueryRead 28 ps (eA j)) + 1
  else exactTime pB (fun j => canon QueryRead 28 ps (eB j)) + 1

theorem inputStore_eA (c w h v L W : ℕ) (x lp : List ℕ) :
    (fun j => QueryRead.inputStore 28 [c, w, h, v, L, W] [x, lp] (eA j)) =
      S0 [] [] [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
        (x.flatMap (Component.bitsBE w)) (lp.flatMap (Component.bitsBE v)) := by
  funext j
  simp only [Component.inputStore, eA_val]
  fin_cases j <;> simp [Component.words, QueryRead, pt, Component.env, Size.eval, List.lookup]

theorem inputStore_eB (c w h v L W : ℕ) (x lp : List ℕ) :
    (fun j => QueryRead.inputStore 28 [c, w, h, v, L, W] [x, lp] (eB j)) =
      S0 [] [] [] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) (x.flatMap (Component.bitsBE w)) (lp.flatMap (Component.bitsBE v)) := by
  funext j
  simp only [Component.inputStore, eB_val]
  fin_cases j <;> simp [Component.words, QueryRead, pt, Component.env, Size.eval, List.lookup]

theorem zeroInputs_eq (c w h v L W : ℕ) :
    QueryRead.zeroInputs [c, w, h, v, L, W] = [List.replicate c 0, List.replicate h 0] := by
  simp [Component.zeroInputs, QueryRead, pt, Component.env, Size.eval, List.lookup]

/-- Without a length region, `prog1` computes the same with the words of `c`, `w`, `v` blank. -/
theorem run_A (bc bw bv bL bW X Lw : List Bool) :
    run prog1 (S0 [] [] [] [] bL bW X Lw) = run prog1 (S0 bc bw [] bv bL bW X Lw) := by
  rw [run_prog, run_prog]
  have ho : ∀ a, outBit X false a = fun i => X.getD i false := fun a => funext fun i => by
    simp [outBit]
  have hv : ∀ a, valid X false a = fun i => decide (i < X.length) := fun a => funext fun i => by
    simp [valid]
  simp only [outs, nval, ho, hv, List.isEmpty_nil, Bool.not_true]

/-- With a length region, `progB` computes what `prog1` computes. -/
theorem run_B (bc bw bh bv bL bW X Lw : List Bool) (hb : bh ≠ []) :
    run progB (S0 [] [] [] bv bL bW X Lw) = run prog1 (S0 bc bw bh bv bL bW X Lw) := by
  show run prog1 (run padL (run (prim (.eq 8 8 2)) _)) = _
  rw [run_mark, run_padL _ (by simp), run_prog, run_prog]
  have : bh.isEmpty = false := by simpa [List.isEmpty_iff] using hb
  simp [this]

theorem wfB : progB.WF := wf_of_wfB rfl
theorem coinFreeB : progB.CoinFree := rfl

theorem obpB : ObP P progB := by
  have hp : ObP P padL := by simp only [padL, nop]; obp_tac
  have h2 : ObP P (prim (.eq 8 8 2) : Prog 24) := by obp_tac
  exact .seq h2 (.seq hp obp)

theorem hPA : ∀ j ∈ P, ParamOrBlank QueryRead (eA j).val := by
  intro j hj
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp [ParamOrBlank, QueryRead, eA_val]

theorem hPB : ∀ j ∈ P, ParamOrBlank QueryRead (eB j).val := by
  intro j hj
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl <;>
    simp [ParamOrBlank, QueryRead, eB_val]

theorem blank_after (ps : List ℕ) (xs : List (List ℕ)) (hps : ps.length = 6)
    (hxs : xs.length = 2) (l : Fin 28) (hl : 24 ≤ l.val) :
    QueryRead.inputStore 28 ps xs l = [] := by
  simp only [Component.inputStore, List.getD_eq_getElem?_getD]
  rw [List.getElem?_eq_none (by simp [Component.words, QueryRead, hps, hxs]; omega)]; rfl

theorem implements :
    (toComponent (Turing.MultiTapePTM.ofDeterministic tm :
      PM 28 (Option (pB.State ⊕ pA.State)))).Implements QueryRead steps := by
  refine implements_det tm QueryRead steps (fun _ => rfl) fun ps xs hx => ?_
  have hps : ps.length = 6 := hx.1
  have hxs : xs.length = 2 := hx.2.1.1
  have hs0 := blank_after ps xs hps hxs
  obtain ⟨c, w, h, v, L, W, x, lp, rfl, rfl, hxl, -, hlp, hlpv⟩ := admissible hx
  have hrun := run_correct c w h v L W x lp hxl hlp hlpv
  rw [inputStore_eq] at hrun
  by_cases h0 : h = 0
  · subst h0
    have hA : run prog1 (fun j => QueryRead.inputStore 28 [c, w, 0, v, L, W] [x, lp] (eA j)) =
        QueryRead.outputStore0 24 [c, w, 0, v, L, W]
          (QueryRead.meaning [c, w, 0, v, L, W] [x, lp] []) := by
      rw [inputStore_eA, run_A (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w)
        (Component.bitsBE (Nat.size v) v)]
      exact hrun
    refine ⟨_, ?_, fun i hi => place_hideLow_relayC QueryRead (k := 24) (m := 4) (d := 4) le_rfl (by decide) (by decide)
      (by decide) prog1 hps _ _ hs0 _ hA i hi⟩
    have ha := agree_canon_comp QueryRead eA hPA hx
    have ht : exactTime pA (fun j => QueryRead.inputStore 28 [c, w, 0, v, L, W] [x, lp] (eA j)) =
        exactTime pA (fun j => canon QueryRead 28 [c, w, 0, v, L, W] (eA j)) :=
      exactTime_relayC_congr QueryRead prog1 (obp.agree ha).1 (obp.agree ha).2.1
    have hst : steps [c, w, 0, v, L, W] = exactTime pA
        (fun j => QueryRead.inputStore 28 [c, w, 0, v, L, W] [x, lp] (eA j)) + 1 := by
      rw [steps, if_pos (show [c, w, 0, v, L, W].getD 2 0 = 0 from rfl), ht]
    rw [hst]
    exact detRun_branch_eq (by simp [Component.inputStore]; rfl)
      (detRun_progE eA pA (wf_relayC _ wf) (coinFree_relayC _ coinFree) _)
  · have hB : run progB (fun j => QueryRead.inputStore 28 [c, w, h, v, L, W] [x, lp] (eB j)) =
        QueryRead.outputStore0 24 [c, w, h, v, L, W]
          (QueryRead.meaning [c, w, h, v, L, W] [x, lp] []) := by
      rw [inputStore_eB, run_B (Component.bitsBE (Nat.size c) c) (Component.bitsBE (Nat.size w) w)
        (Component.bitsBE (Nat.size h) h) _ _ _ _ _ (by
          intro hh; have := congrArg List.length hh
          rw [Component.length_bitsBE, List.length_nil, Nat.size_eq_zero] at this; exact h0 this)]
      exact hrun
    refine ⟨_, ?_, fun i hi => place_hideLow_relayC QueryRead (k := 24) (m := 3) (d := 4) (by norm_num) (by decide)
      (by decide) (by decide) progB hps _ _ hs0 _ hB i hi⟩
    have ha := agree_canon_comp QueryRead eB hPB hx
    have ht : exactTime pB (fun j => QueryRead.inputStore 28 [c, w, h, v, L, W] [x, lp] (eB j)) =
        exactTime pB (fun j => canon QueryRead 28 [c, w, h, v, L, W] (eB j)) :=
      exactTime_relayC_congr QueryRead progB (obpB.agree ha).1 (obpB.agree ha).2.1
    have hst : steps [c, w, h, v, L, W] = exactTime pB
        (fun j => QueryRead.inputStore 28 [c, w, h, v, L, W] [x, lp] (eB j)) + 1 := by
      rw [steps, if_neg (by simpa using h0), ht]
    rw [hst]
    refine detRun_branch_ne ?_
      (detRun_progE eB pB (wf_relayC _ wfB) (coinFree_relayC _ coinFreeB) _)
    simp only [Component.inputStore]
    intro hh; have := congrArg List.length hh
    simp only [List.getD_eq_getElem?_getD] at this
    simp [Component.length_bitsBE, Nat.size_eq_zero] at this; exact h0 this

/-! ### Running time -/

theorem time_prim_le (p : Prim 24) (s : Tape.Store 24) {M : ℕ} (hs : maxLen s ≤ M) :
    exactTime (prim p) s ≤ 2 * (M + p.pad) + 3 := by
  simp only [exactTime]; omega

theorem time_prim_ge (p : Prim 24) (s : Tape.Store 24) : 2 * maxLen s + 3 ≤ exactTime (prim p) s := by
  simp only [exactTime]; omega

theorem padL_upper (s : Tape.Store 24) {M : ℕ} (hM : 1 ≤ M) (hs : maxLen s ≤ M) :
    exactTime padL s ≤ ((s 7).length + 1) * (4 * M + 20) := by
  refine (exactTime_le_cnt _ _ (maxLe_of_f1 hM padL rfl s hs)).trans ?_
  have e : cnt M padL s = 2 * M + 3 + cnt M (loop 17 (nop 16)) (Function.update s 17 (s 7)) := by
    simp [padL, cnt, Prim.pad, run_prim, Prim.apply]
  rw [e]
  have l := cnt_loop_le M 17 (nop 16) (Function.update s 17 (s 7)) (R := 2 * M + 3)
    fun _ _ => (cnt_le_cntU M (nop 16) rfl _).trans (by simp [nop, cntU, Prim.pad])
  simp only [Function.update_self] at l
  nlinarith

theorem padL_lower (s : Tape.Store 24) (t : Fin 24) (h16 : t ≠ 16) (h17 : t ≠ 17) :
    (s 7).length * (2 * (s t).length + 4) ≤ exactTime padL s := by
  have hp : (nop 16 : Prog 24).Preserves t := preserves_of_preservesB (by
    simp [nop, preservesB, Prim.writes, h16, Ne.symm h16])
  have l := le_exactTime_loop 17 t (nop 16) rfl h17 hp (Function.update s 17 (s 7))
  simp only [Function.update_self, Function.update_of_ne h17] at l
  have e : exactTime padL s = exactTime (prim (.copy 17 7)) s +
      exactTime (loop 17 (nop 16)) (Function.update s 17 (s 7)) := by
    simp [padL, exactTime_seq', run_prim, Prim.apply]
  omega

theorem up_core {T K F S F' B : ℕ} (hu : T ≤ K * F * S) (hF : F ≤ F') (hS : S ≤ B) :
    T ≤ K * (F' * B) :=
  hu.trans (by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul hF hS))

theorem lo_core {T K F S F' B : ℕ} (hl : F * S ≤ K * T) (hF : F' ≤ F) (hS : B ≤ S) :
    F' * B ≤ K * T :=
  (Nat.mul_le_mul hF hS).trans hl

/-- The time of `prog1` without a length region. -/
theorem boundA (L W n : ℕ) (X : List Bool) (lX : X.length = n) :
    exactTime prog1 (S0 [] [] [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X []) ≤
        9000 * ((n + L + W + 1) * (n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) ∧
      (n + L + W + 1) * (n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) ≤
        20 * exactTime prog1
          (S0 [] [] [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X []) := by
  have a4 := clog_le_size L; have a5 := clog_le_size W
  have b4 := size_le_clog L; have b5 := size_le_clog W
  have vL : bitsVal (Component.bitsBE (Nat.size L) L) = L := bitsVal_bitsBE_size L
  have vW : bitsVal (Component.bitsBE (Nat.size W) W) = W := bitsVal_bitsBE_size W
  have sL := size_le_self L; have sW := size_le_self W
  have hu := time_upper [] [] [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X []
    (by simp only [Component.length_bitsBE, vW]; exact sW)
    (by simp only [Component.length_bitsBE, vL]; exact sL) (by simp)
  have hl := time_lower [] [] [] [] (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X []
  generalize exactTime prog1 _ = T at hu hl ⊢
  simp only [List.length_nil, Component.length_bitsBE, lX, vL, vW, bitsVal_nil] at hu hl
  have hu' := up_core hu (F' := n + L + W + 1)
    (B := 3 * (n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) (by omega) (by omega)
  have hl' := lo_core hl (F' := n + L + W + 1)
    (B := n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) (by omega) (by omega)
  have e3 : (n + L + W + 1) * (3 * (n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) =
      3 * ((n + L + W + 1) * (n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) := by ring
  rw [e3] at hu'
  generalize (n + L + W + 1) * (n + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) = F at hu' hl' ⊢
  exact ⟨by omega, hl'⟩

/-- The time of `progB`, with a length region. -/
theorem boundB (v L W n g : ℕ) (X Lw : List Bool) (lX : X.length = n) (lLw : Lw.length = g)
    (hvg : v ≤ g) :
    exactTime progB (S0 [] [] [] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) X Lw) ≤
        20000 * ((n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) ∧
      (n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) ≤
        100 * exactTime progB (S0 [] [] [] (Component.bitsBE (Nat.size v) v)
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X Lw) := by
  have a4 := clog_le_size L; have a5 := clog_le_size W; have a6 := clog_le_size v
  have b4 := size_le_clog L; have b5 := size_le_clog W; have b6 := size_le_clog v
  have vL : bitsVal (Component.bitsBE (Nat.size L) L) = L := bitsVal_bitsBE_size L
  have vW : bitsVal (Component.bitsBE (Nat.size W) W) = W := bitsVal_bitsBE_size W
  have vv : bitsVal (Component.bitsBE (Nat.size v) v) = v := bitsVal_bitsBE_size v
  have sL := size_le_self L; have sW := size_le_self W; have sv := size_le_self v
  have e : exactTime progB (S0 [] [] [] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
        (Component.bitsBE (Nat.size W) W) X Lw) =
      exactTime (prim (.eq 8 8 2)) (S0 [] [] [] (Component.bitsBE (Nat.size v) v)
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X Lw) +
        (exactTime padL (S0 [] [] [true] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
            (Component.bitsBE (Nat.size W) W) X Lw) +
          exactTime prog1 (S0 [] [] [true] (Component.bitsBE (Nat.size v) v)
            (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X Lw)) := by
    rw [progB, exactTime_seq', exactTime_seq', run_mark, run_padL _ (by simp)]
  rw [e]
  have p2u := time_prim_le (Prim.eq (k := 24) 8 8 2) (S0 [] [] [] (Component.bitsBE (Nat.size v) v)
    (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W) X Lw)
    (M := g + Nat.size L + Nat.size W + n + g)
    ((maxLen_S0_le _ _ _ _ _ _ _ _).trans (by
      simp only [Component.length_bitsBE, List.length_nil, lX, lLw]; omega))
  simp only [Prim.pad] at p2u
  generalize exactTime (prim (Prim.eq (k := 24) 8 8 2)) _ = P2 at p2u ⊢
  have m4 := maxLen_S0_le [] [] [true] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
    (Component.bitsBE (Nat.size W) W) X Lw
  simp only [List.length_nil, List.length_cons, Component.length_bitsBE, lX, lLw] at m4
  have hu := time_upper [] [] [true] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
    (Component.bitsBE (Nat.size W) W) X Lw (by simp only [Component.length_bitsBE, vW]; exact sW)
    (by simp only [Component.length_bitsBE, vL]; exact sL) (by simp only [Component.length_bitsBE, vv]; exact sv)
  have hl := time_lower [] [] [true] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
    (Component.bitsBE (Nat.size W) W) X Lw
  generalize exactTime prog1 _ = T at hu hl ⊢
  simp only [List.length_nil, List.length_cons, Component.length_bitsBE, lX, lLw, vL, vW, vv] at hu hl
  set s4 := S0 [] [] [true] (Component.bitsBE (Nat.size v) v) (Component.bitsBE (Nat.size L) L)
    (Component.bitsBE (Nat.size W) W) X Lw with hs4
  have e4 : (s4 4).length = Nat.size L := by simp [hs4]
  have e5 : (s4 5).length = Nat.size W := by simp [hs4]
  have e6 : (s4 6).length = n := by simp [hs4, lX]
  have e7 : (s4 7).length = g := by simp [hs4, lLw]
  have pu := padL_upper s4 (M := 1 + Nat.size v + Nat.size L + Nat.size W + n + g + 1)
    (by omega) (m4.trans (by omega))
  have pl4 := padL_lower s4 4 (by decide) (by decide)
  have pl5 := padL_lower s4 5 (by decide) (by decide)
  have pl6 := padL_lower s4 6 (by decide) (by decide)
  have pl7 := padL_lower s4 7 (by decide) (by decide)
  rw [e7] at pu pl4 pl5 pl6 pl7
  rw [e4] at pl4; rw [e5] at pl5; rw [e6] at pl6
  generalize exactTime padL s4 = Tp at pu pl4 pl5 pl6 pl7 ⊢
  have hu' := up_core hu (F' := n + g + L + W + 1)
    (B := 4 * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) (by omega) (by omega)
  have hl' := lo_core hl (F' := n + L + W + 1)
    (B := n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) (by omega) (by omega)
  have hl2 := lo_core hl (F' := L + W) (B := g) (by omega) (by omega)
  have pu' : (g + 1) * (4 * (1 + Nat.size v + Nat.size L + Nat.size W + n + g + 1) + 20) ≤
      (n + g + L + W + 1) * (36 * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) :=
    Nat.mul_le_mul (by omega) (by omega)
  have e3 : (n + g + L + W + 1) * (4 * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) =
      4 * ((n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) := by ring
  have e4 : (n + g + L + W + 1) * (36 * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) =
      36 * ((n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1)) := by ring
  have eB : (n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) =
      (n + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) +
        (g * n + g * g + (L + W) * g + g * Nat.clog 2 L + g * Nat.clog 2 W + g) := by ring
  have c4 := Nat.mul_le_mul_left g a4
  have c5 := Nat.mul_le_mul_left g a5
  have r4 : g * (2 * Nat.size L + 4) = 2 * (g * Nat.size L) + 4 * g := by ring
  have r5 : g * (2 * Nat.size W + 4) = 2 * (g * Nat.size W) + 4 * g := by ring
  have r6 : g * (2 * n + 4) = 2 * (g * n) + 4 * g := by ring
  have r7 : g * (2 * g + 4) = 2 * (g * g) + 4 * g := by ring
  rw [r4] at pl4; rw [r5] at pl5; rw [r6] at pl6; rw [r7] at pl7
  rw [e3] at hu'; rw [e4] at pu'
  generalize (g + 1) * (4 * (1 + Nat.size v + Nat.size L + Nat.size W + n + g + 1) + 20) = Z3
    at pu pu'
  generalize (n + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) = Z1
    at hl' eB
  have hFB : n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1 ≤
      (n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) :=
    Nat.le_mul_of_pos_left _ (by omega)
  generalize (n + g + L + W + 1) * (n + g + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) = FB
    at hu' pu' eB hFB ⊢
  generalize g * Nat.clog 2 L = Z4 at c4 eB
  generalize g * Nat.clog 2 W = Z5 at c5 eB
  generalize g * Nat.size L = Z6 at pl4 c4
  generalize g * Nat.size W = Z7 at pl5 c5
  generalize g * n = Z8 at pl6 eB
  generalize g * g = Z9 at pl7 eB
  generalize (L + W) * g = Z10 at hl2 eB
  refine ⟨?_, ?_⟩
  · clear * - p2u b4 b5 hFB pu pu' hu'
    omega
  · clear * - eB hl' hl2 c4 c5 pl4 pl5 pl6 pl7
    omega

theorem charges1 : prog1.charges = true := rfl
theorem chargesB : progB.charges = true := rfl

/-- The order of the running time: no stand-alone term in `c`, `w`, `h` or `v`. -/
def cost : Size :=
  let n : Size := .add (.add (.add (.mul "c" "w") (.mul "h" "v")) "L") "W"
  .mul (.add n 1) (.add (.add (.add n (.clog2 "L")) (.clog2 "W")) 1)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = QueryRead.params.length →
    steps ps ≤ C * (cost.eval 0 (QueryRead.env ps) + 1) ∧
      cost.eval 0 (QueryRead.env ps) ≤ C * steps ps := by
  refine ⟨10 ^ 7, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [c, w, h, v, L, W], _ =>
    have ev0 : cost.eval 0 (QueryRead.env [c, w, h, v, L, W]) =
        (c * w + h * v + L + W + 1) * (c * w + h * v + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) :=
      rfl
    rw [ev0]
    have lX : ((List.replicate c 0).flatMap (Component.bitsBE w)).length = c * w := by simp
    by_cases h0 : h = 0
    · subst h0
      have hst : steps [c, w, 0, v, L, W] = exactTime pA (S0 [] [] [] []
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
          ((List.replicate c 0).flatMap (Component.bitsBE w)) []) + 1 := by
        rw [steps, if_pos (show [c, w, 0, v, L, W].getD 2 0 = 0 from rfl)]
        simp only [canon, zeroInputs_eq, inputStore_eA]; simp
      rw [hst]
      obtain ⟨u, l⟩ := boundA L W (c * w) _ lX
      have r1 := le_exactTime_relayC QueryRead prog1 (S0 [] [] [] []
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
          ((List.replicate c 0).flatMap (Component.bitsBE w)) [])
      have r2 := exactTime_relayC_le QueryRead charges1 (S0 [] [] [] []
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
          ((List.replicate c 0).flatMap (Component.bitsBE w)) [])
      have hO : QueryRead.outputs.length = 2 := rfl
      rw [hO] at r2
      norm_num at r2
      simp only [Nat.zero_mul, Nat.add_zero] at u l ⊢
      rw [pA]
      generalize exactTime (relayC QueryRead prog1) _ = T' at r1 r2 ⊢
      generalize exactTime prog1 _ = T at u l r1 r2
      generalize (c * w + L + W + 1) * (c * w + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) = F
        at u l ⊢
      constructor <;> omega
    · have lLw : ((List.replicate h 0).flatMap (Component.bitsBE v)).length = h * v := by simp
      have hvg : v ≤ h * v := Nat.le_mul_of_pos_left v (Nat.pos_of_ne_zero h0)
      have hst : steps [c, w, h, v, L, W] = exactTime pB (S0 [] [] [] (Component.bitsBE (Nat.size v) v)
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
          ((List.replicate c 0).flatMap (Component.bitsBE w))
          ((List.replicate h 0).flatMap (Component.bitsBE v))) + 1 := by
        rw [steps, if_neg (by simpa using h0)]
        simp only [canon, zeroInputs_eq, inputStore_eB]
      rw [hst]
      obtain ⟨u, l⟩ := boundB v L W (c * w) (h * v) _ _ lX lLw hvg
      set s := S0 [] [] [] (Component.bitsBE (Nat.size v) v)
          (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size W) W)
          ((List.replicate c 0).flatMap (Component.bitsBE w))
          ((List.replicate h 0).flatMap (Component.bitsBE v))
      have r1 := le_exactTime_relayC QueryRead progB s
      have r2 := exactTime_relayC_le QueryRead chargesB s
      have hO : QueryRead.outputs.length = 2 := rfl
      rw [hO] at r2
      norm_num at r2
      rw [pB]
      have e : c * w + h * v + L + W = c * w + h * v + L + W := rfl
      generalize exactTime (relayC QueryRead progB) s = T' at r1 r2 ⊢
      generalize exactTime progB s = T at u l r1 r2
      generalize (c * w + h * v + L + W + 1) *
        (c * w + h * v + L + W + Nat.clog 2 L + Nat.clog 2 W + 1) = F at u l ⊢
      constructor <;> omega

end QueryReadTM

/-- **`QueryRead` on column primitives**: `Θ((c w + h v + L + W + 1) (c w + h v + L + W + log L +
log W + 1))` steps. -/
def QueryRead.tm : Impl QueryRead where
  label := "tm"
  cost := QueryReadTM.cost
  steps := QueryReadTM.steps
  size := 6 * (QueryReadTM.pB.size + QueryReadTM.pA.size + 1) * 3 ^ 28 *
    ComponentMachine.entryBits 28 (QueryReadTM.pB.size + QueryReadTM.pA.size + 1)
  shaped := QueryRead.shaped
  machine := ⟨_, QueryReadTM.implements, by decide, by
    rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, card_state, card_state]⟩
  tight := QueryReadTM.tight

end SigabaNeo.Circuit.Ops
