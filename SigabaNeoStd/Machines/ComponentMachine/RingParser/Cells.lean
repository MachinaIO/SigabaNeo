import SigabaNeoStd.Machines.ComponentMachine.RingParser.Spec
import SigabaNeoStd.Machines.ComponentMachine.RingParser.DimsLoop
import SigabaNeoStd.Machines.ComponentMachine.Words.Counters

/-!
# The cell block of the `ParseInst` machine

`cellsP : Prog 9` builds the cell word `cellsOf (X.take xl) (X.drop xl)` of the input word `X`
and its length `xl = bitsVal L`, given in `W = |L|` bits big-endian (`run_cellsP`). Tapes:

* `0`: the input word `X` (unchanged);
* `1`: the length word `L` (unchanged);
* `2`: the output, blank at the start, the cell word at the end;
* `3`: the loop counter (a copy of `X`); `4`: a reader (a copy of `X`, consumed bit by bit);
* `5`: the countdown, `W` bits of value `xl - i` at round `i`; `6`: the zero word of width `W`;
  `7`: the one word of width `W`; `8`: the flag `[decide (i < xl)]`.

Tapes `3 … 8` are blank at the start and at the end. Round `i` sets the flag to "the countdown is
not zero", appends the flag and bit `i` of `X` to the output, and decrements the countdown when
the flag is set; the decrement is a choice between two `carry`s of the same skeleton, so the block
is oblivious (`obl_cellsP`): its time and word lengths depend only on `|X|` and `|L|`.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.Words
open SigabaNeo.Circuit

namespace CellsTM

/-! ### The program -/

/-- Counter, reader, countdown, zero word and one word. -/
def pre : Prog 9 :=
  seqs (.prim (.copy 3 0)) [.prim (.copy 4 0), .prim (.copy 5 1), .prim (.copy 6 1), setZero 6,
    .prim (.copy 7 1), .prim (.carry oneOp 7 7)]

/-- One round: flag, append the flag and the next bit, decrement if the flag is set. -/
def body : Prog 9 :=
  seqs (.prim (.eq 5 6 8)) [.prim (.carry norOp 8 8), .prim (.snocHead 2 8),
    condCarry 8 5 7 subBit keepOp, .prim (.snocHead 2 4), .prim (.tail 4), .prim (.clear 8)]

/-- The closing invalid cell; the scratch tapes cleared. -/
def post : Prog 9 :=
  seqs (.prim (.snoc 2 false)) [.prim (.snoc 2 false), .prim (.clear 5), .prim (.clear 6),
    .prim (.clear 7)]

/-- **The cell block.** -/
def cellsP : Prog 9 := .seq pre (.seq (.loop 3 body) post)

theorem wf_cellsP : cellsP.WF := wf_of_wfB (by decide)

theorem coinFree_cellsP : cellsP.CoinFree := rfl

theorem obl_cellsP : cellsP.Obl := by
  unfold cellsP pre body post seqs setZero
  oblTac

/-! ### The words -/

/-- The cells of the bits `l`, of which the first `m` are valid. -/
def cw : ℕ → List Bool → List Bool
  | _, [] => []
  | m, b :: l => decide (0 < m) :: b :: cw (m - 1) l

theorem cw_append (b : Bool) : ∀ (l : List Bool) (m : ℕ),
    cw m (l ++ [b]) = cw m l ++ [decide (l.length < m), b]
  | [], m => by simp [cw]
  | a :: l, m => by
    simp only [List.cons_append, cw, cw_append b l (m - 1), List.length_cons, List.cons.injEq,
      true_and]
    congr 2
    simp only [decide_eq_decide]
    omega

theorem length_cw : ∀ (l : List Bool) (m : ℕ), (cw m l).length = 2 * l.length
  | [], _ => rfl
  | _ :: l, m => by simp only [cw, List.length_cons, length_cw l (m - 1)]; ring

theorem cw_eq : ∀ (l : List Bool) (m : ℕ),
    cw m l = fr (l.take m) ++ (l.drop m).flatMap (fun b => [false, b])
  | [], m => by simp [cw, fr]
  | b :: l, 0 => by
    simp only [cw, lt_self_iff_false, decide_false, List.take_zero, List.drop_zero, fr,
      List.flatMap_nil, List.nil_append, List.flatMap_cons, List.cons_append,
      Nat.zero_sub, cw_eq l 0]
  | b :: l, m + 1 => by
    simp only [cw, Nat.zero_lt_succ, decide_true, Nat.add_sub_cancel, List.take_succ_cons,
      List.drop_succ_cons, fr, List.flatMap_cons, List.cons_append, List.nil_append, cw_eq l m]

theorem cw_cellsOf (X : List Bool) (m : ℕ) :
    cw m X ++ [false, false] = cellsOf (X.take m) (X.drop m) := by
  rw [cw_eq, cellsOf]

/-- The countdown at round `j`. -/
def cntW (W xl j : ℕ) : List Bool := Component.bitsBE W (xl - j)

/-- The zero word of width `W`. -/
def zW (W : ℕ) : List Bool := List.replicate W false

/-- The one word of width `W`. -/
def oW (W : ℕ) : List Bool := (List.replicate W false ++ [true]).tail

theorem cntW_eq_zero_iff {W xl : ℕ} (hxl : xl < 2 ^ W) (j : ℕ) :
    decide (cntW W xl j = zW W) = !decide (j < xl) := by
  have hlt : xl - j < 2 ^ W := by omega
  have key : cntW W xl j = zW W ↔ ¬ j < xl := by
    rw [cntW, zW, eq_zeroW_iff (Component.length_bitsBE _ _), bitsVal_bitsBE, Nat.mod_eq_of_lt hlt]
    omega
  simp only [key, decide_not]

theorem cntW_succ {W xl : ℕ} (hxl : xl < 2 ^ W) (j : ℕ) :
    (if j < xl then (carryOp subBit (cntW W xl j) (oW W)).2 else cntW W xl j) =
      cntW W xl (j + 1) := by
  split_ifs with h
  · have hW : 0 < W := by
      rcases Nat.eq_zero_or_pos W with h0 | h0
      · subst h0; simp at hxl; omega
      · exact h0
    have h1 : bitsVal (oW W) = 1 := by
      rw [oW, bitsVal_oneW, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]
    have hlt : xl - j < 2 ^ W := by omega
    refine (eq_bitsBE (by simp [cntW, oW]) ?_).trans rfl
    rw [bitsVal_carryOp_sub_of_le (by simp [cntW, oW]) (by
      rw [h1, cntW, bitsVal_bitsBE, Nat.mod_eq_of_lt hlt]; omega), h1, cntW, bitsVal_bitsBE,
      Nat.mod_eq_of_lt hlt]
    omega
  · rw [cntW, cntW, show xl - (j + 1) = xl - j by omega]

/-! ### Correctness -/

section Run

variable (X L : List Bool)

/-- The store after `j` rounds, the counter left blank. -/
def G (j : ℕ) : Store 9 :=
  ofList [X, L, cw (bitsVal L) (X.take j), [], X.drop j, cntW L.length (bitsVal L) j,
    zW L.length, oW L.length, []]

theorem run_pre : run pre (ofList [X, L] : Store 9) = Function.update (G X L 0) 3 X := by
  rw [G, update_ofList _ _ _ (by simp)]
  have e : cntW L.length (bitsVal L) 0 = L := by
    rw [cntW, Nat.sub_zero, bitsBE_bitsVal rfl]
  rw [e]
  funext t
  fin_cases t <;> simp [pre, seqs, run_prim, Prim.apply, ofList, zW, oW, carryOp_oneOp_snd, cw]

theorem step (a : ℕ) (v : List Bool) (ha : a < X.length) :
    run body (Function.update (G X L a) 3 v) = Function.update (G X L (a + 1)) 3 v := by
  have hxl : bitsVal L < 2 ^ L.length := bitsVal_lt L
  have h1 := cntW_eq_zero_iff hxl a
  have h2 := cntW_succ hxl a
  have hd : X.drop a = X[a] :: X.drop (a + 1) := List.drop_eq_getElem_cons ha
  have ht : X.take (a + 1) = X.take a ++ [X[a]] := by
    rw [List.take_add_one, List.getElem?_eq_getElem ha]; rfl
  have h1d : (X.drop a).take 1 = [X[a]] := by rw [hd]; rfl
  have hc := cw_append X[a] (X.take a) (bitsVal L)
  rw [List.length_take, Nat.min_eq_left ha.le] at hc
  rw [G, G, update_ofList _ _ _ (by simp), update_ofList _ _ _ (by simp), hd, ht, hc, ← h2]
  funext t
  fin_cases t <;> simp [body, seqs, run_prim, Prim.apply, ofList, h1, norOp, carryOp_one,
    carryOp_keepOp, h1d]

theorem run_loop_cells :
    run (.loop 3 body) (Function.update (G X L 0) 3 X) = Function.update (G X L X.length) 3 [] :=
  run_loopG 3 body (G X L) X (fun a v ha => step X L a v ha)

theorem run_post :
    run post (Function.update (G X L X.length) 3 []) =
      ofList [X, L, cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L))] := by
  rw [G, update_ofList _ _ _ (by simp), ← cw_cellsOf, List.take_length]
  funext t
  fin_cases t <;> simp [post, seqs, run_prim, Prim.apply, ofList]

/-- **The cell word.** -/
theorem run_cellsP :
    run cellsP (ofList [X, L] : Store 9) =
      ofList [X, L, cellsOf (X.take (bitsVal L)) (X.drop (bitsVal L))] := by
  rw [cellsP, run_seq, run_seq, run_pre, run_loop_cells, run_post]

end Run

/-! ### Running time -/

section Time

variable (X L : List Bool)

theorem maxLen_G {M : ℕ} (hM : 2 * X.length + L.length + 2 ≤ M) (j : ℕ) (hj : j ≤ X.length)
    (v : List Bool) (hv : v.length ≤ X.length) :
    maxLen (Function.update (G X L j) 3 v) ≤ M := by
  refine maxLen_update_le _ _ _ ?_ (by omega)
  refine maxLen_ofList_le fun x hx => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (try simp [length_cw, cntW, zW, oW]) <;> omega

theorem maxLe_cellsP {M : ℕ} (hM : 2 * X.length + L.length + 16 ≤ M) :
    MaxLe M cellsP (ofList [X, L] : Store 9) := by
  have h0 : maxLen (ofList [X, L] : Store 9) ≤ 2 * X.length + L.length :=
    maxLen_ofList_le fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> omega
  refine ⟨maxLe_of_loopFree pre (by simp [pre, seqs, setZero, LoopFree]) rfl _ ?_, ?_, ?_⟩
  · simp [pre, seqs, setZero, pcount]; omega
  · rw [run_pre]
    refine maxLe_loopG 3 body (G X L) X (fun a v ha => step X L a v ha) fun j hj => ⟨?_, ?_⟩
    · exact maxLen_G X L (by omega) j hj.le _ (by simp)
    · refine maxLe_of_loopFree body (by simp [body, seqs, condCarry, LoopFree]) rfl _ ?_
      have := maxLen_G X L (M := 2 * X.length + L.length + 2) le_rfl j hj.le
        (X.drop (j + 1)) (by simp)
      simp [body, seqs, condCarry, pcount]; omega
  · rw [run_pre, run_loop_cells]
    refine maxLe_of_loopFree post (by simp [post, seqs, LoopFree]) rfl _ ?_
    have := maxLen_G X L (M := 2 * X.length + L.length + 2) le_rfl X.length le_rfl [] (by simp)
    simp [post, seqs, pcount]; omega

theorem cnt_body (M : ℕ) (s : Store 9) : cnt M body s = 14 * M + 26 := by
  simp [body, seqs, cnt, condCarry, Prim.pad]; ring

/-- The charged time, exactly. -/
theorem cnt_cellsP (M : ℕ) :
    cnt M cellsP (ofList [X, L] : Store 9) =
      24 * M + 41 + (if X = [] then 1 else X.length * (16 * M + 30)) := by
  rw [cellsP, cnt_seq, cnt_seq, run_pre, run_loop_cells,
    cnt_loopG_const 3 body (G X L) X (fun a v ha => step X L a v ha) M (R := 14 * M + 26)
      fun j _ => cnt_body M _]
  simp [pre, post, seqs, cnt, setZero, Prim.pad]
  split_ifs <;> ring

theorem cnt_cellsP_bounds (M : ℕ) :
    (X.length + 1) * M ≤ cnt M cellsP (ofList [X, L] : Store 9) ∧
      cnt M cellsP (ofList [X, L] : Store 9) ≤ 42 * (X.length + 1) * (M + 1) := by
  rw [cnt_cellsP]
  split_ifs with h
  · subst h; constructor <;> simp <;> nlinarith
  · constructor <;> nlinarith

end Time

end CellsTM

end SigabaNeo.ComponentMachines.RingParser
