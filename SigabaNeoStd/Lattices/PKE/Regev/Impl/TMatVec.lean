import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MatBlocks

/-!
# `TMatVec` on column primitives

`u_j = Σ_i r_i A_{ij} mod 2^w`, for bits `r_i`, on 17 tapes:

| tape | word |
| --- | --- |
| `0` `1` `2` | the parameters `m`, `n`, `w` |
| `3` `4` | the inputs `A`, `r` |
| `5` `6` | `1^w`, `1^n` (from the parameters, `unaryB`) |
| `7` | the queue `U` of the `n` sums, `n w` bits |
| `8` `9` | copies of `A` and `r`, rotated by one word and one bit |
| `10` `11` | the registers `acc`, `S` of `w` bits |
| `12` | a scratch bit |
| `13` `14` `15` | the loop counters (rows, columns, bits) |
| `16` | a scratch copy of a parameter (`unaryB`) |

The queue `U` starts as `0^(n w)` (`tmplB`). If `A` is blank (`m n w = 0`) the output is `U`;
the machine then sweeps once over each of its words per bit (`padL`), so that its time is
`Θ(L²)` for the longest word `L`. Otherwise every row `i` runs over the columns: swap `acc` with
the first word `U_j` of the queue (`swapB`, the previous sum goes to the end of `U`), load the next
word `A_{ij}` of the copy of `A` into `S`, and add `S` to `acc` when `r_i = 1`; a last swap puts the
last sum at the end of `U`. Every step sweeps all tapes, so the machine takes `Θ((m n w)²)` steps.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines MatTM

namespace TMatVecTM

/-- One column: swap `acc` with the head of `U`, then `acc := acc + r_i A_{ij}`. -/
def colBody : Prog 17 :=
  .seq (swapB 15 5 7 10 12) (.seq (loadB 15 5 11 8)
    (.seq (.ifBit 9 (add 10 11) (.prim (.carry keepOp 10 11))) (setZero 11)))

/-- One row: the columns, the last swap, and the next bit of `r`. -/
def rowBody : Prog 17 := .seq (cloop 14 6 colBody) (.seq (swapB 15 5 7 10 12) (push 9 9))

/-- The rows, over a copy of `r`. -/
def rows : Prog 17 := cloop 13 4 rowBody

/-- The unary words of `w` and `n`, and `U := 0^(n w)`. -/
def setupU : Prog 17 :=
  .seq (unaryB 2 16 13 5 14) (.seq (unaryB 1 16 13 6 14) (tmplB 14 15 6 5 7))

/-- The copies of `A` and `r`, and the registers. -/
def regs : Prog 17 :=
  .seq (.prim (.copy 8 3)) (.seq (.prim (.copy 9 4)) (.seq (.prim (.copy 10 5))
    (.seq (setZero 10) (.seq (.prim (.copy 11 5)) (setZero 11)))))

/-- The computation for a nonblank `A`. -/
def main : Prog 17 := .seq setupU (.seq regs rows)

/-- One sweep per bit of the word `X`. -/
def padL (X : Fin 17) : Prog 17 := cloop 14 X (nop 12)

/-- The sweeps over the words. -/
def pads : Prog 17 :=
  .seq (padL 7) (.seq (padL 6) (.seq (padL 5) (.seq (padL 4) (.seq (padL 0)
    (.seq (padL 1) (padL 2))))))

/-- The computation for a blank `A`. -/
def blank : Prog 17 := .seq setupU pads

/-- Move `U` to tape `0` and clear the other tapes. -/
def finish : Prog 17 :=
  seqs (.prim (.copy 0 7)) ((List.range 16).map fun i => .prim (.clear (Fin.ofNat 17 (i + 1))))

/-- The program. -/
def prog : Prog 17 := .seq (.ifBlank 3 blank main) finish

theorem bitsVal_replicate_false (w : ℕ) : bitsVal (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, ih]

theorem bitsBE_zero (w : ℕ) : Component.bitsBE w 0 = List.replicate w false :=
  (eq_bitsBE (by simp) (bitsVal_replicate_false w)).symm

/-! ### One column -/

theorem run_colBody (t : Tape.Store 17) (h15 : t 15 = []) (h12 : t 12 = [])
    (hA : (t 10).length = (t 5).length) (h7 : (t 5).length ≤ (t 7).length)
    (hS : t 11 = Component.bitsBE (t 5).length 0) (h8 : (t 5).length ≤ (t 8).length) :
    run colBody t = Function.update (Function.update (Function.update t
      7 ((t 7).drop (t 5).length ++ t 10))
      10 (Component.bitsBE (t 5).length ((bitsVal ((t 7).take (t 5).length) + (hd (t 9)).toNat *
        bitsVal ((t 8).take (t 5).length)) % 2 ^ (t 5).length)))
      8 (rot (t 5).length (t 8)) := by
  set w := (t 5).length with hw
  simp only [colBody, run_seq]
  rw [run_swapB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    t h15 h12 hA h7]
  rw [run_loadB (by decide) (by decide) (by decide) _ (by simp [h15])
    (by simp [hS, ← hw]) (by simp [← hw, h8])]
  simp only [run_ifBit, add, run_prim, Prim.apply, run_setZero, Function.update_apply,
    Fin.reduceEq, ite_false, ite_true, ← hw]
  have hT : ((t 7).take w).length = w := by simp; omega
  have hX : ((t 8).take w).length = w := by simp; omega
  split_ifs with hb
  · have hv : bitsVal (carryOp addBit ((t 7).take w) ((t 8).take w)).2 =
        (bitsVal ((t 7).take w) + (hd (t 9)).toNat * bitsVal ((t 8).take w)) % 2 ^ w := by
      rw [bitsVal_add _ _ (by rw [hT, hX]), hT, hb, Bool.toNat_true, one_mul]
    have hl : (carryOp addBit ((t 7).take w) ((t 8).take w)).2.length = w := by simp [hT]
    rw [eq_bitsBE hl hv]
    simp only [Function.update_apply, Fin.reduceEq, ite_false, ite_true, hX, ← bitsBE_zero, ← hS]
    funext u
    simp only [Function.update_apply]
    split_ifs <;> simp_all
  · have hv : bitsVal (carryOp keepOp ((t 7).take w) ((t 8).take w)).2 =
        (bitsVal ((t 7).take w) + (hd (t 9)).toNat * bitsVal ((t 8).take w)) % 2 ^ w := by
      rw [carryOp_keepOp, Bool.eq_false_iff.mpr hb, Bool.toNat_false, zero_mul, add_zero,
        Nat.mod_eq_of_lt (by have := bitsVal_lt ((t 7).take w); rwa [hT] at this)]
    have hl : (carryOp keepOp ((t 7).take w) ((t 8).take w)).2.length = w := by simp [hT]
    rw [eq_bitsBE hl hv]
    simp only [Function.update_apply, Fin.reduceEq, ite_false, ite_true, hX, ← bitsBE_zero, ← hS]
    funext u
    simp only [Function.update_apply]
    split_ifs <;> simp_all

/-! ### The columns of a row -/

/-- The register after column `j`: `cc t 0` is the initial register, `cc t (j + 1)` the new sum
`j`. -/
def cc (t : Tape.Store 17) : ℕ → List Bool
  | 0 => t 10
  | j + 1 => Component.bitsBE (t 5).length ((bitsVal (((t 7).drop (j * (t 5).length)).take (t 5).length) +
      (hd (t 9)).toNat * bitsVal (((t 8).drop (j * (t 5).length)).take (t 5).length)) %
        2 ^ (t 5).length)

theorem length_cc (t : Tape.Store 17) (hA : (t 10).length = (t 5).length) :
    ∀ j, (cc t j).length = (t 5).length
  | 0 => hA
  | j + 1 => by simp [cc]

/-- The queue `U` before column `j`. -/
def uq (t : Tape.Store 17) (j : ℕ) : List Bool :=
  (t 7).drop (j * (t 5).length) ++ (List.range j).flatMap (cc t)

theorem run_cols (t : Tape.Store 17) (h12 : t 12 = []) (h14 : t 14 = []) (h15 : t 15 = [])
    (hS : t 11 = Component.bitsBE (t 5).length 0) (hA : (t 10).length = (t 5).length)
    (h7 : (t 7).length = (t 6).length * (t 5).length)
    (h8 : (t 6).length * (t 5).length ≤ (t 8).length) :
    run (cloop 14 6 colBody) t = Function.update (Function.update (Function.update t
      7 (uq t (t 6).length)) 10 (cc t (t 6).length))
      8 (rot ((t 6).length * (t 5).length) (t 8)) := by
  set w := (t 5).length with hw
  set n := (t 6).length with hn
  let H : ℕ → Tape.Store 17 := fun j => Function.update (Function.update (Function.update t
    7 (uq t j)) 10 (cc t j)) 8 (rot (j * w) (t 8))
  change _ = H n
  refine run_cloop 14 6 _ H t ?_ (by simp [H, h14]) fun j hj v => ?_
  · have e : uq t 0 = t 7 := by simp [uq]
    simp [H, e, cc, rot_zero]
  have hjw : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ (by omega)
  have hj8 : j * w ≤ (t 8).length := le_trans (Nat.mul_le_mul_right _ (by omega)) h8
  have le7 : ((t 7).drop (j * w)).length = n * w - j * w := by simp [h7]
  have hw7 : w ≤ ((t 7).drop (j * w)).length := by
    rw [le7]; have : j * w + w = (j + 1) * w := by ring
    omega
  have lQ : w ≤ (uq t j).length := by
    simp only [uq, List.length_append, ← hw]; omega
  rw [run_colBody _ (by simp [H, h15]) (by simp [H, h12]) (by simp [H, length_cc t hA])
    (by simpa [H] using lQ) (by simp [H, hS, ← hw]) (by simp [H, length_rot _ _ hj8]; omega)]
  have e5 : (Function.update (H j) 14 v) 5 = t 5 := by simp [H]
  have e7 : (Function.update (H j) 14 v) 7 = uq t j := by simp [H]
  have e8 : (Function.update (H j) 14 v) 8 = rot (j * w) (t 8) := by simp [H]
  have e9 : (Function.update (H j) 14 v) 9 = t 9 := by simp [H]
  have e10 : (Function.update (H j) 14 v) 10 = cc t j := by simp [H]
  rw [e5, e7, e8, e9, e10, ← hw, rot_rot (by omega), take_rot (by omega)]
  have eD : (uq t j).drop w ++ cc t j = uq t (j + 1) := by
    simp only [uq, ← hw, List.drop_append_of_le_length hw7, List.drop_drop, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [show j * w + w = (j + 1) * w by ring, Nat.add_comm]
  have eT : (uq t j).take w = ((t 7).drop (j * w)).take w := by
    simp only [uq, ← hw, List.take_append_of_le_length hw7]
  have eC : Component.bitsBE w ((bitsVal ((uq t j).take w) + (hd (t 9)).toNat *
      bitsVal (((t 8).drop (j * w)).take w)) % 2 ^ w) = cc t (j + 1) := by
    rw [eT]; rfl
  rw [eD, eC, show j * w + w = (j + 1) * w by ring]
  funext u
  simp only [H, Function.update_apply]
  split_ifs <;> simp_all

theorem run_rowBody (t : Tape.Store 17) (h12 : t 12 = []) (h14 : t 14 = []) (h15 : t 15 = [])
    (hS : t 11 = Component.bitsBE (t 5).length 0) (hA : (t 10).length = (t 5).length)
    (h7 : (t 7).length = (t 6).length * (t 5).length)
    (h8 : (t 6).length * (t 5).length ≤ (t 8).length) (hn : 0 < (t 6).length) :
    run rowBody t = Function.update (Function.update (Function.update t
      7 ((List.range (t 6).length).flatMap fun j => cc t (j + 1)))
      8 (rot ((t 6).length * (t 5).length) (t 8))) 9 ((t 9 ++ [hd (t 9)]).tail) := by
  simp only [rowBody, run_seq]
  rw [run_cols t h12 h14 h15 hS hA h7 h8]
  obtain ⟨n', hn'⟩ : ∃ n', (t 6).length = n' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hn).symm⟩
  have hQ : uq t (t 6).length = t 10 ++ (List.range n').flatMap fun j => cc t (j + 1) := by
    rw [uq, List.drop_of_length_le (by rw [h7]), List.nil_append, hn', List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    rfl
  rw [run_swapB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ (by simp [h15]) (by simp [h12]) (by simp [length_cc t hA]) (by simp [hQ]; omega)]
  simp only [run_push, Function.update_apply, Fin.reduceEq, ite_false, ite_true]
  rw [hQ, List.drop_left' hA, List.take_left' hA]
  have eF : ((List.range n').flatMap fun j => cc t (j + 1)) ++ cc t (t 6).length =
      (List.range (t 6).length).flatMap fun j => cc t (j + 1) := by
    rw [hn', List.range_succ, List.flatMap_append]
    simp
  rw [eF]
  funext u
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-! ### The rows -/

/-- The queue `U` after row `i`. -/
def uRow (s : Tape.Store 17) : ℕ → List Bool
  | 0 => s 7
  | i + 1 => (List.range (s 6).length).flatMap fun j => Component.bitsBE (s 5).length
      ((bitsVal (((uRow s i).drop (j * (s 5).length)).take (s 5).length) +
        (hd (rot i (s 9))).toNat * bitsVal (((rot (i * ((s 6).length * (s 5).length)) (s 8)).drop
          (j * (s 5).length)).take (s 5).length)) % 2 ^ (s 5).length)

theorem length_flatMap_range_bitsBE (n w : ℕ) (f : ℕ → ℕ) :
    ((List.range n).flatMap fun j => Component.bitsBE w (f j)).length = n * w := by
  have : ((List.range n).flatMap fun j => Component.bitsBE w (f j)) =
      ((List.range n).map f).flatMap (Component.bitsBE w) := by rw [List.flatMap_map]
  rw [this, length_flatMap_bitsBE]
  simp

theorem length_uRow (s : Tape.Store 17) (h7 : (s 7).length = (s 6).length * (s 5).length) :
    ∀ i, (uRow s i).length = (s 6).length * (s 5).length
  | 0 => h7
  | _ + 1 => length_flatMap_range_bitsBE _ _ _

theorem rot_succ {l : List Bool} {i : ℕ} (hi : i < l.length) :
    (rot i l ++ [hd (rot i l)]).tail = rot (i + 1) l := by
  rw [rot, hd_drop_append hi, tail_drop_append hi, ← take_succ_hd hi]
  rfl

theorem run_rowLoop (s : Tape.Store 17) (h12 : s 12 = []) (h13 : s 13 = []) (h14 : s 14 = [])
    (h15 : s 15 = []) (hS : s 11 = Component.bitsBE (s 5).length 0)
    (hA : (s 10).length = (s 5).length) (h7 : (s 7).length = (s 6).length * (s 5).length)
    (h8 : (s 8).length = (s 4).length * ((s 6).length * (s 5).length))
    (h9 : (s 9).length = (s 4).length) (hn : 0 < (s 6).length) :
    run rows s = Function.update (Function.update (Function.update s
      7 (uRow s (s 4).length)) 8 (rot ((s 4).length * ((s 6).length * (s 5).length)) (s 8)))
      9 (rot (s 4).length (s 9)) := by
  set w := (s 5).length with hw
  set n := (s 6).length with hn'
  set m := (s 4).length with hm
  let G : ℕ → Tape.Store 17 := fun i => Function.update (Function.update (Function.update s
    7 (uRow s i)) 8 (rot (i * (n * w)) (s 8))) 9 (rot i (s 9))
  change run (cloop 13 4 rowBody) s = G m
  refine run_cloop 13 4 _ G s (by simp [G, uRow, rot_zero]) (by simp [G, h13]) fun i hi v => ?_
  have hnw : n * w ≤ m * (n * w) := Nat.le_mul_of_pos_left _ (by omega)
  have hin : i * (n * w) + n * w ≤ (s 8).length := by
    rw [h8, show i * (n * w) + n * w = (i + 1) * (n * w) by ring]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [run_rowBody _ (by simp [G, h12]) (by simp [G, h14]) (by simp [G, h15])
    (by simp [G, hS, ← hw]) (by simp [G, hA, ← hw]) (by simp [G, length_uRow s h7, ← hn', ← hw])
    (by simp [G, length_rot _ _ (show i * (n * w) ≤ (s 8).length by omega), ← hn', ← hw]; omega)
    (by simp [G]; omega)]
  have e5 : (Function.update (G i) 13 v) 5 = s 5 := by simp [G]
  have e6 : (Function.update (G i) 13 v) 6 = s 6 := by simp [G]
  have e7 : (Function.update (G i) 13 v) 7 = uRow s i := by simp [G]
  have e8 : (Function.update (G i) 13 v) 8 = rot (i * (n * w)) (s 8) := by simp [G]
  have e9 : (Function.update (G i) 13 v) 9 = rot i (s 9) := by simp [G]
  have eC : ((List.range n).flatMap fun j => cc (Function.update (G i) 13 v) (j + 1)) =
      uRow s (i + 1) := by
    simp only [cc, e5, e7, e8, e9, ← hw]
    rfl
  rw [e6, ← hn', eC, e8, e5, ← hw, rot_rot hin, e9, rot_succ (by omega),
    show i * (n * w) + n * w = (i + 1) * (n * w) by ring]
  funext u
  simp only [G, Function.update_apply]
  split_ifs <;> simp_all

/-! ### The sums -/

/-- The value of the sum `j` after row `i`. -/
theorem uRow_value {m n w : ℕ} {A r : List ℕ} (hA : A.length = m * n) (hr : r.length = m)
    (hA' : ∀ x ∈ A, x < 2 ^ w) (hr' : ∀ x ∈ r, x < 2) (s : Tape.Store 17)
    (h5 : (s 5).length = w) (h6 : (s 6).length = n) (h7 : s 7 = List.replicate (n * w) false)
    (h8 : s 8 = A.flatMap (Component.bitsBE w)) (h9 : s 9 = r.flatMap (Component.bitsBE 1)) :
    ∀ i ≤ m, ∀ j < n, bitsVal (((uRow s i).drop (j * w)).take w) =
      (∑ i' ∈ Finset.range i, r.getD i' 0 * A.getD (i' * n + j) 0) % 2 ^ w := by
  intro i hi
  induction i with
  | zero =>
    intro j _
    simp [uRow, h7, List.take_replicate, List.drop_replicate, bitsVal_replicate_false]
  | succ i ih =>
    intro j hj
    have ih' := ih (by omega)
    simp only [uRow, h5, h6]
    rw [← List.flatMap_map (f := fun j => (bitsVal (((uRow s i).drop (j * w)).take w) +
        (hd (rot i (s 9))).toNat * bitsVal (((rot (i * (n * w)) (s 8)).drop (j * w)).take w)) %
          2 ^ w) (g := Component.bitsBE w),
      chunk_flatMap _ (fun x hx => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        exact Nat.mod_lt _ (by positivity)) j (by simpa using hj)]
    have hRb : r.flatMap (Component.bitsBE 1) = natsToBits r := flatMap_bitsBE_one hr'
    have hri : (hd (rot i (s 9))).toNat = r.getD i 0 := by
      have hi' : i < (natsToBits r).length := by rw [length_natsToBits]; omega
      rw [h9, hRb, rot, hd_drop_append hi', List.drop_eq_getElem_cons hi']
      have hx := hr' (r[i]'(by omega)) (List.getElem_mem _)
      simp only [hd, List.headD_cons, natsToBits, List.getElem_map,
        List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show i < r.length by omega),
        Option.getD_some]
      interval_cases (r[i]'(by omega)) <;> rfl
    have h1 : i * n + j + 1 ≤ m * n := by nlinarith
    have h2 : i * (n * w) + j * w + w ≤ (A.flatMap (Component.bitsBE w)).length := by
      rw [length_flatMap_bitsBE, hA]
      have := Nat.mul_le_mul_right w h1
      nlinarith
    rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj, Option.map_some,
      Option.getD_some, ih' j hj, hri, h8, take_drop_rot h2,
      show i * (n * w) + j * w = (i * n + j) * w by ring, chunk_flatMap A hA' _ (by omega),
      Nat.mod_add_mod, Finset.sum_range_succ]

/-! ### The whole program -/

/-- The parameter words and the input words. -/
def inWords (m n w : ℕ) (A r : List ℕ) : List (List Bool) :=
  [Component.bitsBE (Nat.size m) m, Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
    A.flatMap (Component.bitsBE w), r.flatMap (Component.bitsBE 1)]

theorem inputStore_eq (m n w : ℕ) (A r : List ℕ) :
    TMatVec.inputStore 17 [m, n, w] [A, r] = ofList (inWords m n w A r) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, TMatVec, pt, Component.env, Size.eval, List.lookup,
    inWords]

theorem outputStore_eq (m n w : ℕ) (u : List ℕ) :
    TMatVec.outputStore0 17 [m, n, w] [u] = ofList [u.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, TMatVec, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : TMatVec.Admissible ps xs) :
    ∃ m n w A r, ps = [m, n, w] ∧ xs = [A, r] ∧ A.length = m * n ∧ r.length = m ∧
      (∀ x ∈ A, x < 2 ^ w) ∧ (∀ x ∈ r, x < 2) := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [m, n, w], [A, r], _, _ =>
    simp only [TMatVec, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨hA, hA'⟩, ⟨hr, hr'⟩⟩ := hsh
    refine ⟨m, n, w, A, r, rfl, rfl, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [Component.env, Size.eval, List.lookup]

/-- The stores of the setup. -/
def uStore (m n w : ℕ) (A r : List ℕ) (us : List (List Bool)) : Tape.Store 17 :=
  ofList (inWords m n w A r ++ us)

theorem run_u2 (m n w : ℕ) (A r : List ℕ) :
    run (unaryB 2 16 13 5 14) (uStore m n w A r []) = uStore m n w A r [List.replicate w true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])]
  funext i
  fin_cases i <;> simp [uStore, inWords, bitsVal_bitsBE_size]

theorem run_u1 (m n w : ℕ) (A r : List ℕ) :
    run (unaryB 1 16 13 6 14) (uStore m n w A r [List.replicate w true]) =
      uStore m n w A r [List.replicate w true, List.replicate n true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])]
  funext i
  fin_cases i <;> simp [uStore, inWords, bitsVal_bitsBE_size]

theorem run_tm (m n w : ℕ) (A r : List ℕ) :
    run (tmplB 14 15 6 5 7) (uStore m n w A r [List.replicate w true, List.replicate n true]) =
      uStore m n w A r [List.replicate w true, List.replicate n true,
        List.replicate (n * w) false] := by
  rw [run_tmplB (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [uStore, inWords]) (by simp [uStore, inWords])]
  funext i
  fin_cases i <;> simp [uStore, inWords]

theorem run_setupU (m n w : ℕ) (A r : List ℕ) :
    run setupU (ofList (inWords m n w A r)) = uStore m n w A r [List.replicate w true,
      List.replicate n true, List.replicate (n * w) false] := by
  have e : ofList (inWords m n w A r) = uStore m n w A r [] := by simp [uStore]
  simp only [setupU, run_seq]
  rw [e, run_u2, run_u1, run_tm]

/-- The store before the rows. -/
def setupStore (m n w : ℕ) (A r : List ℕ) : Tape.Store 17 :=
  uStore m n w A r [List.replicate w true, List.replicate n true, List.replicate (n * w) false,
    A.flatMap (Component.bitsBE w), r.flatMap (Component.bitsBE 1), List.replicate w false,
    List.replicate w false]

theorem run_setup (m n w : ℕ) (A r : List ℕ) :
    run (.seq setupU regs) (ofList (inWords m n w A r)) = setupStore m n w A r := by
  rw [run_seq, run_setupU]
  funext i
  fin_cases i <;> simp [regs, uStore, inWords, setupStore, Prim.apply, run_prim]

theorem run_finish (s : Tape.Store 17) : run finish s = ofList [s 7] := by
  funext i
  fin_cases i <;> rfl

theorem flatMap_replicate_false (w : ℕ) : ∀ n : ℕ,
    ((List.range n).flatMap fun _ => List.replicate w false) = List.replicate (n * w) false
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_replicate_false w n, Nat.succ_mul,
      List.replicate_add]
    simp

theorem run_prog {ps : List ℕ} {xs : List (List ℕ)} (h : TMatVec.Admissible ps xs) :
    run prog (TMatVec.inputStore 17 ps xs) =
      TMatVec.outputStore0 17 ps (TMatVec.meaning ps xs []) := by
  obtain ⟨m, n, w, A, r, rfl, rfl, hA, hr, hA', hr'⟩ := admissible h
  have e : TMatVec.meaning [m, n, w] [A, r] [] = [(List.range n).map fun j =>
      (sumRange m fun i => r.getD i 0 * A.getD (i * n + j) 0) % 2 ^ w] := rfl
  rw [inputStore_eq, e, outputStore_eq, prog, run_seq, run_finish, run_ifBlank]
  congr 2
  split_ifs with hb
  · -- blank `A`: the output is `0^(n w)`
    have hb' : A.flatMap (Component.bitsBE w) = [] := by simpa [inWords] using hb
    have h0 : m * n * w = 0 := by
      have := congrArg List.length hb'
      rwa [length_flatMap_bitsBE, hA, List.length_nil] at this
    have hp : run blank (ofList (inWords m n w A r)) 7 = List.replicate (n * w) false := by
      rw [blank, run_seq, run_eq_of_preserves pads rfl (preserves_of_preservesB rfl), run_setupU]
      simp [uStore, inWords]
    rw [hp, List.flatMap_map]
    rcases Nat.mul_eq_zero.mp h0 with h0 | h0
    · rcases Nat.mul_eq_zero.mp h0 with h0 | h0
      · subst h0
        have : ∀ j ∈ List.range n, Component.bitsBE w ((sumRange 0 fun i => r.getD i 0 *
            A.getD (i * n + j) 0) % 2 ^ w) = List.replicate w false := fun j _ => by
          simp [sumRange, bitsBE_zero]
        rw [List.flatMap_congr this, flatMap_replicate_false]
      · subst h0; simp
    · subst h0
      rw [Nat.mul_zero, List.replicate_zero]
      symm
      apply List.eq_nil_of_length_eq_zero
      simp
  · -- nonblank `A`
    have hb' : A.flatMap (Component.bitsBE w) ≠ [] := by simpa [inWords] using hb
    have hpos : 0 < m * n * w := by
      rcases Nat.eq_zero_or_pos (m * n * w) with h0 | h0
      · exact absurd (List.eq_nil_of_length_eq_zero (by rw [length_flatMap_bitsBE, hA, h0])) hb'
      · exact h0
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hrun : run main (ofList (inWords m n w A r)) = run rows (setupStore m n w A r) := by
      rw [← run_setup]; rfl
    have h4 : (setupStore m n w A r 4).length = m := by simp [setupStore, uStore, inWords, hr]
    have h5 : (setupStore m n w A r 5).length = w := by simp [setupStore, uStore, inWords]
    have h6 : (setupStore m n w A r 6).length = n := by simp [setupStore, uStore, inWords]
    rw [hrun, run_rowLoop _ (by simp [setupStore, uStore, inWords])
      (by simp [setupStore, uStore, inWords]) (by simp [setupStore, uStore, inWords])
      (by simp [setupStore, uStore, inWords]) (by simp [setupStore, uStore, inWords, bitsBE_zero])
      (by simp [setupStore, uStore, inWords]) (by simp [setupStore, uStore, inWords])
      (by simp [setupStore, uStore, inWords, hA, hr]; ring)
      (by simp [setupStore, uStore, inWords, hr]) (by rw [h6]; exact hn)]
    simp only [Function.update_apply, Fin.reduceEq, ite_false, ite_true, h4]
    obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
    have hv := uRow_value hA hr hA' hr' (setupStore (m' + 1) n w A r) h5 h6
      (by simp [setupStore, uStore, inWords]) rfl rfl (m' + 1) le_rfl
    simp only [uRow, h5, h6, List.flatMap_map] at hv ⊢
    refine List.flatMap_congr fun j hj => ?_
    have hj' := List.mem_range.mp hj
    have := hv j hj'
    rw [← List.flatMap_map (g := Component.bitsBE w), chunk_flatMap _ (fun x hx => by
        obtain ⟨a, -, rfl⟩ := List.mem_map.mp hx
        exact Nat.mod_lt _ (by positivity)) j (by simpa using hj'),
      List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hj', Option.map_some,
      Option.getD_some] at this
    rw [this, sumRange_eq]

/-! ### Well-formedness and public tapes -/

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

/-- The public tapes: the parameters `n`, `w` and the scratch copy of a parameter. -/
def pub : Finset (Fin 17) := {1, 2, 16}

/-- Prove `Obl p` for a program whose bit branches choose between equal skeletons. -/
macro "obl_tac" : tactic => `(tactic| (repeat' first
  | exact Obl.prim _
  | refine Obl.seq ?_ ?_
  | refine Obl.loop _ ?_
  | refine Obl.ifBlank _ ?_ ?_
  | refine Obl.ifBit _ ?_ ?_ rfl))

theorem obl_rest : Obl (.seq regs rows) := by
  unfold regs rows rowBody colBody swapB swapStep loadB loadStep cloop push takeHead setZero
  obl_tac

theorem obl_tmpl : Obl (tmplB (14 : Fin 17) 15 6 5 7) := by
  unfold tmplB cloop
  obl_tac

theorem obl_pads : Obl pads := obl_of_noBitB rfl

theorem pub_cases {t : Fin 17} (ht : t ∈ pub) : t = 1 ∨ t = 2 ∨ t = 16 := by
  simpa [pub] using ht

theorem obp_setupU : ObP pub setupU :=
  .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
      (ObP.of_obl obl_tmpl rfl fun t ht => by
        rcases pub_cases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl))

theorem obp_first : ObP pub (.ifBlank 3 blank main) :=
  .ifBlank _ (.seq obp_setupU (ObP.of_obl obl_pads rfl fun t ht => by
      rcases pub_cases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl))
    (.seq obp_setupU (ObP.of_obl obl_rest rfl fun t ht => by
      rcases pub_cases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl))

theorem obl_finish : Obl finish := obl_of_noBitB rfl

theorem implements :
    (toComponent (progM (relay TMatVec prog))).Implements TMatVec
      fun ps => exactTime (relay TMatVec prog) (canon TMatVec 17 ps) :=
  implements_prog_seq TMatVec _ _ wf coinFree (P := pub)
    (fun i hi => by rcases pub_cases hi with rfl | rfl | rfl <;> simp [ParamOrBlank, TMatVec])
    obp_first obl_finish (fun _ => rfl) (by decide) fun _ _ h => run_prog h

/-! ### Counting the steps of the rows -/

/-- The sweeps of one swap. -/
def cSwap (M w : ℕ) : ℕ := 2 * M + 4 + w * (2 * M + 4 + (10 * M + 17))

/-- The sweeps of one column. -/
def cCol (M w : ℕ) : ℕ :=
  cSwap M w + ((2 * M + 4 + w * (2 * M + 4 + (4 * M + 8))) + ((1 + (2 * M + 3)) + (2 * M + 3)))

/-- The sweeps of one row. -/
def cRow (M n w : ℕ) : ℕ := (2 * M + 4 + n * (2 * M + 4 + cCol M w)) + (cSwap M w + (1 + (2 * M + 3)))

/-- The sweeps of the rows. -/
def cRows (M m n w : ℕ) : ℕ := 2 * M + 4 + m * (2 * M + 4 + cRow M n w)

theorem cnt_colBody (M : ℕ) (t : Tape.Store 17) (hw : 0 < (t 5).length) :
    cnt M colBody t = cCol M (t 5).length := by
  have e : cnt M colBody t = cnt M (swapB 15 5 7 10 12) t + (cnt M (loadB 15 5 11 8)
      (run (swapB 15 5 7 10 12) t) + ((1 + (2 * M + 3)) + (2 * M + 3))) := by
    simp only [colBody, cnt, add, setZero, Prim.pad, ite_self, Nat.add_zero]
  have p5 : run (swapB 15 5 7 10 12) t 5 = t 5 :=
    run_eq_of_preserves (swapB 15 5 7 10 12) rfl (preserves_of_preservesB rfl) t
  unfold swapB loadB at *
  rw [e, cnt_cloop_const _ _ _ _ _ (cnt_swapStep M 7 10 12) t hw,
    cnt_cloop_const _ _ _ _ _ (cnt_loadStep M 11 8) _ (by rw [p5]; exact hw), p5, cCol, cSwap]

theorem cnt_rowBody (M : ℕ) (t : Tape.Store 17) (hw : 0 < (t 5).length)
    (hn : 0 < (t 6).length) : cnt M rowBody t = cRow M (t 6).length (t 5).length := by
  have e : cnt M rowBody t = cnt M (cloop 14 6 colBody) t + (cnt M (swapB 15 5 7 10 12)
      (run (cloop 14 6 colBody) t) + (1 + (2 * M + 3))) := by
    simp only [rowBody, cnt, push, sin, Prim.pad, ite_self, Nat.add_zero]
  have p5 : run (cloop 14 6 colBody) t 5 = t 5 :=
    run_eq_of_preserves (cloop 14 6 colBody) rfl (preserves_of_preservesB rfl) t
  unfold swapB at *
  rw [e, cnt_cloop_const _ _ _ _ _ (cnt_swapStep M 7 10 12) _ (by rw [p5]; exact hw), p5]
  rw [cnt_cloop_pos M 14 6 colBody (fun u => u 5 = t 5) (cCol M (t 5).length)
    (fun u hu => by
      rw [roundStep, run_eq_of_preserves colBody rfl (preserves_of_preservesB (i := 5) rfl)]
      simp [Tape.tailAt, hu])
    (fun u hu => by
      rw [cnt_colBody M _ (by simp [Tape.tailAt, hu, hw])]
      simp [Tape.tailAt, hu])
    _ (by simp) hn, cRow, cSwap]

theorem cnt_rows (M : ℕ) (t : Tape.Store 17) (hw : 0 < (t 5).length)
    (hn : 0 < (t 6).length) (hm : 0 < (t 4).length) :
    cnt M rows t = cRows M (t 4).length (t 6).length (t 5).length := by
  rw [rows, cnt_cloop_pos M 13 4 rowBody (fun u => u 5 = t 5 ∧ u 6 = t 6)
    (cRow M (t 6).length (t 5).length)
    (fun u hu => by
      rw [roundStep, run_eq_of_preserves rowBody rfl (preserves_of_preservesB (i := 5) rfl),
        run_eq_of_preserves rowBody rfl (preserves_of_preservesB (i := 6) rfl)]
      simp [Tape.tailAt, hu])
    (fun u hu => by
      rw [cnt_rowBody M _ (by simp [Tape.tailAt, hu, hw]) (by simp [Tape.tailAt, hu, hn])]
      simp [Tape.tailAt, hu])
    _ (by simp) hm, cRows]

theorem cRows_ge {M m n w : ℕ} : m * (n * (w * M)) ≤ cRows M m n w := by
  have h1 : w * M ≤ cCol M w := by unfold cCol cSwap; nlinarith
  have h2 : n * (w * M) ≤ cRow M n w := by
    unfold cRow; have := Nat.mul_le_mul_left n h1; nlinarith
  unfold cRows; have := Nat.mul_le_mul_left m h2; nlinarith

theorem cRows_le {M m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 1 ≤ w) :
    cRows M m n w ≤ 110 * (m * (n * (w * (M + 1)))) := by
  set K := w * (M + 1) with hK
  have hMK : M + 1 ≤ K := Nat.le_mul_of_pos_left _ hw
  have hs : cSwap M w ≤ 25 * K := by unfold cSwap; nlinarith
  have h1 : cCol M w ≤ 60 * K := by unfold cCol; nlinarith
  have h2 : cRow M n w ≤ 100 * (n * K) := by
    unfold cRow
    have a1 := Nat.mul_le_mul_left n h1
    have a2 : K ≤ n * K := Nat.le_mul_of_pos_left _ hn
    have a3 : n * (M + 1) ≤ n * K := Nat.mul_le_mul_left n hMK
    have e : n * (2 * M + 4 + cCol M w) = 2 * (n * (M + 1)) + 2 * n + n * cCol M w := by ring
    have a4 : n ≤ n * (M + 1) := Nat.le_mul_of_pos_right _ (by omega)
    have e3 : n * (60 * K) = 60 * (n * K) := by ring
    omega
  unfold cRows
  have a1 := Nat.mul_le_mul_left m h2
  have a2 : n * K ≤ m * (n * K) := Nat.le_mul_of_pos_left _ hm
  have a5 : K ≤ n * K := Nat.le_mul_of_pos_left _ hn
  have a3 : m * (M + 1) ≤ m * (n * K) := Nat.mul_le_mul_left m (hMK.trans a5)
  have a4 : m ≤ m * (M + 1) := Nat.le_mul_of_pos_right _ (by omega)
  have e : m * (2 * M + 4 + cRow M n w) = 2 * (m * (M + 1)) + 2 * m + m * cRow M n w := by ring
  have e2 : m * (100 * (n * K)) = 100 * (m * (n * K)) := by ring
  omega

/-! ### Running time -/

theorem cnt_finish (M : ℕ) (t : Tape.Store 17) : cnt M finish t = 17 * (2 * M + 3) := by
  simp [finish, seqs, List.range_succ, cnt, Prim.pad]
  ring

theorem exactTime_finish_le {M : ℕ} (t : Tape.Store 17) (ht : maxLen t ≤ M) :
    exactTime finish t ≤ 17 * (2 * M + 3) :=
  (exactTime_le_cnt finish t (maxLe_of_noGrow finish rfl t ht)).trans (cnt_finish M t).le

theorem cnt_regs (M : ℕ) (t : Tape.Store 17) : cnt M regs t = 6 * (2 * M + 3) := by
  simp [regs, setZero, cnt, Prim.pad]
  ring

/-- The zero inputs. -/
def zStore (m n w : ℕ) : Tape.Store 17 :=
  ofList (inWords m n w (List.replicate (m * n) 0) (List.replicate m 0))

theorem canon_eq (m n w : ℕ) : canon TMatVec 17 [m, n, w] = zStore m n w := by
  rw [canon, zStore, ← inputStore_eq]
  rfl

theorem maxLen_inWords_le {m n w : ℕ} {A r : List ℕ} {L : ℕ} (h0 : Nat.size m ≤ L)
    (h1 : Nat.size n ≤ L) (h2 : Nat.size w ≤ L) (h3 : A.length * w ≤ L) (h4 : r.length ≤ L) :
    maxLen (ofList (inWords m n w A r) : Tape.Store 17) ≤ L := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [inWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl <;> simp [*]

theorem maxLen_uStore {m n w : ℕ} {A r : List ℕ} {us : List (List Bool)} {M : ℕ}
    (hM : maxLen (ofList (inWords m n w A r) : Tape.Store 17) ≤ M)
    (hus : ∀ u ∈ us, u.length ≤ M) : maxLen (uStore m n w A r us) ≤ M := by
  refine maxLen_ofList_le fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := length_le_maxLen (ofList (inWords m n w A r) : Tape.Store 17) ⟨i, by
      simp [inWords] at hi; omega⟩
    simp only [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at this
    omega
  · exact hus x hx

theorem uStore_nil (m n w : ℕ) (A r : List ℕ) :
    uStore m n w A r [] = ofList (inWords m n w A r) := by simp [uStore]

theorem maxLe_setupU (m n w : ℕ) (A r : List ℕ) {M : ℕ}
    (hM : maxLen (ofList (inWords m n w A r) : Tape.Store 17) ≤ M) (hn : n ≤ M) (hw : w ≤ M)
    (hnw : n * w ≤ M) : MaxLe M setupU (ofList (inWords m n w A r)) := by
  rw [← uStore_nil]
  refine ⟨maxLe_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (by rw [uStore_nil]; exact hM) (by simpa [uStore, inWords, bitsVal_bitsBE_size]), ?_⟩
  rw [run_u2]
  refine ⟨maxLe_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (maxLen_uStore hM (by simpa)) (by simpa [uStore, inWords, bitsVal_bitsBE_size]), ?_⟩
  rw [run_u1]
  exact maxLe_tmplB (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [uStore, inWords]) (maxLen_uStore hM (by simp [hw, hn]))
    (by simpa [uStore, inWords] using hnw)

theorem cnt_setupU_le (m n w : ℕ) (A r : List ℕ) (M : ℕ) :
    cnt M setupU (ofList (inWords m n w A r)) ≤
      20 * (Nat.size w + w + 1) * (M + 1) + 20 * (Nat.size n + n + 1) * (M + 1) +
        (4 * M + 9) * (1 + 2 * n + n * w) := by
  rw [← uStore_nil]
  have e : cnt M setupU (uStore m n w A r []) =
      cnt M (unaryB 2 16 13 5 14) (uStore m n w A r []) +
      (cnt M (unaryB 1 16 13 6 14) (run (unaryB 2 16 13 5 14) (uStore m n w A r [])) +
      cnt M (tmplB 14 15 6 5 7) (run (unaryB 1 16 13 6 14)
        (run (unaryB 2 16 13 5 14) (uStore m n w A r [])))) := rfl
  rw [run_u2, run_u1] at e
  have h2 := cnt_unaryB_le (src := 2) (rem := 16) (cnt := 13) (dst := 5) (tmp := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (uStore m n w A r [])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (by simp [uStore, inWords]) M
  have h1 := cnt_unaryB_le (src := 1) (rem := 16) (cnt := 13) (dst := 6) (tmp := 14)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (uStore m n w A r [List.replicate w true])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (by simp [uStore, inWords]) M
  have h0 := cnt_tmplB_le (C₁ := (14 : Fin 17)) (C₂ := 15) (X := 6) (Y := 5) (U := 7)
    (by decide) (by decide) (by decide) M
    (uStore m n w A r [List.replicate w true, List.replicate n true])
  have p1 : ∀ us, uStore m n w A r us 1 = Component.bitsBE (Nat.size n) n := fun _ => rfl
  have p2 : ∀ us, uStore m n w A r us 2 = Component.bitsBE (Nat.size w) w := fun _ => rfl
  rw [p1, Component.length_bitsBE, bitsVal_bitsBE_size] at h1
  rw [p2, Component.length_bitsBE, bitsVal_bitsBE_size] at h2
  have l6 : (uStore m n w A r [List.replicate w true, List.replicate n true] 6).length = n := by
    simp [uStore, inWords]
  have l5 : (uStore m n w A r [List.replicate w true, List.replicate n true] 5).length = w := by
    simp [uStore, inWords]
  rw [l6, l5] at h0
  rw [e]
  omega

/-- The steps of one `padL` over a word of length `l`. -/
def cPad (M l : ℕ) : ℕ := 2 * M + 3 + (1 + if l = 0 then 1 else l * (2 * M + 4 + (2 * M + 3)))

theorem cnt_padL (M : ℕ) (X : Fin 17) (t : Tape.Store 17) :
    cnt M (padL X) t = cPad M (t X).length := by
  rw [padL, cnt_cloop_eq M 14 X (nop 12) (fun _ => True) (2 * M + 3) (fun _ _ => trivial)
    (fun _ _ => by simp [nop, cnt, Prim.pad]) t trivial, cPad]
  simp [List.length_eq_zero_iff]

theorem run_padL_apply (X : Fin 17) (t : Tape.Store 17) {i : Fin 17} (h12 : i ≠ 12)
    (h14 : i ≠ 14) : run (padL X) t i = t i :=
  run_eq_of_preserves (padL X) rfl (by
    simp [padL, cloop, nop, Preserves, Prim.writes]
    refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
          first | exact h14 h | exact h14 h.symm | exact h12 h) t

theorem cnt_pads (M : ℕ) (t : Tape.Store 17) : cnt M pads t =
    cPad M (t 7).length + (cPad M (t 6).length + (cPad M (t 5).length + (cPad M (t 4).length +
      (cPad M (t 0).length + (cPad M (t 1).length + cPad M (t 2).length))))) := by
  simp (disch := decide) only [pads, cnt, cnt_padL, run_padL_apply]

theorem cPad_ge (M l : ℕ) : l * M ≤ cPad M l := by
  unfold cPad
  split_ifs with h
  · simp [h]
  · nlinarith

theorem cPad_le {B l : ℕ} (hl : l ≤ B) : cPad B l ≤ 13 * ((B + 1) * (B + 1)) := by
  unfold cPad
  split_ifs with h
  · nlinarith
  · have := Nat.mul_le_mul_right (2 * B + 4 + (2 * B + 3)) hl
    nlinarith

theorem steps_main {m n w : ℕ} (hpos : 0 < m * n * w) :
    (m * n * w) * (m * n * w) ≤ exactTime prog (canon TMatVec 17 [m, n, w]) ∧
      exactTime prog (canon TMatVec 17 [m, n, w]) ≤ 1000 * ((m * n * w) * (m * n * w)) := by
  set X := m * n * w with hX
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
  have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
  have hmX : m ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnX : n ≤ X := by
    rw [hX, Nat.mul_comm m, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hwX : w ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hnwX : n * w ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hm
  have sm := size_le_self m; have sn := size_le_self n; have sw := size_le_self w
  rw [canon_eq]
  set A0 := List.replicate (m * n) 0 with hA0
  set r0 := List.replicate m 0 with hr0
  have hZe : zStore m n w = ofList (inWords m n w A0 r0) := rfl
  rw [hZe]
  set Z := (ofList (inWords m n w A0 r0) : Tape.Store 17) with hZ
  have hZ3 : Z 3 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hZ, inWords, hA0] at this
    omega
  have hZL : maxLen Z ≤ X := maxLen_inWords_le (by omega) (by omega) (by omega)
    (by simp [hA0]; omega) (by simp [hr0]; omega)
  have hS1 : run (.seq setupU regs) Z = setupStore m n w A0 r0 := run_setup _ _ _ _ _
  set s1 := setupStore m n w A0 r0 with hs1
  have hsuL : maxLen (run setupU Z) ≤ X := by
    rw [hZ, run_setupU]; exact maxLen_uStore hZL (by simp; omega)
  have hs1L : maxLen s1 ≤ X := by
    rw [hs1, setupStore]
    exact maxLen_uStore hZL (by simp [hA0, hr0]; omega)
  have hs13 : (s1 3).length = X := by
    simp [hs1, setupStore, uStore, inWords, hA0, hX]
  have h4 : (s1 4).length = m := by
    simp [hs1, setupStore, uStore, inWords, hr0]
  have h5 : (s1 5).length = w := by simp [hs1, setupStore, uStore, inWords]
  have h6 : (s1 6).length = n := by simp [hs1, setupStore, uStore, inWords]
  have hrows : exactTime rows s1 = cRows X m n w := by
    refine le_antisymm ?_ ?_
    · refine (exactTime_le_cnt rows s1 (maxLe_of_noGrow rows rfl s1 hs1L)).trans ?_
      rw [cnt_rows X s1 (by omega) (by omega) (by omega), h4, h5, h6]
    · have hg := cnt_le_exactTime rows s1
        (maxGe_of_preserves (c := 3) rows rfl (preserves_of_preservesB rfl) s1)
      rw [hs13, cnt_rows X s1 (by omega) (by omega) (by omega), h4, h5, h6] at hg
      exact hg
  have hmain : exactTime main Z = exactTime setupU Z + (exactTime regs (run setupU Z) +
      exactTime rows s1) := by rw [← hS1]; rfl
  have hsu : exactTime setupU Z ≤ 20 * (Nat.size w + w + 1) * (X + 1) +
      20 * (Nat.size n + n + 1) * (X + 1) + (4 * X + 9) * (1 + 2 * n + n * w) :=
    (exactTime_le_cnt _ _ (maxLe_setupU _ _ _ _ _ hZL hnX hwX hnwX)).trans
      (cnt_setupU_le _ _ _ _ _ X)
  have hrg : exactTime regs (run setupU Z) ≤ 6 * (2 * X + 3) :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow regs rfl _ hsuL)).trans (cnt_regs X _).le
  have hfin : exactTime finish (run main Z) ≤ 17 * (2 * X + 3) := by
    refine exactTime_finish_le _ ?_
    have : run main Z = run rows s1 := by rw [← hS1]; rfl
    rw [this]
    exact (maxLen_run_noGrow (p := rows) rfl s1).trans hs1L
  have e : exactTime prog Z = 1 + exactTime main Z + exactTime finish (run main Z) := by
    rw [prog, exactTime_seq, exactTime_ifBlank, ite_eq_right_of_eq_false _ _ (eq_false hZ3),
      run_ifBlank, ite_eq_right_of_eq_false _ _ (eq_false hZ3)]
  rw [e, hmain, hrows]
  have hlo := cRows_ge (M := X) (m := m) (n := n) (w := w)
  have hhi := cRows_le (M := X) hm hn hw
  have eX : m * (n * (w * X)) = X * X := by rw [hX]; ring
  have eX1 : m * (n * (w * (X + 1))) = X * X + X := by rw [hX]; ring
  rw [eX] at hlo
  rw [eX1] at hhi
  have hX1 : 1 ≤ X := by omega
  constructor
  · omega
  · have b : ∀ a, a ≤ 3 * X → a * (X + 1) ≤ 6 * (X * X) := fun a ha => by
      have := Nat.mul_le_mul ha (show X + 1 ≤ 2 * X by omega)
      calc a * (X + 1) ≤ 3 * X * (2 * X) := this
        _ = 6 * (X * X) := by ring
    have a1 := b (Nat.size w + w + 1) (by omega)
    have a2 := b (Nat.size n + n + 1) (by omega)
    have a3 : (4 * X + 9) * (1 + 2 * n + n * w) ≤ 52 * (X * X) := by
      have := Nat.mul_le_mul (show 4 * X + 9 ≤ 13 * X by omega)
        (show 1 + 2 * n + n * w ≤ 4 * X by omega)
      calc _ ≤ 13 * X * (4 * X) := this
        _ = 52 * (X * X) := by ring
    have a4 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX1
    simp only [Nat.mul_assoc] at hsu a1 a2
    omega

theorem steps_blank {m n w : ℕ} (h0 : m * n * w = 0) :
    1 ≤ exactTime prog (canon TMatVec 17 [m, n, w]) ∧
    (n * w + n + w + m + Nat.size m + Nat.size n + Nat.size w) *
        (n * w + n + w + m + Nat.size m + Nat.size n + Nat.size w) ≤
      7 * exactTime prog (canon TMatVec 17 [m, n, w]) ∧
    exactTime prog (canon TMatVec 17 [m, n, w]) ≤
      300 * ((maxLen (zStore m n w) + n + w + n * w + 1) *
        (maxLen (zStore m n w) + n + w + n * w + 1)) := by
  rw [canon_eq]
  set A0 := List.replicate (m * n) 0 with hA0
  set r0 := List.replicate m 0 with hr0
  have hZe : zStore m n w = ofList (inWords m n w A0 r0) := rfl
  rw [hZe]
  set Z := (ofList (inWords m n w A0 r0) : Tape.Store 17) with hZ
  set B := maxLen Z + n + w + n * w with hB
  have hZ3 : Z 3 = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [hZ, inWords, hA0, h0]
  set s2 := uStore m n w A0 r0 [List.replicate w true, List.replicate n true,
    List.replicate (n * w) false] with hs2
  have hsu : run setupU Z = s2 := run_setupU _ _ _ _ _
  have e : exactTime prog Z = 1 + (exactTime setupU Z + exactTime pads s2) +
      exactTime finish (run pads s2) := by
    rw [prog, exactTime_seq, exactTime_ifBlank, ite_eq_left_of_eq_true _ _ (eq_true hZ3),
      run_ifBlank, ite_eq_left_of_eq_true _ _ (eq_true hZ3), blank, exactTime_seq, run_seq, hsu]
  have l7 : (s2 7).length = n * w := by simp [hs2, uStore, inWords]
  have l6 : (s2 6).length = n := by simp [hs2, uStore, inWords]
  have l5 : (s2 5).length = w := by simp [hs2, uStore, inWords]
  have l4 : (s2 4).length = m := by simp [hs2, uStore, inWords, hr0]
  have l0 : (s2 0).length = Nat.size m := by simp [hs2, uStore, inWords]
  have l1 : (s2 1).length = Nat.size n := by simp [hs2, uStore, inWords]
  have l2 : (s2 2).length = Nat.size w := by simp [hs2, uStore, inWords]
  rw [e]
  refine ⟨by omega, ?_, ?_⟩
  · -- the sweeps of `pads`
    set Mg := Nat.max (Nat.max (Nat.max (s2 7).length (s2 6).length)
      (Nat.max (s2 5).length (s2 4).length))
      (Nat.max (Nat.max (s2 0).length (s2 1).length) (s2 2).length) with hMg
    have hge : MaxGe Mg pads s2 := by
      have g : ∀ c : Fin 17, c ≠ 12 → c ≠ 14 → MaxGe (s2 c).length pads s2 := fun c h12 h14 =>
        maxGe_of_preserves pads rfl (by
          simp [pads, padL, cloop, nop, Preserves, Prim.writes]
          refine ⟨?_, ?_, ?_⟩ <;> intro h <;>
          first | exact h14 h | exact h14 h.symm | exact h12 h) s2
      exact MaxGe.max (MaxGe.max (MaxGe.max (g 7 (by decide) (by decide))
        (g 6 (by decide) (by decide))) (MaxGe.max (g 5 (by decide) (by decide))
        (g 4 (by decide) (by decide)))) (MaxGe.max (MaxGe.max (g 0 (by decide) (by decide))
        (g 1 (by decide) (by decide))) (g 2 (by decide) (by decide)))
    have hp := cnt_le_exactTime pads s2 hge
    rw [cnt_pads] at hp
    have c7 := cPad_ge Mg (s2 7).length
    have c6 := cPad_ge Mg (s2 6).length
    have c5 := cPad_ge Mg (s2 5).length
    have c4 := cPad_ge Mg (s2 4).length
    have c0 := cPad_ge Mg (s2 0).length
    have c1 := cPad_ge Mg (s2 1).length
    have c2 := cPad_ge Mg (s2 2).length
    simp only [l7, l6, l5, l4, l0, l1, l2] at c7 c6 c5 c4 c0 c1 c2 hMg hp
    set S := n * w + n + w + m + Nat.size m + Nat.size n + Nat.size w with hS
    have hSM : S ≤ 7 * Mg := by
      simp only [hMg, Nat.max_def]
      split_ifs <;> omega
    have k1 : S * S ≤ S * (7 * Mg) := Nat.mul_le_mul_left S hSM
    have k2 : S * Mg = n * w * Mg + n * Mg + w * Mg + m * Mg + Nat.size m * Mg +
        Nat.size n * Mg + Nat.size w * Mg := by rw [hS]; ring
    have k3 : S * (7 * Mg) = 7 * (S * Mg) := by ring
    omega
  · -- the upper bound
    have hZL : maxLen Z ≤ B := by omega
    have hn : n ≤ B := by omega
    have hw : w ≤ B := by omega
    have hnw : n * w ≤ B := by omega
    have sw : Nat.size w ≤ B := by
      have := length_le_maxLen Z 2
      have e2 : (Z 2).length = Nat.size w := by simp [hZ, inWords]
      omega
    have sn : Nat.size n ≤ B := by
      have := length_le_maxLen Z 1
      have e1 : (Z 1).length = Nat.size n := by simp [hZ, inWords]
      omega
    have hs2L : maxLen s2 ≤ B := maxLen_uStore hZL (by simp; omega)
    have hset : exactTime setupU Z ≤ 20 * (Nat.size w + w + 1) * (B + 1) +
        20 * (Nat.size n + n + 1) * (B + 1) + (4 * B + 9) * (1 + 2 * n + n * w) :=
      (exactTime_le_cnt _ _ (maxLe_setupU _ _ _ _ _ hZL hn hw hnw)).trans
        (cnt_setupU_le _ _ _ _ _ B)
    have hpd : exactTime pads s2 ≤ cnt B pads s2 :=
      exactTime_le_cnt _ _ (maxLe_of_noGrow pads rfl s2 hs2L)
    rw [cnt_pads] at hpd
    have hb : ∀ i : Fin 17, (s2 i).length ≤ B := fun i => (length_le_maxLen s2 i).trans hs2L
    have c7 := cPad_le (hb 7)
    have c6 := cPad_le (hb 6)
    have c5 := cPad_le (hb 5)
    have c4 := cPad_le (hb 4)
    have c0 := cPad_le (hb 0)
    have c1 := cPad_le (hb 1)
    have c2 := cPad_le (hb 2)
    have hfin : exactTime finish (run pads s2) ≤ 17 * (2 * B + 3) :=
      exactTime_finish_le _ ((maxLen_run_noGrow (p := pads) rfl s2).trans hs2L)
    have P1 : B + 1 ≤ (B + 1) * (B + 1) := Nat.le_mul_of_pos_left _ (by omega)
    have b : ∀ a, a ≤ 2 * (B + 1) → 20 * a * (B + 1) ≤ 40 * ((B + 1) * (B + 1)) :=
      fun a ha => by
        have := Nat.mul_le_mul ha (le_refl (B + 1))
        calc 20 * a * (B + 1) = 20 * (a * (B + 1)) := by ring
          _ ≤ 20 * (2 * (B + 1) * (B + 1)) := Nat.mul_le_mul_left 20 this
          _ = 40 * ((B + 1) * (B + 1)) := by ring
    have a1 := b (Nat.size w + w + 1) (by omega)
    have a2 := b (Nat.size n + n + 1) (by omega)
    have a3 : (4 * B + 9) * (1 + 2 * n + n * w) ≤ 27 * ((B + 1) * (B + 1)) := by
      have := Nat.mul_le_mul (show 4 * B + 9 ≤ 9 * (B + 1) by omega)
        (show 1 + 2 * n + n * w ≤ 3 * (B + 1) by omega)
      calc _ ≤ 9 * (B + 1) * (3 * (B + 1)) := this
        _ = 27 * ((B + 1) * (B + 1)) := by ring
    omega

end TMatVecTM

/-- The order of the parameter words and the unary words. -/
def TMatVecTM.zb : Size :=
  .add "m" (.add "n" (.add "w" (.add (.mul "n" "w") (.add (.clog2 "m") (.add (.clog2 "n")
    (.add (.clog2 "w") (.const 1)))))))

/-- **`TMatVec` on column primitives**: `Θ((m n w)²)` steps, and `Θ(z²)` steps for the size `z`
of the parameter words and the unary words when `m n w = 0`. -/
def TMatVec.tm : Circuit.Impl TMatVec :=
  progImpl TMatVec TMatVec.shaped TMatVecTM.prog
    (.add (.mul TMatVecTM.zb TMatVecTM.zb)
    (.mul (.mul (.mul "m" "n") "w") (.mul (.mul "m" "n") "w")))
    TMatVecTM.implements (by decide)
    ⟨10000, by norm_num, fun ps hps => by
    match ps, hps with
    | [m, n, w], _ =>
      obtain ⟨Zb, hZb⟩ : ∃ Zb, Zb = m + (n + (w + (n * w + (Nat.clog 2 m + (Nat.clog 2 n +
          (Nat.clog 2 w + 1)))))) := ⟨_, rfl⟩
      have ez : TMatVecTM.zb.eval 0 (TMatVec.env [m, n, w]) = Zb := by rw [hZb]; rfl
      have e1 : TMatVec.env [m, n, w] "m" = m := rfl
      have e2 : TMatVec.env [m, n, w] "n" = n := rfl
      have e3 : TMatVec.env [m, n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2, e3, ez]
      have c1 := clog_le_size m; have c2 := clog_le_size n; have c3 := clog_le_size w
      have d1 := size_le_clog m; have d2 := size_le_clog n; have d3 := size_le_clog w
      rcases Nat.eq_zero_or_pos (m * n * w) with h0 | hpos
      · obtain ⟨hlo1, hlo, hhi⟩ := TMatVecTM.steps_blank h0
        have hL := TMatVecTM.maxLen_inWords_le (m := m) (n := n) (w := w)
          (A := List.replicate (m * n) 0) (r := List.replicate m 0)
          (L := Nat.size m + Nat.size n + Nat.size w + m) (by omega) (by omega)
          (by omega) (by simp [h0]) (by simp)
        change maxLen (TMatVecTM.zStore m n w) ≤ _ at hL
        set L := maxLen (TMatVecTM.zStore m n w)
        set S := n * w + n + w + m + Nat.size m + Nat.size n + Nat.size w
        rw [h0, Nat.zero_mul, Nat.add_zero]
        set T := exactTime TMatVecTM.prog (canon TMatVec 17 [m, n, w])
        have hZ1 : 1 ≤ Zb := by omega
        constructor
        · have := Nat.mul_le_mul (show L + n + w + n * w + 1 ≤ 4 * Zb by omega)
            (show L + n + w + n * w + 1 ≤ 4 * Zb by omega)
          have e : 4 * Zb * (4 * Zb) = 16 * (Zb * Zb) := by ring
          omega
        · have := Nat.mul_le_mul (show Zb ≤ S + 1 by omega) (show Zb ≤ S + 1 by omega)
          have e : (S + 1) * (S + 1) = S * S + 2 * S + 1 := by ring
          have := Nat.le_mul_self S
          omega
      · obtain ⟨hlo, hhi⟩ := TMatVecTM.steps_main hpos
        set X := m * n * w with hX
        have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
        have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
        have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
        have hmX : m ≤ X := by
          rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
        have hnX : n ≤ X := by
          rw [hX, Nat.mul_comm m, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
        have hwX : w ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by positivity)
        have hnwX : n * w ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hm
        have sm := size_le_self m; have sn := size_le_self n; have sw := size_le_self w
        have := Nat.mul_le_mul (show Zb ≤ 8 * X by omega) (show Zb ≤ 8 * X by omega)
        have e : 8 * X * (8 * X) = 64 * (X * X) := by ring
        constructor <;> omega⟩

end SigabaNeo.Lattices.PKE.Regev
