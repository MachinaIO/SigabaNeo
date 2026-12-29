import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Lattices.PKE.Regev.Impl.MatBlocks

/-!
# `MatVec` on column primitives

`b_i = e_i + Σ_j A_{ij} s_j mod 2^w` on 18 tapes:

| tape | word |
| --- | --- |
| `0` `1` `2` | the parameters `m`, `n`, `w` |
| `3` `4` `5` | the inputs `A`, `s`, `e` |
| `6` `7` `8` | `1^w`, `1^n`, `1^m` (from the parameters, `unaryB`) |
| `9` | a copy of `A`, rotated by one word per product |
| `10` `11` `12` | the registers `acc`, `P`, `S` of `w` bits |
| `13` | a scratch bit |
| `14` `15` `16` | the loop counters (rows, columns, bits) |
| `17` | a scratch copy of a parameter (`unaryB`) |

If `A` is blank (`m n w = 0`) the output is `e`. Otherwise every row `i` swaps `acc` with the first
word of the queue `e` (`swapB`): `acc := e_i`, and the previous row's result goes to the end of
`e`. Every column `j` loads `s_j` into `S` (rotating `s`), multiplies it with the next word of the
copy of `A` by Horner's rule into `P`, and adds `P` to `acc`. A last swap puts the result of the
last row at the end of `e`, which then holds `b`. Every step sweeps all tapes, so the machine takes
`Θ((m n w)²)` steps, and `Θ(n w + m w + log m + log n + log w)` steps when `m n w = 0`.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines MatTM

namespace MatVecTM

/-- One column: `acc := acc + S · A_{ij}`, with `S := s_j`. -/
def colBody : Prog 18 :=
  .seq (loadB 16 6 12 4) (.seq (hornerB 16 6 11 12 9) (.seq (add 10 11)
    (.seq (setZero 11) (setZero 12))))

/-- One row: swap `acc` with the head of `e`, then the columns. -/
def rowBody : Prog 18 := .seq (swapB 16 6 5 10 13) (cloop 15 7 colBody)

/-- The rows, then the last swap. -/
def rows : Prog 18 := .seq (cloop 14 8 rowBody) (swapB 16 6 5 10 13)

/-- The unary words of the parameters. -/
def unaries : Prog 18 :=
  .seq (unaryB 2 17 14 6 15) (.seq (unaryB 1 17 14 7 15) (unaryB 0 17 14 8 15))

/-- The copy of `A` and the registers. -/
def regs : Prog 18 :=
  .seq (.prim (.copy 9 3)) (.seq (.prim (.copy 10 6)) (.seq (setZero 10)
    (.seq (.prim (.copy 11 6)) (.seq (setZero 11) (.seq (.prim (.copy 12 6)) (setZero 12))))))

/-- The computation for a nonblank `A`. -/
def main : Prog 18 := .seq unaries (.seq regs rows)

/-- Move `e` to tape `0` and clear the other tapes. -/
def finish : Prog 18 :=
  seqs (.prim (.copy 0 5)) ((List.range 17).map fun i => .prim (.clear (Fin.ofNat 18 (i + 1))))

/-- The program. -/
def prog : Prog 18 := .seq (.ifBlank 3 (nop 0) main) finish

theorem bitsVal_replicate_false (w : ℕ) : bitsVal (List.replicate w false) = 0 := by
  induction w with
  | zero => rfl
  | succ w ih => simp [List.replicate_succ, ih]

theorem bitsBE_zero (w : ℕ) : Component.bitsBE w 0 = List.replicate w false :=
  (eq_bitsBE (by simp) (bitsVal_replicate_false w)).symm

/-! ### One column -/

theorem run_colBody (s : Tape.Store 18) (hC : s 16 = []) (hP : s 11 = Component.bitsBE (s 6).length 0)
    (hS : s 12 = Component.bitsBE (s 6).length 0) (hA : (s 10).length = (s 6).length)
    (h4 : (s 6).length ≤ (s 4).length) (h9 : (s 6).length ≤ (s 9).length) :
    run colBody s = Function.update (Function.update (Function.update s
      10 (Component.bitsBE (s 6).length ((bitsVal (s 10) + bitsVal ((s 4).take (s 6).length) *
        bitsVal ((s 9).take (s 6).length)) % 2 ^ (s 6).length)))
      9 (rot (s 6).length (s 9))) 4 (rot (s 6).length (s 4)) := by
  set w := (s 6).length with hw
  simp only [colBody, run_seq]
  rw [run_loadB (by decide) (by decide) (by decide) s hC (by rw [hS, Component.length_bitsBE]) h4]
  rw [run_hornerB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _
    (by simp [hC]) (by simp [hP, ← hw]) (by simp [← hw, h4]) (by simp [← hw, h9])]
  simp only [add, run_prim, Prim.apply, run_setZero, Function.update_apply, Fin.reduceEq,
    ite_false, ite_true, ← hw]
  have hv : bitsVal (carryOp addBit (s 10) (Component.bitsBE w (bitsVal ((s 4).take w) *
      bitsVal ((s 9).take w) % 2 ^ w))).2 = (bitsVal (s 10) + bitsVal ((s 4).take w) *
        bitsVal ((s 9).take w)) % 2 ^ w := by
    rw [bitsVal_add _ _ (by simp [hA]), bitsVal_bitsBE, Nat.mod_mod, hA, Nat.add_mod_mod]
  have hl2 : (carryOp addBit (s 10) (Component.bitsBE w (bitsVal ((s 4).take w) *
      bitsVal ((s 9).take w) % 2 ^ w))).2.length = w := by simp [hA]
  have h4' : ((s 4).take w).length = w := by simp; omega
  rw [eq_bitsBE hl2 hv, Component.length_bitsBE, h4', ← bitsBE_zero, ← hP]
  clear hv hl2 h4'
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-! ### The columns of a row -/

/-- The products of a row: `Σ_{j < n} (x.drop (j w)).take w · (y.drop (j w)).take w`. -/
def dot (w : ℕ) (x y : List Bool) (n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range n, bitsVal ((x.drop (j * w)).take w) * bitsVal ((y.drop (j * w)).take w)

theorem run_cols (t : Tape.Store 18) (h15 : t 15 = []) (h16 : t 16 = [])
    (hP : t 11 = Component.bitsBE (t 6).length 0) (hS : t 12 = Component.bitsBE (t 6).length 0)
    (hA : (t 10).length = (t 6).length) (h4 : (t 4).length = (t 7).length * (t 6).length)
    (h9 : (t 7).length * (t 6).length ≤ (t 9).length) :
    run (cloop 15 7 colBody) t = Function.update (Function.update (Function.update t
      10 (Component.bitsBE (t 6).length ((bitsVal (t 10) + dot (t 6).length (t 4) (t 9) (t 7).length) %
        2 ^ (t 6).length))) 9 (rot ((t 7).length * (t 6).length) (t 9))) 4 (t 4) := by
  set w := (t 6).length with hw
  set n := (t 7).length with hn
  let H : ℕ → Tape.Store 18 := fun j => Function.update (Function.update (Function.update t
    10 (Component.bitsBE w ((bitsVal (t 10) + dot w (t 4) (t 9) j) % 2 ^ w))) 9 (rot (j * w) (t 9)))
    4 (rot (j * w) (t 4))
  have hH : H n = Function.update (Function.update (Function.update t
      10 (Component.bitsBE w ((bitsVal (t 10) + dot w (t 4) (t 9) n) % 2 ^ w))) 9
      (rot (n * w) (t 9))) 4 (t 4) := by
    simp only [H, ← h4, rot_length]
  rw [← hH]
  refine run_cloop 15 7 _ H t ?_ (by simp [H, h15]) fun j hj v => ?_
  · have : Component.bitsBE w ((bitsVal (t 10) + dot w (t 4) (t 9) 0) % 2 ^ w) = t 10 := by
      rw [dot, Finset.sum_range_zero, Nat.add_zero, Nat.mod_eq_of_lt (hA ▸ bitsVal_lt _),
        bitsBE_bitsVal hA]
    simp [H, this, rot_zero]
  have hj' : (j + 1) * w ≤ n * w := Nat.mul_le_mul_right _ (by omega)
  have hjw : j * w + w = (j + 1) * w := by ring
  have l4 := length_rot (j * w) (t 4) (by omega)
  have l9 := length_rot (j * w) (t 9) (by omega)
  rw [run_colBody _ (by simp [H, h16]) (by simp [H, hP, ← hw]) (by simp [H, hS, ← hw])
    (by simp [H, ← hw]) (by simp [H, ← hw, l4]; omega) (by simp [H, ← hw, l9]; omega)]
  have e6 : (Function.update (H j) 15 v) 6 = t 6 := by simp [H]
  have e10 : (Function.update (H j) 15 v) 10 =
      Component.bitsBE w ((bitsVal (t 10) + dot w (t 4) (t 9) j) % 2 ^ w) := by simp [H]
  have e9 : (Function.update (H j) 15 v) 9 = rot (j * w) (t 9) := by simp [H]
  have e4 : (Function.update (H j) 15 v) 4 = rot (j * w) (t 4) := by simp [H]
  rw [e6, ← hw, e10, e9, e4, take_rot (by omega), take_rot (by omega), rot_rot (by omega),
    rot_rot (by omega), hjw, bitsVal_bitsBE, Nat.mod_mod, Nat.mod_add_mod, Nat.add_assoc]
  have hd : dot w (t 4) (t 9) j + bitsVal (((t 4).drop (j * w)).take w) *
      bitsVal (((t 9).drop (j * w)).take w) = dot w (t 4) (t 9) (j + 1) := by
    simp [dot, Finset.sum_range_succ]
  rw [hd]
  funext u
  simp only [H, Function.update_apply]
  split_ifs <;> simp_all

/-! ### The rows -/

theorem run_rowBody (u : Tape.Store 18) (h13 : u 13 = []) (h15 : u 15 = []) (h16 : u 16 = [])
    (hP : u 11 = Component.bitsBE (u 6).length 0) (hS : u 12 = Component.bitsBE (u 6).length 0)
    (hA : (u 10).length = (u 6).length) (h5 : (u 6).length ≤ (u 5).length)
    (h4 : (u 4).length = (u 7).length * (u 6).length)
    (h9 : (u 7).length * (u 6).length ≤ (u 9).length) :
    run rowBody u = Function.update (Function.update (Function.update u
      5 ((u 5).drop (u 6).length ++ u 10))
      10 (Component.bitsBE (u 6).length ((bitsVal ((u 5).take (u 6).length) +
        dot (u 6).length (u 4) (u 9) (u 7).length) % 2 ^ (u 6).length)))
      9 (rot ((u 7).length * (u 6).length) (u 9)) := by
  simp only [rowBody, run_seq]
  rw [run_swapB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    u h16 h13 hA h5]
  rw [run_cols _ (by simp [h15]) (by simp [h16]) (by simp [hP]) (by simp [hS])
    (by simp; omega) (by simp [h4]) (by simp [h9])]
  simp only [Function.update_apply, Fin.reduceEq, ite_false, ite_true]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- The register after row `i`: `c 0` is the initial register, `c (i + 1)` the result of row
`i`. -/
def cw (s : Tape.Store 18) : ℕ → List Bool
  | 0 => s 10
  | i + 1 => Component.bitsBE (s 6).length ((bitsVal (((s 5).drop (i * (s 6).length)).take (s 6).length) +
      dot (s 6).length (s 4) (rot (i * ((s 7).length * (s 6).length)) (s 9)) (s 7).length) %
        2 ^ (s 6).length)

theorem length_cw (s : Tape.Store 18) (hA : (s 10).length = (s 6).length) :
    ∀ i, (cw s i).length = (s 6).length
  | 0 => hA
  | i + 1 => by simp [cw]

/-- The queue `e` before row `i`. -/
def eRow (s : Tape.Store 18) (i : ℕ) : List Bool :=
  (s 5).drop (i * (s 6).length) ++ (List.range i).flatMap (cw s)

theorem run_rowLoop (s : Tape.Store 18) (h13 : s 13 = []) (h14 : s 14 = []) (h15 : s 15 = [])
    (h16 : s 16 = []) (hP : s 11 = Component.bitsBE (s 6).length 0)
    (hS : s 12 = Component.bitsBE (s 6).length 0) (hA : (s 10).length = (s 6).length)
    (h5 : (s 5).length = (s 8).length * (s 6).length)
    (h4 : (s 4).length = (s 7).length * (s 6).length)
    (h9 : (s 9).length = (s 8).length * ((s 7).length * (s 6).length)) :
    run (cloop 14 8 rowBody) s = Function.update (Function.update (Function.update s
      5 (eRow s (s 8).length)) 10 (cw s (s 8).length))
      9 (rot ((s 8).length * ((s 7).length * (s 6).length)) (s 9)) := by
  set w := (s 6).length with hw
  set n := (s 7).length with hn
  set m := (s 8).length with hm
  let G : ℕ → Tape.Store 18 := fun i => Function.update (Function.update (Function.update s
    5 (eRow s i)) 10 (cw s i)) 9 (rot (i * (n * w)) (s 9))
  change _ = G m
  refine run_cloop 14 8 _ G s ?_ (by simp [G, h14]) fun i hi v => ?_
  · have e : eRow s 0 = s 5 := by simp [eRow]
    simp [G, e, cw, rot_zero]
  have hi' : (i + 1) * (n * w) ≤ m * (n * w) := Nat.mul_le_mul_right _ (by omega)
  have hiw : (i + 1) * w ≤ m * w := Nat.mul_le_mul_right _ (by omega)
  have hnw : n * w ≤ m * (n * w) := Nat.le_mul_of_pos_left _ (by omega)
  have hin9 : i * (n * w) ≤ (s 9).length := by
    rw [h9]; exact Nat.mul_le_mul_right _ (by omega)
  have le5 : ((s 5).drop (i * w)).length = m * w - i * w := by simp [h5]
  have lE : w ≤ (eRow s i).length := by
    simp only [eRow, List.length_append, le5, ← hw]
    have : i * w + w = (i + 1) * w := by ring
    omega
  rw [run_rowBody _ (by simp [G, h13]) (by simp [G, h15]) (by simp [G, h16]) (by simp [G, hP, ← hw])
    (by simp [G, hS, ← hw]) (by simp [G, length_cw s hA]) (by simpa [G] using lE) (by simp [G, h4, ← hn, ← hw])
    (by simp [G, length_rot _ _ hin9, ← hn, ← hw]; omega)]
  have e6 : (Function.update (G i) 14 v) 6 = s 6 := by simp [G]
  have e7 : (Function.update (G i) 14 v) 7 = s 7 := by simp [G]
  have e4 : (Function.update (G i) 14 v) 4 = s 4 := by simp [G]
  have e5 : (Function.update (G i) 14 v) 5 = eRow s i := by simp [G]
  have e10 : (Function.update (G i) 14 v) 10 = cw s i := by simp [G]
  have e9 : (Function.update (G i) 14 v) 9 = rot (i * (n * w)) (s 9) := by simp [G]
  rw [e6, e7, e4, e5, e10, e9, ← hw, ← hn, rot_rot (by rw [h9]; ring_nf; ring_nf at hi'; omega)]
  have hw5 : w ≤ ((s 5).drop (i * w)).length := by
    rw [le5]; have : i * w + w = (i + 1) * w := by ring
    omega
  have eD : (eRow s i).drop w ++ cw s i = eRow s (i + 1) := by
    simp only [eRow, ← hw, List.drop_append_of_le_length hw5, List.drop_drop, List.range_succ,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, List.append_assoc]
    rw [show i * w + w = (i + 1) * w by ring, Nat.add_comm]
  have eT : (eRow s i).take w = ((s 5).drop (i * w)).take w := by
    simp only [eRow, ← hw, List.take_append_of_le_length hw5]
  have eC : Component.bitsBE w ((bitsVal ((eRow s i).take w) + dot w (s 4) (rot (i * (n * w)) (s 9)) n) %
      2 ^ w) = cw s (i + 1) := by
    rw [eT]; rfl
  rw [eD, eC, show i * (n * w) + n * w = (i + 1) * (n * w) by ring]
  funext t
  simp only [G, Function.update_apply]
  split_ifs <;> simp_all

theorem run_rows (s : Tape.Store 18) (h13 : s 13 = []) (h14 : s 14 = []) (h15 : s 15 = [])
    (h16 : s 16 = []) (hP : s 11 = Component.bitsBE (s 6).length 0)
    (hS : s 12 = Component.bitsBE (s 6).length 0) (hA : (s 10).length = (s 6).length)
    (h5 : (s 5).length = (s 8).length * (s 6).length)
    (h4 : (s 4).length = (s 7).length * (s 6).length)
    (h9 : (s 9).length = (s 8).length * ((s 7).length * (s 6).length)) (hm : 0 < (s 8).length) :
    run rows s = Function.update s 5 ((List.range (s 8).length).flatMap fun i => cw s (i + 1)) := by
  simp only [rows, run_seq]
  rw [run_rowLoop s h13 h14 h15 h16 hP hS hA h5 h4 h9]
  obtain ⟨m', hm'⟩ : ∃ m', (s 8).length = m' + 1 := ⟨_, (Nat.succ_pred_eq_of_pos hm).symm⟩
  have hE : eRow s (s 8).length = s 10 ++ (List.range m').flatMap fun i => cw s (i + 1) := by
    rw [eRow, List.drop_of_length_le (by rw [h5]), List.nil_append, hm', List.range_succ_eq_map,
      List.flatMap_cons, List.flatMap_map]
    rfl
  rw [run_swapB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ (by simp [h16]) (by simp [h13]) (by simp [length_cw s hA]) (by simp [hE]; omega)]
  have e5 : (Function.update (Function.update (Function.update s 5 (eRow s (s 8).length)) 10
      (cw s (s 8).length)) 9 (rot ((s 8).length * ((s 7).length * (s 6).length)) (s 9))) 5 =
      eRow s (s 8).length := by simp
  have e6 : (Function.update (Function.update (Function.update s 5 (eRow s (s 8).length)) 10
      (cw s (s 8).length)) 9 (rot ((s 8).length * ((s 7).length * (s 6).length)) (s 9))) 6 =
      s 6 := by simp
  have e10 : (Function.update (Function.update (Function.update s 5 (eRow s (s 8).length)) 10
      (cw s (s 8).length)) 9 (rot ((s 8).length * ((s 7).length * (s 6).length)) (s 9))) 10 =
      cw s (s 8).length := by simp
  rw [e5, e6, e10, hE, List.drop_left' hA, List.take_left' hA, ← h9, rot_length]
  have eF : ((List.range m').flatMap fun i => cw s (i + 1)) ++ cw s (s 8).length =
      (List.range (s 8).length).flatMap fun i => cw s (i + 1) := by
    rw [hm', List.range_succ, List.flatMap_append]
    simp
  rw [eF]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-! ### The whole program -/

/-- The parameter words and the input words. -/
def inWords (m n w : ℕ) (A S E : List ℕ) : List (List Bool) :=
  [Component.bitsBE (Nat.size m) m, Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size w) w,
    A.flatMap (Component.bitsBE w), S.flatMap (Component.bitsBE w), E.flatMap (Component.bitsBE w)]

theorem inputStore_eq (m n w : ℕ) (A S E : List ℕ) :
    MatVec.inputStore 18 [m, n, w] [A, S, E] = ofList (inWords m n w A S E) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, MatVec, pt, Component.env, Size.eval, List.lookup, inWords]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : MatVec.Admissible ps xs) :
    ∃ m n w A S E, ps = [m, n, w] ∧ xs = [A, S, E] ∧ A.length = m * n ∧ S.length = n ∧
      E.length = m ∧ (∀ x ∈ A, x < 2 ^ w) ∧ (∀ x ∈ S, x < 2 ^ w) ∧ (∀ x ∈ E, x < 2 ^ w) := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [m, n, w], [A, S, E], _, _ =>
    simp only [MatVec, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨hA, hA'⟩, ⟨hS, hS'⟩, ⟨hE, hE'⟩⟩ := hsh
    refine ⟨m, n, w, A, S, E, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp_all [Component.env, Size.eval, List.lookup]

/-- The store after the unary words and the registers. -/
def setupStore (m n w : ℕ) (A S E : List ℕ) : Tape.Store 18 :=
  ofList (inWords m n w A S E ++ [List.replicate w true, List.replicate n true,
    List.replicate m true, A.flatMap (Component.bitsBE w), List.replicate w false,
    List.replicate w false, List.replicate w false])

theorem run_unaries (m n w : ℕ) (A S E : List ℕ) :
    run unaries (ofList (inWords m n w A S E)) = ofList (inWords m n w A S E ++
      [List.replicate w true, List.replicate n true, List.replicate m true]) := by
  simp only [unaries, run_seq]
  rw [run_unaryB (src := 2) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [inWords])
    (by simp [inWords]) (by simp [inWords]) (by simp [inWords])]
  rw [run_unaryB (src := 1) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [inWords])
    (by simp [inWords]) (by simp [inWords]) (by simp [inWords])]
  rw [run_unaryB (src := 0) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [inWords])
    (by simp [inWords]) (by simp [inWords]) (by simp [inWords])]
  funext i
  fin_cases i <;> simp [inWords, bitsVal_bitsBE_size]

theorem run_setup (m n w : ℕ) (A S E : List ℕ) :
    run (.seq unaries regs) (ofList (inWords m n w A S E)) = setupStore m n w A S E := by
  rw [run_seq, run_unaries]
  funext i
  fin_cases i <;> simp [regs, inWords, setupStore, Prim.apply, run_prim]

theorem run_finish (s : Tape.Store 18) : run finish s = ofList [s 5] := by
  funext i
  fin_cases i <;> rfl

theorem map_getD_range (E : List ℕ) : (List.range E.length).map (fun i => E.getD i 0) = E := by
  refine List.ext_getElem (by simp) fun i h1 h2 => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

/-- The value of row `i` from the words on the tapes. -/
theorem row_value {m n w : ℕ} {A S E : List ℕ} (hA : A.length = m * n) (hS : S.length = n)
    (hE : E.length = m) (hA' : ∀ x ∈ A, x < 2 ^ w) (hS' : ∀ x ∈ S, x < 2 ^ w)
    (hE' : ∀ x ∈ E, x < 2 ^ w) {i : ℕ} (hi : i < m) :
    (bitsVal (((E.flatMap (Component.bitsBE w)).drop (i * w)).take w) + dot w (S.flatMap (Component.bitsBE w))
      (rot (i * (n * w)) (A.flatMap (Component.bitsBE w))) n) % 2 ^ w =
    (E.getD i 0 + sumRange n fun j => A.getD (i * n + j) 0 * S.getD j 0) % 2 ^ w := by
  rw [chunk_flatMap E hE' i (by omega), sumRange_eq, dot]
  congr 2
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' := Finset.mem_range.mp hj
  have h1 : i * n + j + 1 ≤ m * n := by nlinarith
  have h2 : i * (n * w) + j * w + w ≤ (A.flatMap (Component.bitsBE w)).length := by
    rw [length_flatMap_bitsBE, hA]
    have := Nat.mul_le_mul_right w h1
    nlinarith
  rw [take_drop_rot h2, show i * (n * w) + j * w = (i * n + j) * w by ring,
    chunk_flatMap S hS' j (by omega), chunk_flatMap A hA' _ (by omega), Nat.mul_comm]

theorem outputStore_eq (m n w : ℕ) (b : List ℕ) :
    MatVec.outputStore0 18 [m, n, w] [b] = ofList [b.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, MatVec, pt, Component.env, Size.eval, List.lookup]

theorem run_prog {ps : List ℕ} {xs : List (List ℕ)} (h : MatVec.Admissible ps xs) :
    run prog (MatVec.inputStore 18 ps xs) = MatVec.outputStore0 18 ps (MatVec.meaning ps xs []) := by
  obtain ⟨m, n, w, A, S, E, rfl, rfl, hA, hS, hE, hA', hS', hE'⟩ := admissible h
  have e : MatVec.meaning [m, n, w] [A, S, E] [] = [(List.range m).map fun i =>
      (E.getD i 0 + sumRange n fun j => A.getD (i * n + j) 0 * S.getD j 0) % 2 ^ w] := rfl
  rw [inputStore_eq, e, outputStore_eq, prog, run_seq, run_finish, run_ifBlank]
  congr 2
  split_ifs with hb
  · -- blank `A`: the output is `e`
    have hb' : A.flatMap (Component.bitsBE w) = [] := by simpa [inWords] using hb
    have h0 : m * n * w = 0 := by
      have := congrArg List.length hb'
      rwa [length_flatMap_bitsBE, hA, List.length_nil] at this
    have hv : ∀ i ∈ List.range m, (E.getD i 0 + sumRange n fun j => A.getD (i * n + j) 0 *
        S.getD j 0) % 2 ^ w = E.getD i 0 := by
      intro i hi
      have hi' := List.mem_range.mp hi
      have hEi : E.getD i 0 < 2 ^ w := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
        exact hE' _ (List.getElem_mem _)
      rcases Nat.mul_eq_zero.mp h0 with h0 | h0
      · rcases Nat.mul_eq_zero.mp h0 with h0 | h0
        · omega
        · subst h0
          simp only [sumRange, List.range_zero, List.map_nil, List.sum_nil, Nat.add_zero]
          exact Nat.mod_eq_of_lt hEi
      · subst h0
        simp only [pow_zero, Nat.lt_one_iff] at hEi
        rw [pow_zero, Nat.mod_one, hEi]
    rw [List.map_congr_left hv, ← hE, map_getD_range]
    simp [inWords, run_nop]
  · -- nonblank `A`
    have hb' : A.flatMap (Component.bitsBE w) ≠ [] := by simpa [inWords] using hb
    have hpos : 0 < m * n * w := by
      rcases Nat.eq_zero_or_pos (m * n * w) with h0 | h0
      · exact absurd (List.eq_nil_of_length_eq_zero (by rw [length_flatMap_bitsBE, hA, h0])) hb'
      · exact h0
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => by simp [h] at hpos
    have hrun : run main (ofList (inWords m n w A S E)) =
        run rows (setupStore m n w A S E) := by
      rw [← run_setup]; rfl
    rw [hrun, run_rows _ (by simp [setupStore, inWords]) (by simp [setupStore, inWords])
      (by simp [setupStore, inWords]) (by simp [setupStore, inWords])
      (by simp [setupStore, inWords, bitsBE_zero]) (by simp [setupStore, inWords, bitsBE_zero])
      (by simp [setupStore, inWords]) (by simp [setupStore, inWords, hE])
      (by simp [setupStore, inWords, hS])
      (by simp [setupStore, inWords, hA]; ring)
      (by simp [setupStore, inWords, hm])]
    have h8 : (setupStore m n w A S E 8).length = m := by simp [setupStore, inWords]
    simp only [Function.update_self, List.flatMap_map, h8]
    refine List.flatMap_congr fun i hi => ?_
    have hi' := List.mem_range.mp hi
    have e4 : setupStore m n w A S E 4 = S.flatMap (Component.bitsBE w) := rfl
    have e5 : setupStore m n w A S E 5 = E.flatMap (Component.bitsBE w) := rfl
    have e6 : (setupStore m n w A S E 6).length = w := by simp [setupStore, inWords]
    have e7 : (setupStore m n w A S E 7).length = n := by simp [setupStore, inWords]
    have e9 : setupStore m n w A S E 9 = A.flatMap (Component.bitsBE w) := rfl
    simp only [cw, e4, e5, e6, e7, e9]
    rw [row_value hA hS hE hA' hS' hE' hi']

/-! ### Well-formedness and public tapes -/

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

/-- The public tapes: the parameters and the scratch copy of a parameter. -/
def pub : Finset (Fin 18) := {0, 1, 2, 17}

/-- Prove `Obl p` for a program whose bit branches choose between equal skeletons. -/
macro "obl_tac" : tactic => `(tactic| (repeat' first
  | exact Obl.prim _
  | refine Obl.seq ?_ ?_
  | refine Obl.loop _ ?_
  | refine Obl.ifBlank _ ?_ ?_
  | refine Obl.ifBit _ ?_ ?_ rfl))

theorem obl_rows : Obl rows := by
  unfold rows rowBody colBody swapB swapStep loadB loadStep hornerB hornerStep cloop push takeHead
  obl_tac

theorem obp_main : ObP pub main := by
  refine .seq (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
      (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)))) (.seq ?_ ?_)
  · unfold regs setZero
    obp_tac
  · refine ObP.of_obl obl_rows rfl fun t ht => ?_
    simp only [pub, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl

theorem obp_first : ObP pub (.ifBlank 3 (nop 0) main) :=
  .ifBlank _ (.prim' (by decide)) obp_main

theorem obl_finish : Obl finish := obl_of_noBitB rfl

theorem implements :
    (toComponent (progM (relay MatVec prog))).Implements MatVec
      fun ps => exactTime (relay MatVec prog) (canon MatVec 18 ps) :=
  implements_prog_seq MatVec _ _ wf coinFree (P := pub)
    (fun i hi => by
      simp only [pub, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, MatVec])
    obp_first obl_finish (fun _ => rfl) (by decide) fun _ _ h => run_prog h

/-! ### Counting the steps of the rows -/

/-- The sweeps of one column. -/
def cCol (M w : ℕ) : ℕ :=
  (2 * M + 4 + w * (2 * M + 4 + (4 * M + 8))) + (2 * M + 4 + w * (2 * M + 4 + (6 * M + 11))) +
    3 * (2 * M + 3)

/-- The sweeps of one swap. -/
def cSwap (M w : ℕ) : ℕ := 2 * M + 4 + w * (2 * M + 4 + (10 * M + 17))

/-- The sweeps of one row. -/
def cRow (M n w : ℕ) : ℕ := cSwap M w + (2 * M + 4 + n * (2 * M + 4 + cCol M w))

/-- The sweeps of the rows. -/
def cRows (M m n w : ℕ) : ℕ := (2 * M + 4 + m * (2 * M + 4 + cRow M n w)) + cSwap M w

theorem cnt_colBody (M : ℕ) (t : Tape.Store 18) (hw : 0 < (t 6).length) :
    cnt M colBody t = cCol M (t 6).length := by
  have e : cnt M colBody t = cnt M (loadB 16 6 12 4) t + (cnt M (hornerB 16 6 11 12 9)
      (run (loadB 16 6 12 4) t) + ((2 * M + 3) + ((2 * M + 3) + (2 * M + 3)))) := rfl
  have p6 : run (loadB 16 6 12 4) t 6 = t 6 :=
    run_eq_of_preserves (loadB 16 6 12 4) rfl (preserves_of_preservesB rfl) t
  unfold loadB hornerB at *
  rw [e, cnt_cloop_const _ _ _ _ _ (cnt_loadStep M 12 4) t hw,
    cnt_cloop_const _ _ _ _ _ (cnt_hornerStep M 11 12 9) _ (by rw [p6]; exact hw), p6, cCol]
  ring

theorem cnt_rowBody (M : ℕ) (t : Tape.Store 18) (hw : 0 < (t 6).length)
    (hn : 0 < (t 7).length) : cnt M rowBody t = cRow M (t 7).length (t 6).length := by
  have e : cnt M rowBody t = cnt M (swapB 16 6 5 10 13) t +
      cnt M (cloop 15 7 colBody) (run (swapB 16 6 5 10 13) t) := rfl
  have p6 : run (swapB 16 6 5 10 13) t 6 = t 6 :=
    run_eq_of_preserves (swapB 16 6 5 10 13) rfl (preserves_of_preservesB rfl) t
  have p7 : run (swapB 16 6 5 10 13) t 7 = t 7 :=
    run_eq_of_preserves (swapB 16 6 5 10 13) rfl (preserves_of_preservesB rfl) t
  unfold swapB at *
  rw [e, cnt_cloop_const _ _ _ _ _ (cnt_swapStep M 5 10 13) t hw]
  rw [cnt_cloop_pos M 15 7 colBody (fun u => u 6 = t 6) (cCol M (t 6).length)
    (fun u hu => by
      rw [roundStep, run_eq_of_preserves colBody rfl (preserves_of_preservesB (i := 6) rfl)]
      simp [Tape.tailAt, hu])
    (fun u hu => by
      rw [cnt_colBody M _ (by simp [Tape.tailAt, hu, hw])]
      simp [Tape.tailAt, hu])
    _ (by simp [p6]) (by rw [p7]; exact hn), p7, cRow, cSwap]

theorem cnt_rows (M : ℕ) (t : Tape.Store 18) (hw : 0 < (t 6).length)
    (hn : 0 < (t 7).length) (hm : 0 < (t 8).length) :
    cnt M rows t = cRows M (t 8).length (t 7).length (t 6).length := by
  have e : cnt M rows t = cnt M (cloop 14 8 rowBody) t +
      cnt M (swapB 16 6 5 10 13) (run (cloop 14 8 rowBody) t) := rfl
  have p6 : run (cloop 14 8 rowBody) t 6 = t 6 :=
    run_eq_of_preserves (cloop 14 8 rowBody) rfl (preserves_of_preservesB rfl) t
  unfold swapB at *
  rw [e, cnt_cloop_const _ _ _ _ _ (cnt_swapStep M 5 10 13) _ (by rw [p6]; exact hw), p6]
  rw [cnt_cloop_pos M 14 8 rowBody (fun u => u 6 = t 6 ∧ u 7 = t 7)
    (cRow M (t 7).length (t 6).length)
    (fun u hu => by
      rw [roundStep, run_eq_of_preserves rowBody rfl (preserves_of_preservesB (i := 6) rfl),
        run_eq_of_preserves rowBody rfl (preserves_of_preservesB (i := 7) rfl)]
      simp [Tape.tailAt, hu])
    (fun u hu => by
      rw [cnt_rowBody M _ (by simp [Tape.tailAt, hu, hw]) (by simp [Tape.tailAt, hu, hn])]
      simp [Tape.tailAt, hu])
    _ (by simp) hm, cRows, cSwap]

/-! ### Running time -/

theorem cnt_finish (M : ℕ) (t : Tape.Store 18) : cnt M finish t = 18 * (2 * M + 3) := by
  simp [finish, seqs, List.range_succ, cnt, Prim.pad]
  ring

theorem exactTime_finish_le {M : ℕ} (t : Tape.Store 18) (ht : maxLen t ≤ M) :
    exactTime finish t ≤ 18 * (2 * M + 3) :=
  (exactTime_le_cnt finish t (maxLe_of_noGrow finish rfl t ht)).trans (cnt_finish M t).le

theorem canon_eq (m n w : ℕ) : canon MatVec 18 [m, n, w] = ofList (inWords m n w
    (List.replicate (m * n) 0) (List.replicate n 0) (List.replicate m 0)) := by
  rw [canon, ← inputStore_eq]
  rfl

theorem maxLen_inWords_le {m n w : ℕ} {A S E : List ℕ} {L : ℕ} (h0 : Nat.size m ≤ L)
    (h1 : Nat.size n ≤ L) (h2 : Nat.size w ≤ L) (h3 : A.length * w ≤ L) (h4 : S.length * w ≤ L)
    (h5 : E.length * w ≤ L) : maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ≤ L := by
  refine maxLen_ofList_le fun x hx => ?_
  simp only [inWords, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [*]

theorem le_maxLen_inWords (m n w : ℕ) (A S E : List ℕ) :
    Nat.size m ≤ maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ∧
    Nat.size n ≤ maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ∧
    Nat.size w ≤ maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ∧
    A.length * w ≤ maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ∧
    S.length * w ≤ maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ∧
    E.length * w ≤ maxLen (ofList (inWords m n w A S E) : Tape.Store 18) := by
  have h0 := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) 0
  have h1 := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) 1
  have h2 := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) 2
  have h3 := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) 3
  have h4 := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) 4
  have h5 := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) 5
  simp only [ofList_apply, inWords, Fin.isValue] at h0 h1 h2 h3 h4 h5
  simp at h0 h1 h2 h3 h4 h5
  exact ⟨h0, h1, h2, h3, h4, h5⟩

/-- The stores of the unary words. -/
def uStore (m n w : ℕ) (A S E : List ℕ) (us : List (List Bool)) : Tape.Store 18 :=
  ofList (inWords m n w A S E ++ us)

theorem run_u2 (m n w : ℕ) (A S E : List ℕ) :
    run (unaryB 2 17 14 6 15) (uStore m n w A S E []) =
      uStore m n w A S E [List.replicate w true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])]
  funext i
  fin_cases i <;> simp [uStore, inWords, bitsVal_bitsBE_size]

theorem run_u1 (m n w : ℕ) (A S E : List ℕ) :
    run (unaryB 1 17 14 7 15) (uStore m n w A S E [List.replicate w true]) =
      uStore m n w A S E [List.replicate w true, List.replicate n true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])]
  funext i
  fin_cases i <;> simp [uStore, inWords, bitsVal_bitsBE_size]

theorem run_u0 (m n w : ℕ) (A S E : List ℕ) :
    run (unaryB 0 17 14 8 15) (uStore m n w A S E [List.replicate w true, List.replicate n true]) =
      uStore m n w A S E [List.replicate w true, List.replicate n true, List.replicate m true] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])]
  funext i
  fin_cases i <;> simp [uStore, inWords, bitsVal_bitsBE_size]

theorem maxLen_uStore {m n w : ℕ} {A S E : List ℕ} {us : List (List Bool)} {M : ℕ}
    (hM : maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ≤ M)
    (hus : ∀ u ∈ us, u.length ≤ M) : maxLen (uStore m n w A S E us) ≤ M := by
  refine maxLen_ofList_le fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
    have := length_le_maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ⟨i, by
      simp [inWords] at hi; omega⟩
    simp only [ofList_apply, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] at this
    omega
  · exact hus x hx

theorem uStore_nil (m n w : ℕ) (A S E : List ℕ) :
    uStore m n w A S E [] = ofList (inWords m n w A S E) := by simp [uStore]

theorem maxLe_unaries (m n w : ℕ) (A S E : List ℕ) {M : ℕ}
    (hM : maxLen (ofList (inWords m n w A S E) : Tape.Store 18) ≤ M) (hm : m ≤ M) (hn : n ≤ M)
    (hw : w ≤ M) : MaxLe M unaries (ofList (inWords m n w A S E)) := by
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
  exact maxLe_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ (by simp [uStore, inWords])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (maxLen_uStore hM (by simp [hw, hn])) (by simpa [uStore, inWords, bitsVal_bitsBE_size])

theorem cnt_unaries_le (m n w : ℕ) (A S E : List ℕ) (M : ℕ) :
    cnt M unaries (ofList (inWords m n w A S E)) ≤
      20 * (Nat.size w + w + 1) * (M + 1) + 20 * (Nat.size n + n + 1) * (M + 1) +
        20 * (Nat.size m + m + 1) * (M + 1) := by
  rw [← uStore_nil]
  have e : cnt M unaries (uStore m n w A S E []) =
      cnt M (unaryB 2 17 14 6 15) (uStore m n w A S E []) +
      (cnt M (unaryB 1 17 14 7 15) (run (unaryB 2 17 14 6 15) (uStore m n w A S E [])) +
      cnt M (unaryB 0 17 14 8 15) (run (unaryB 1 17 14 7 15)
        (run (unaryB 2 17 14 6 15) (uStore m n w A S E [])))) := rfl
  rw [run_u2, run_u1] at e
  have h2 := cnt_unaryB_le (src := 2) (rem := 17) (cnt := 14) (dst := 6) (tmp := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (uStore m n w A S E [])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (by simp [uStore, inWords]) M
  have h1 := cnt_unaryB_le (src := 1) (rem := 17) (cnt := 14) (dst := 7) (tmp := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (uStore m n w A S E [List.replicate w true])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (by simp [uStore, inWords]) M
  have h0 := cnt_unaryB_le (src := 0) (rem := 17) (cnt := 14) (dst := 8) (tmp := 15)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (uStore m n w A S E [List.replicate w true, List.replicate n true])
    (by simp [uStore, inWords]) (by simp [uStore, inWords]) (by simp [uStore, inWords])
    (by simp [uStore, inWords]) M
  have p0 : ∀ us, uStore m n w A S E us 0 = Component.bitsBE (Nat.size m) m := fun _ => rfl
  have p1 : ∀ us, uStore m n w A S E us 1 = Component.bitsBE (Nat.size n) n := fun _ => rfl
  have p2 : ∀ us, uStore m n w A S E us 2 = Component.bitsBE (Nat.size w) w := fun _ => rfl
  rw [p0, Component.length_bitsBE, bitsVal_bitsBE_size] at h0
  rw [p1, Component.length_bitsBE, bitsVal_bitsBE_size] at h1
  rw [p2, Component.length_bitsBE, bitsVal_bitsBE_size] at h2
  rw [e]
  omega

theorem cRows_ge {M m n w : ℕ} : m * (n * (w * M)) ≤ cRows M m n w := by
  have h1 : w * M ≤ cCol M w := by unfold cCol; nlinarith
  have h2 : n * (w * M) ≤ cRow M n w := by
    unfold cRow; have := Nat.mul_le_mul_left n h1; nlinarith
  unfold cRows; have := Nat.mul_le_mul_left m h2; nlinarith

theorem cRows_le {M m n w : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) (hw : 1 ≤ w) :
    cRows M m n w ≤ 110 * (m * (n * (w * (M + 1)))) := by
  have h1 : cCol M w ≤ 44 * (w * (M + 1)) := by unfold cCol; nlinarith
  have hs : cSwap M w ≤ 25 * (w * (M + 1)) := by unfold cSwap; nlinarith
  have h2 : cRow M n w ≤ 77 * (n * (w * (M + 1))) := by
    unfold cRow
    have := Nat.mul_le_mul_left n h1
    have : w * (M + 1) ≤ n * (w * (M + 1)) := Nat.le_mul_of_pos_left _ hn
    have : M + 1 ≤ w * (M + 1) := Nat.le_mul_of_pos_left _ hw
    nlinarith
  unfold cRows
  have := Nat.mul_le_mul_left m h2
  have : n * (w * (M + 1)) ≤ m * (n * (w * (M + 1))) := Nat.le_mul_of_pos_left _ hm
  have : w * (M + 1) ≤ n * (w * (M + 1)) := Nat.le_mul_of_pos_left _ hn
  have : M + 1 ≤ w * (M + 1) := Nat.le_mul_of_pos_left _ hw
  nlinarith

theorem cnt_regs (M : ℕ) (t : Tape.Store 18) : cnt M regs t = 7 * (2 * M + 3) := by
  simp [regs, setZero, cnt, Prim.pad]
  ring

/-- The zero inputs. -/
def zStore (m n w : ℕ) : Tape.Store 18 :=
  ofList (inWords m n w (List.replicate (m * n) 0) (List.replicate n 0) (List.replicate m 0))

theorem steps_main {m n w : ℕ} (hpos : 0 < m * n * w) :
    (m * n * w) * (m * n * w) ≤ exactTime prog (canon MatVec 18 [m, n, w]) ∧
      exactTime prog (canon MatVec 18 [m, n, w]) ≤ 1000 * ((m * n * w) * (m * n * w)) := by
  set X := m * n * w with hX
  have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
  have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
  have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => by simp [h, hX] at hpos
  have hmX : m ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hnX : n ≤ X := by
    rw [hX, Nat.mul_comm m, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right _ (by positivity)
  have hwX : w ≤ X := by rw [hX]; exact Nat.le_mul_of_pos_left _ (by positivity)
  have hnwX : n * w ≤ X := by rw [hX, Nat.mul_assoc]; exact Nat.le_mul_of_pos_left _ hm
  have hmwX : m * w ≤ X := by
    rw [hX, Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ hn
  have sm := size_le_self m; have sn := size_le_self n; have sw := size_le_self w
  rw [canon_eq]
  set Z := (ofList (inWords m n w (List.replicate (m * n) 0) (List.replicate n 0)
    (List.replicate m 0)) : Tape.Store 18) with hZ
  have hZ3 : Z 3 ≠ [] := by
    intro h
    have := congrArg List.length h
    simp [hZ, inWords] at this
    omega
  have hZL : maxLen Z ≤ X := maxLen_inWords_le (by omega) (by omega) (by omega)
    (by simp; rw [← hX]) (by simp; omega) (by simp; omega)
  -- the stages
  have hU : run unaries Z = uStore m n w (List.replicate (m * n) 0) (List.replicate n 0)
      (List.replicate m 0) [List.replicate w true, List.replicate n true, List.replicate m true] :=
    run_unaries _ _ _ _ _ _
  have hS1 : run regs (run unaries Z) = setupStore m n w (List.replicate (m * n) 0)
      (List.replicate n 0) (List.replicate m 0) := run_setup _ _ _ _ _ _
  set s1 := setupStore m n w (List.replicate (m * n) 0) (List.replicate n 0)
    (List.replicate m 0) with hs1
  have hUL : maxLen (run unaries Z) ≤ X := by
    rw [hU]; exact maxLen_uStore hZL (by simp [hmX, hnX, hwX])
  have hs1L : maxLen s1 ≤ X := by
    refine maxLen_ofList_le fun x hx => ?_
    simp only [inWords, List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
      or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp <;> omega
  have hs13 : (s1 3).length = X := by simp [hs1, setupStore, inWords, hX]
  have h6 : (s1 6).length = w := by simp [hs1, setupStore, inWords]
  have h7 : (s1 7).length = n := by simp [hs1, setupStore, inWords]
  have h8 : (s1 8).length = m := by simp [hs1, setupStore, inWords]
  have hrows : exactTime rows s1 = cRows X m n w := by
    refine le_antisymm ?_ ?_
    · refine (exactTime_le_cnt rows s1 (maxLe_of_noGrow rows rfl s1 hs1L)).trans ?_
      rw [cnt_rows X s1 (by omega) (by omega) (by omega), h6, h7, h8]
    · have hg := cnt_le_exactTime rows s1
        (maxGe_of_preserves (c := 3) rows rfl (preserves_of_preservesB rfl) s1)
      rw [hs13, cnt_rows X s1 (by omega) (by omega) (by omega), h6, h7, h8] at hg
      exact hg
  have hmain : exactTime main Z = exactTime unaries Z + (exactTime regs (run unaries Z) +
      exactTime rows s1) := by rw [← hS1]; rfl
  have hun : exactTime unaries Z ≤ 20 * (Nat.size w + w + 1) * (X + 1) +
      20 * (Nat.size n + n + 1) * (X + 1) + 20 * (Nat.size m + m + 1) * (X + 1) :=
    (exactTime_le_cnt _ _ (maxLe_unaries _ _ _ _ _ _ hZL hmX hnX hwX)).trans
      (cnt_unaries_le _ _ _ _ _ _ X)
  have hrg : exactTime regs (run unaries Z) ≤ 7 * (2 * X + 3) :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow regs rfl _ hUL)).trans (cnt_regs X _).le
  have hfin : exactTime finish (run main Z) ≤ 18 * (2 * X + 3) := by
    refine exactTime_finish_le _ ?_
    have : run main Z = run rows s1 := by rw [← hS1]; rfl
    rw [this]
    exact (maxLen_run_noGrow (p := rows) rfl s1).trans hs1L
  have e : exactTime prog Z = 1 + exactTime main Z + exactTime finish (run main Z) := by
    rw [prog, exactTime_seq, exactTime_ifBlank, ite_eq_right_of_eq_false _ _ (eq_false hZ3), run_ifBlank,
      ite_eq_right_of_eq_false _ _ (eq_false hZ3)]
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
    have a3 := b (Nat.size m + m + 1) (by omega)
    have a4 : X ≤ X * X := Nat.le_mul_of_pos_left _ hX1
    simp only [Nat.mul_assoc] at hun
    omega

theorem steps_blank {m n w : ℕ} (h0 : m * n * w = 0) :
    2 * maxLen (zStore m n w) + 4 ≤ exactTime prog (canon MatVec 18 [m, n, w]) ∧
      exactTime prog (canon MatVec 18 [m, n, w]) ≤ 38 * maxLen (zStore m n w) + 58 := by
  rw [canon_eq]
  have hZ3 : zStore m n w 3 = [] := by
    apply List.eq_nil_of_length_eq_zero
    simp [zStore, inWords, h0]
  have e : exactTime prog (zStore m n w) = 1 + (2 * (maxLen (zStore m n w) + 0) + 3) +
      exactTime finish (zStore m n w) := by
    rw [prog, exactTime_seq, exactTime_ifBlank, ite_eq_left_of_eq_true _ _ (eq_true hZ3), run_ifBlank,
      ite_eq_left_of_eq_true _ _ (eq_true hZ3), nop,
      exactTime_prim, run_prim]
    simp [Prim.apply, Prim.pad]
  have hf := exactTime_finish_le (zStore m n w) le_rfl
  change 2 * maxLen (zStore m n w) + 4 ≤ exactTime prog (zStore m n w) ∧
    exactTime prog (zStore m n w) ≤ 38 * maxLen (zStore m n w) + 58
  rw [e]
  constructor <;> omega

end MatVecTM

/-- **`MatVec` on column primitives**: `Θ((m n w)²)` steps, and `Θ(n w + m w + log m + log n +
log w)` steps when `m n w = 0`. -/
def MatVec.tm : Circuit.Impl MatVec :=
  progImpl MatVec MatVec.shaped MatVecTM.prog
    (.add (.mul (.mul (.mul "m" "n") "w") (.mul (.mul "m" "n") "w"))
    (.add (.mul "n" "w") (.add (.mul "m" "w") (.add (.clog2 "m") (.add (.clog2 "n") (.clog2 "w"))))))
    MatVecTM.implements (by decide)
    ⟨1000, by norm_num, fun ps hps => by
    match ps, hps with
    | [m, n, w], _ =>
      have e1 : MatVec.env [m, n, w] "m" = m := rfl
      have e2 : MatVec.env [m, n, w] "n" = n := rfl
      have e3 : MatVec.env [m, n, w] "w" = w := rfl
      simp only [Size.eval, e1, e2, e3]
      have c1 := clog_le_size m; have c2 := clog_le_size n; have c3 := clog_le_size w
      have d1 := size_le_clog m; have d2 := size_le_clog n; have d3 := size_le_clog w
      rcases Nat.eq_zero_or_pos (m * n * w) with h0 | hpos
      · obtain ⟨hlo, hhi⟩ := MatVecTM.steps_blank h0
        have hL := MatVecTM.maxLen_inWords_le (m := m) (n := n) (w := w)
          (A := List.replicate (m * n) 0) (S := List.replicate n 0) (E := List.replicate m 0)
          (L := Nat.size m + Nat.size n + Nat.size w + n * w + m * w) (by omega) (by omega)
          (by omega) (by simp [h0]) (by simp only [List.length_replicate]; omega)
          (by simp only [List.length_replicate]; omega)
        obtain ⟨g0, g1, g2, -, g4, g5⟩ := MatVecTM.le_maxLen_inWords m n w
          (List.replicate (m * n) 0) (List.replicate n 0) (List.replicate m 0)
        simp only [List.length_replicate] at g4 g5
        change maxLen (MatVecTM.zStore m n w) ≤ _ at hL
        change _ ≤ maxLen (MatVecTM.zStore m n w) at g0 g1 g2 g4 g5
        rw [h0, Nat.zero_mul]
        constructor <;> omega
      · obtain ⟨hlo, hhi⟩ := MatVecTM.steps_main hpos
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
        have hmwX : m * w ≤ X := by
          rw [hX, Nat.mul_right_comm]; exact Nat.le_mul_of_pos_right _ hn
        have sm := size_le_self m; have sn := size_le_self n; have sw := size_le_self w
        have a4 : X ≤ X * X := Nat.le_mul_of_pos_left _ hpos
        constructor <;> omega⟩

end SigabaNeo.Lattices.PKE.Regev
