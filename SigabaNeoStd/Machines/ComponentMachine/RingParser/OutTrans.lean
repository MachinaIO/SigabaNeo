import SigabaNeoStd.Machines.ComponentMachine.RingParser.OutFmt

/-!
# The output phase: the block transpose of the helper rows

The formatted helper rows lie on `Y` (tape `19`) as a list `bs` of `L = 2 K b2` blocks of
`W = N · Kp` bits (`b2 = 2b`): the plain rows `i · b2 + j`, then the key rows `K b2 + i b2 + j`
(`i < K`, `j < b2`). The port wants, for each `j`, the key rows of column `j`, then its plain rows.
`Y` is walked by rotations: `zS bs t r o` is the store with `Y` rotated by `r` blocks and the
word `o` on `O3` (tape `18`).

* `blkB cp`: rotate `Y` by one block, appending the block to `O3` if `cp` (`run_blkB_zS`),
  `N · Kp` bit rounds;
* `row`: copy one block and skip `b2 − 1` blocks; `col`: `K` rows (one column of a region);
* `tpre`: rotate by `K b2` blocks (to the key rows); `tmain`: for each `j`, the key column, the
  plain column, one more block;
* `trans`: `tpre`, `tmain`, clear `Y`.

Every bit of `Y` is rotated `Θ(b2)` times: `Θ(b2 · L · W)` bit rounds.
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace OutTM

/-! ### One block -/

/-- Rotate `Y` by one block of `|1^N| · |1^Kp|` bits, copying the block to `O3` if `cp`. -/
def blkB (cp : Bool) : Prog 27 := cloop 24 9 (cloop 25 11 (if cp then cpB 18 19 else rotB 19))

theorem cpS_U (cp : Bool) (t : Store 27) (j : ℕ) {U : Fin 27} (h18 : U ≠ 18) (h19 : U ≠ 19) :
    cpS cp 18 19 t j U = t U := by
  cases cp <;> simp [cpS, Function.update_of_ne h18, Function.update_of_ne h19]

theorem cpS_step (cp : Bool) (t : Store 27) (m : ℕ) (hm : m + 1 ≤ (t 19).length) :
    run (if cp then cpB 18 19 else rotB 19) (cpS cp 18 19 t m) = cpS cp 18 19 t (m + 1) := by
  cases cp
  · exact run_rotB_step 18 t m hm
  · exact run_cpB_step (by decide) t m hm

theorem run_blk_inner {Kp : ℕ} (cp : Bool) (t : Store 27) (j : ℕ) (ht25 : t 25 = [])
    (hKp : (t 11).length = Kp) (hj : j + Kp ≤ (t 19).length) :
    run (cloop 25 11 (if cp then cpB 18 19 else rotB 19)) (cpS cp 18 19 t j) =
      cpS cp 18 19 t (j + Kp) := by
  have := run_cloop_fam 25 (if cp then cpB 18 19 else rotB 19) (cpS cp 18 19)
    (fun t' => t' 19 = t 19) 1 (t 19).length 11 (fun t m w => cpS_comm (by decide) (by decide) t m w)
    (fun t' w h => by rw [Function.update_of_ne (by decide)]; exact h)
    (fun t' m h hm => cpS_step cp t' m (by rw [h]; exact hm)) t j rfl
    (by rw [cpS_U cp t j (by decide) (by decide), hKp]; simpa using hj)
  rw [this, cpS_U cp t j (by decide) (by decide), hKp, mul_one,
    Function.update_eq_self_iff.mpr ht25.symm]

theorem run_blkB {N Kp : ℕ} (cp : Bool) (t : Store 27) (ht24 : t 24 = []) (ht25 : t 25 = [])
    (hN : (t 9).length = N) (hKp : (t 11).length = Kp) (hY : N * Kp ≤ (t 19).length) :
    run (blkB cp) t = cpS cp 18 19 t (N * Kp) := by
  have := run_cloop_fam 24 (cloop 25 11 (if cp then cpB 18 19 else rotB 19)) (cpS cp 18 19)
    (fun t' => t' 25 = [] ∧ (t' 11).length = Kp ∧ t' 19 = t 19) Kp (t 19).length 9
    (fun t m w => cpS_comm (by decide) (by decide) t m w)
    (fun t' w h => ⟨by rw [Function.update_of_ne (by decide)]; exact h.1,
      by rw [Function.update_of_ne (by decide)]; exact h.2.1,
      by rw [Function.update_of_ne (by decide)]; exact h.2.2⟩)
    (fun t' m h hm => run_blk_inner cp t' m h.1 h.2.1 (by rw [h.2.2]; exact hm)) t 0
    ⟨ht25, hKp, rfl⟩ (by rw [cpS_U cp t 0 (by decide) (by decide), hN]; simpa [mul_comm] using hY)
  rw [cpS_zero] at this
  rw [blkB, this, hN, zero_add,
    Function.update_eq_self_iff.mpr ht24.symm, mul_comm]

/-! ### Blocks -/

theorem length_flatten_const {W : ℕ} : ∀ (l : List (List Bool)), (∀ x ∈ l, x.length = W) →
    l.flatten.length = l.length * W
  | [], _ => by simp
  | x :: l, h => by
    rw [List.flatten_cons, List.length_append, h x (by simp),
      length_flatten_const l (fun y hy => h y (by simp [hy]))]
    simp only [List.length_cons]; ring

theorem flatten_rotate_one {W : ℕ} : ∀ (l : List (List Bool)) (hl : l ≠ []),
    (∀ x ∈ l, x.length = W) → l.flatten.rotate W = (l.rotate 1).flatten ∧
      l.flatten.take W = l.head hl
  | [], hl, _ => absurd rfl hl
  | x :: l, _, h => by
    have hx : x.length = W := h x (by simp)
    rw [List.flatten_cons, List.rotate_eq_drop_append_take (by simp; omega),
      show (x :: l).rotate 1 = l ++ [x] by simp [List.rotate_cons_succ]]
    subst hx
    simp

/-- `Y` rotated by `r` blocks, the word `o` on `O3`. -/
def zS (bs : List (List Bool)) (t : Store 27) (r : ℕ) (o : List Bool) : Store 27 :=
  Function.update (Function.update t 18 o) 19 (bs.rotate r).flatten

theorem zS_comm (bs : List (List Bool)) {C : Fin 27} (h18 : C ≠ 18) (h19 : C ≠ 19) (t : Store 27)
    (r : ℕ) (o w : List Bool) :
    Function.update (zS bs t r o) C w = zS bs (Function.update t C w) r o := by
  simp only [zS]
  upd

theorem zS_U (bs : List (List Bool)) (t : Store 27) (r : ℕ) (o : List Bool) {U : Fin 27}
    (h18 : U ≠ 18) (h19 : U ≠ 19) : zS bs t r o U = t U := by
  simp [zS, Function.update_of_ne h18, Function.update_of_ne h19]

/-- The blocks of `Y`: `L ≥ 1` blocks of `W = N · Kp` bits. -/
def Blocks (N Kp : ℕ) (bs : List (List Bool)) : Prop := bs ≠ [] ∧ ∀ x ∈ bs, x.length = N * Kp

theorem Blocks.rotate {N Kp : ℕ} {bs : List (List Bool)} (h : Blocks N Kp bs) (r : ℕ) :
    Blocks N Kp (bs.rotate r) :=
  ⟨by simpa [← List.length_pos_iff] using List.length_pos_iff.2 h.1,
    fun x hx => h.2 x (List.mem_rotate.1 hx)⟩

theorem length_flatten_rotate {N Kp : ℕ} {bs : List (List Bool)} (h : Blocks N Kp bs) (r : ℕ) :
    (bs.rotate r).flatten.length = bs.flatten.length := by
  rw [length_flatten_const _ (h.rotate r).2, length_flatten_const _ h.2, List.length_rotate]

/-- The invariant of the base stores of the transpose. -/
def TP (N Kp : ℕ) (t : Store 27) : Prop :=
  t 24 = [] ∧ t 25 = [] ∧ (t 9).length = N ∧ (t 11).length = Kp

theorem TP.update {N Kp : ℕ} {t : Store 27} (h : TP N Kp t) {C : Fin 27}
    (hC : C ∉ [24, 25, 9, 11]) (w : List Bool) : TP N Kp (Function.update t C w) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hC
  obtain ⟨h1, h2, h3, h4⟩ := hC
  obtain ⟨g1, g2, g3, g4⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp only [Function.update_of_ne (Ne.symm h1), Function.update_of_ne (Ne.symm h2),
      Function.update_of_ne (Ne.symm h3), Function.update_of_ne (Ne.symm h4), *]

/-- **One block.** -/
theorem run_blkB_zS {N Kp : ℕ} (cp : Bool) (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : TP N Kp t) (r : ℕ) (o : List Bool) :
    run (blkB cp) (zS bs t r o) =
      zS bs t (r + 1) (if cp then o ++ bs.getD (r % bs.length) [] else o) := by
  obtain ⟨g24, g25, g9, g11⟩ := ht
  have hb' := hbs.rotate r
  have hL : 0 < bs.length := List.length_pos_iff.2 hbs.1
  obtain ⟨e1, e2⟩ := flatten_rotate_one (bs.rotate r) hb'.1 hb'.2
  rw [run_blkB (N := N) (Kp := Kp) cp _ (by rw [zS_U bs t r o (by decide) (by decide)]; exact g24)
    (by rw [zS_U bs t r o (by decide) (by decide)]; exact g25)
    (by rw [zS_U bs t r o (by decide) (by decide)]; exact g9)
    (by rw [zS_U bs t r o (by decide) (by decide)]; exact g11)]
  · have ehead : (bs.rotate r).head hb'.1 = bs.getD (r % bs.length) [] := by
      rw [List.head_eq_getElem, List.getElem_rotate, List.getD_eq_getElem _ _ (Nat.mod_lt _ hL)]
      simp
    cases cp <;> simp only [cpS, zS, Function.update_self, Function.update_of_ne
      (show (18 : Fin 27) ≠ 19 by decide), Bool.false_eq_true, ite_false, ite_true, e1, e2,
      List.rotate_rotate, Function.update_idem, ehead]
    all_goals upd
  · simp only [zS, Function.update_self]
    rw [length_flatten_const _ hb'.2, List.length_rotate]
    exact Nat.le_mul_of_pos_left _ hL

/-! ### Rows, columns, the transpose -/

/-- Skip `|1^(2b)| − 1` blocks. -/
def skipR : Prog 27 := .seq (.prim (.copy 26 13)) (.seq (.prim (.tail 26)) (.loop 26 (blkB false)))
/-- Copy one block, skip `b2 − 1`. -/
def row : Prog 27 := .seq (blkB true) skipR
/-- `K` rows: one column of a region. -/
def col : Prog 27 := cloop 23 10 row
/-- Rotate by `K · b2` blocks. -/
def tpre : Prog 27 := cloop 22 10 (cloop 23 13 (blkB false))
/-- For each column `j`: the key column, the plain column, one more block. -/
def tmain : Prog 27 := cloop 22 13 (.seq col (.seq col (blkB false)))
/-- **The transpose**, then `Y` cleared. -/
def trans : Prog 27 := .seq tpre (.seq tmain (.prim (.clear 19)))

/-- The blocks copied by `n` rows from the rotation `r`. -/
def rowsW (bs : List (List Bool)) (b2 r n : ℕ) : List Bool :=
  (List.range n).flatMap fun i => bs.getD ((r + b2 * i) % bs.length) []

/-- The blocks copied by `j` rounds of `tmain` from the rotation `r`. -/
def colsW (bs : List (List Bool)) (K b2 r j : ℕ) : List Bool :=
  (List.range j).flatMap fun j' => rowsW bs b2 (r + j' * (2 * K * b2 + 1)) K ++
    rowsW bs b2 (r + j' * (2 * K * b2 + 1) + K * b2) K

theorem upd_nil {t : Store 27} {C : Fin 27} (h : t C = []) : Function.update t C [] = t := by
  rw [← h]; exact Function.update_eq_self _ _

@[simp] theorem rowsW_zero (bs : List (List Bool)) (b2 r : ℕ) : rowsW bs b2 r 0 = [] := rfl
@[simp] theorem colsW_zero (bs : List (List Bool)) (K b2 r : ℕ) : colsW bs K b2 r 0 = [] := rfl

theorem rowsW_succ (bs : List (List Bool)) (b2 r n : ℕ) :
    rowsW bs b2 r (n + 1) = rowsW bs b2 r n ++ bs.getD ((r + b2 * n) % bs.length) [] := by
  simp [rowsW, List.range_succ, List.flatMap_append]

theorem colsW_succ (bs : List (List Bool)) (K b2 r j : ℕ) :
    colsW bs K b2 r (j + 1) = colsW bs K b2 r j ++ (rowsW bs b2 (r + j * (2 * K * b2 + 1)) K ++
      rowsW bs b2 (r + j * (2 * K * b2 + 1) + K * b2) K) := by
  simp [colsW, List.range_succ, List.flatMap_append]

theorem run_skip_loop {N Kp : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs) (t : Store 27)
    (ht : TP N Kp t) (r : ℕ) (o : List Bool) :
    run (.loop 26 (blkB false)) (zS bs t r o) =
      zS bs (Function.update t 26 []) (r + (t 26).length) o := by
  have := run_loop_fam 26 (blkB false) (fun t m => zS bs t (r + m) o) (TP N Kp) 1 (t 26).length
    (fun t m w => zS_comm bs (by decide) (by decide) t (r + m) o w)
    (fun t w h => h.update (by decide) w)
    (fun t m h _ => by
      rw [run_blkB_zS false bs hbs t h]; simp only [Bool.false_eq_true, ite_false]; rfl) t 0 ht
    (by simp)
  simpa using this

theorem run_skipR {N Kp b2 : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs) (t : Store 27)
    (ht : TP N Kp t) (h26 : t 26 = []) (hb : (t 13).length = b2) (r : ℕ) (o : List Bool) :
    run skipR (zS bs t r o) = zS bs t (r + (b2 - 1)) o := by
  simp only [skipR, run_seq, run_copy, run_tail, Function.update_self]
  rw [zS_U bs t r o (by decide) (by decide), zS_comm bs (by decide) (by decide),
    zS_comm bs (by decide) (by decide), Function.update_idem]
  rw [run_skip_loop bs hbs _ (ht.update (by decide) _)]
  simp only [Function.update_idem, Function.update_self, List.length_tail, hb,
    upd_nil h26]

theorem run_row {N Kp b2 : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs) (t : Store 27)
    (ht : TP N Kp t) (h26 : t 26 = []) (hb : (t 13).length = b2) (hb1 : 1 ≤ b2) (r : ℕ)
    (o : List Bool) :
    run row (zS bs t r o) = zS bs t (r + b2) (o ++ bs.getD (r % bs.length) []) := by
  rw [row, run_seq, run_blkB_zS true bs hbs t ht]
  simp only [↓reduceIte]
  rw [run_skipR bs hbs t ht h26 hb]
  congr 1; omega

/-- The invariant of the base stores of a column. -/
def CP (N Kp b2 : ℕ) (t : Store 27) : Prop := TP N Kp t ∧ t 26 = [] ∧ (t 13).length = b2

theorem CP.update {N Kp b2 : ℕ} {t : Store 27} (h : CP N Kp b2 t) {C : Fin 27}
    (hC : C ∉ [24, 25, 9, 11, 26, 13]) (w : List Bool) : CP N Kp b2 (Function.update t C w) := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hC
  refine ⟨h.1.update (by simp; tauto) w, ?_, ?_⟩
  · rw [Function.update_of_ne (Ne.symm hC.2.2.2.2.1)]; exact h.2.1
  · rw [Function.update_of_ne (Ne.symm hC.2.2.2.2.2)]; exact h.2.2

theorem run_col {N Kp b2 K : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs) (t : Store 27)
    (ht : CP N Kp b2 t) (h23 : t 23 = []) (hK : (t 10).length = K) (hb1 : 1 ≤ b2) (r : ℕ)
    (o : List Bool) :
    run col (zS bs t r o) = zS bs t (r + b2 * K) (o ++ rowsW bs b2 r K) := by
  have := run_cloop_fam 23 row (fun t i => zS bs t (r + b2 * i) (o ++ rowsW bs b2 r i))
    (CP N Kp b2) 1 K 10 (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => h.update (by decide) w)
    (fun t m h _ => by
      rw [run_row bs hbs t h.1 h.2.1 h.2.2 hb1, rowsW_succ, List.append_assoc]
      congr 1; ring) t 0 ht
    (by rw [zS_U bs t _ _ (by decide) (by decide), hK]; simp)
  simp only [mul_zero, add_zero, rowsW_zero, List.append_nil,
    zS_U bs t _ _ (show (10 : Fin 27) ≠ 18 by decide) (by decide), hK, zero_add, mul_one,
    upd_nil h23] at this
  rw [col, this]

theorem run_tpre {N Kp b2 K : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs) (t : Store 27)
    (ht : TP N Kp t) (h22 : t 22 = []) (h23 : t 23 = []) (hK : (t 10).length = K)
    (hb : (t 13).length = b2) (r : ℕ) (o : List Bool) :
    run tpre (zS bs t r o) = zS bs t (r + K * b2) o := by
  have inner : ∀ t m, TP N Kp t ∧ t 23 = [] ∧ (t 13).length = b2 →
      run (cloop 23 13 (blkB false)) (zS bs t (r + m) o) = zS bs t (r + (m + b2)) o := by
    intro t m h
    have := run_cloop_fam 23 (blkB false) (fun t m => zS bs t (r + m) o) (TP N Kp) 1 (m + b2) 13
      (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
      (fun t w h => h.update (by decide) w)
      (fun t m h _ => by
        rw [run_blkB_zS false bs hbs t h]; simp only [Bool.false_eq_true, ite_false]; rfl) t m h.1
      (by rw [zS_U bs t _ _ (by decide) (by decide), h.2.2]; simp)
    rwa [zS_U bs t _ _ (by decide) (by decide), h.2.2, mul_one,
      upd_nil h.2.1] at this
  have := run_cloop_fam 22 (cloop 23 13 (blkB false)) (fun t m => zS bs t (r + m) o)
    (fun t => TP N Kp t ∧ t 23 = [] ∧ (t 13).length = b2) b2 (K * b2) 10
    (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩)
    (fun t m h _ => inner t m h) t 0 ⟨ht, h23, hb⟩
    (by rw [zS_U bs t _ _ (by decide) (by decide), hK]; simp)
  rwa [zS_U bs t _ _ (by decide) (by decide), hK, zero_add, upd_nil h22] at this

theorem run_tmain {N Kp b2 K : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs) (t : Store 27)
    (ht : CP N Kp b2 t) (h22 : t 22 = []) (h23 : t 23 = []) (hK : (t 10).length = K)
    (r : ℕ) (o : List Bool) :
    run tmain (zS bs t r o) =
      zS bs t (r + b2 * (2 * K * b2 + 1)) (o ++ colsW bs K b2 r b2) := by
  have := run_cloop_fam 22 (.seq col (.seq col (blkB false)))
    (fun t j => zS bs t (r + j * (2 * K * b2 + 1)) (o ++ colsW bs K b2 r j))
    (fun t => CP N Kp b2 t ∧ t 23 = [] ∧ (t 10).length = K) 1 b2 13
    (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩)
    (fun t j h hj => by
      rw [run_seq, run_col bs hbs t h.1 h.2.1 h.2.2 (by omega), run_seq,
        run_col bs hbs t h.1 h.2.1 h.2.2 (by omega), run_blkB_zS false bs hbs t h.1.1,
        colsW_succ]
      simp only [List.append_assoc, Bool.false_eq_true, ite_false]
      congr 1
      · ring
      · congr 3; ring_nf) t 0 ⟨ht, h23, hK⟩
    (by rw [zS_U bs t _ _ (by decide) (by decide), ht.2.2]; simp)
  simp only [zero_mul, add_zero, colsW_zero, List.append_nil,
    zS_U bs t _ _ (show (13 : Fin 27) ≠ 18 by decide) (by decide), ht.2.2, zero_add, mul_one,
    upd_nil h22] at this
  rw [tmain, this, mul_comm b2]

/-- The transpose invariant. -/
def XP (N K Kp b2 : ℕ) (t : Store 27) : Prop :=
  CP N Kp b2 t ∧ t 22 = [] ∧ t 23 = [] ∧ (t 10).length = K

/-- **The transpose.** -/
theorem run_trans {N K Kp b2 : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : XP N K Kp b2 t) (o : List Bool) :
    run trans (zS bs t 0 o) =
      Function.update (Function.update t 18 (o ++ colsW bs K b2 (K * b2) b2)) 19 [] := by
  obtain ⟨hc, h22, h23, hK⟩ := ht
  rw [trans, run_seq, run_tpre bs hbs t hc.1 h22 h23 hK hc.2.2, run_seq,
    run_tmain bs hbs t hc h22 h23 hK, run_clear, zS, Function.update_idem, zero_add]

/-- The order of the copied blocks. -/
theorem colsW_eq {K b2 : ℕ} (bs : List (List Bool)) (hL : bs.length = 2 * K * b2) :
    colsW bs K b2 (K * b2) b2 = (List.range b2).flatMap fun j =>
      (List.range K).flatMap (fun i => bs.getD (K * b2 + i * b2 + j) []) ++
        (List.range K).flatMap (fun i => bs.getD (i * b2 + j) []) := by
  unfold colsW rowsW
  refine List.flatMap_congr fun j hj => ?_
  rw [List.mem_range] at hj
  congr 1 <;> refine List.flatMap_congr fun i hi => ?_ <;> rw [List.mem_range] at hi <;>
    congr 1 <;> rw [hL]
  · have h1 : K * b2 + j * (2 * K * b2 + 1) + b2 * i = (K * b2 + i * b2 + j) + j * (2 * K * b2) := by
      ring
    have h2 : K * b2 + i * b2 + j < 2 * K * b2 := by nlinarith
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]
  · have h1 : K * b2 + j * (2 * K * b2 + 1) + K * b2 + b2 * i = (i * b2 + j) + (j + 1) * (2 * K * b2) := by
      ring
    have h2 : i * b2 + j < 2 * K * b2 := by nlinarith
    rw [h1, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h2]

/-! ### Longest words of the transpose -/

theorem lenLe_cpS {M : ℕ} (cp : Bool) (t : Store 27) (j : ℕ) (hL : LenLe M t)
    (hO : (t 18).length + j ≤ M) : LenLe M (cpS cp 18 19 t j) := by
  have hY : ((t 19).rotate j).length ≤ M := by rw [List.length_rotate]; exact hL 19
  cases cp
  · exact hL.update 19 hY
  · exact (hL.update 18 (by simp; omega)).update 19 hY

theorem maxLe_blkB {M N Kp : ℕ} (cp : Bool) (t : Store 27) (ht25 : t 25 = [])
    (hN : (t 9).length = N) (hKp : (t 11).length = Kp) (hY : N * Kp ≤ (t 19).length)
    (hL : LenLe M t) (hY1 : (t 19).length + 1 ≤ M) (hO : (t 18).length + N * Kp ≤ M) :
    MaxLe M (blkB cp) t := by
  have key := maxLe_cloop_fam 24 (cloop 25 11 (if cp then cpB 18 19 else rotB 19)) (cpS cp 18 19)
    (fun t' => t' 25 = [] ∧ (t' 11).length = Kp ∧ t' 19 = t 19) Kp (t 19).length 9 (M := M)
    (fun t m w => cpS_comm (by decide) (by decide) t m w)
    (fun t' w h => ⟨by rw [Function.update_of_ne (by decide)]; exact h.1,
      by rw [Function.update_of_ne (by decide)]; exact h.2.1,
      by rw [Function.update_of_ne (by decide)]; exact h.2.2⟩)
    (fun t' m h hm => run_blk_inner cp t' m h.1 h.2.1 (by rw [h.2.2]; exact hm)) t 0
    ⟨ht25, hKp, rfl⟩
  rw [cpS_zero, hN] at key
  refine key (by simpa [mul_comm] using hY) hL.maxLen fun w j hj hw => ?_
  have hwM : w.length ≤ M := hw.trans (hN ▸ hL 9)
  have hL2 := hL.update 24 hwM
  have h18 : (Function.update t 24 w) 18 = t 18 := Function.update_of_ne (by decide) _ _
  have h19 : (Function.update t 24 w) 19 = t 19 := Function.update_of_ne (by decide) _ _
  have hjK : (j + 1) * Kp ≤ N * Kp := Nat.mul_le_mul_right Kp hj
  refine ⟨(lenLe_cpS cp _ _ hL2 (by rw [h18]; nlinarith)).maxLen, ?_⟩
  have key2 := maxLe_cloop_fam 25 (if cp then cpB 18 19 else rotB 19) (cpS cp 18 19)
    (fun t' => t' 19 = t 19) 1 (t 19).length 11 (M := M)
    (fun t m w => cpS_comm (by decide) (by decide) t m w)
    (fun t' w h => by rw [Function.update_of_ne (by decide)]; exact h)
    (fun t' m h hm => cpS_step cp t' m (by rw [h]; exact hm)) (Function.update t 24 w)
    (0 + j * Kp) h19
  rw [cpS_U cp _ _ (by decide) (by decide), Function.update_of_ne (by decide), hKp] at key2
  refine key2 (by nlinarith) (lenLe_cpS cp _ _ hL2 (by rw [h18]; nlinarith)).maxLen ?_
  intro w' i hi hw'
  have hwM' : w'.length ≤ M := hw'.trans (hKp ▸ hL 11)
  have hL3 := hL2.update 25 hwM'
  have e18 : (Function.update (Function.update t 24 w) 25 w') 18 = t 18 := by simp
  have e19 : (Function.update (Function.update t 24 w) 25 w') 19 = t 19 := by simp
  have hL4 := lenLe_cpS cp _ (0 + j * Kp + i * 1) hL3 (by rw [e18]; nlinarith)
  refine ⟨hL4.maxLen, ?_⟩
  cases cp
  · simp only [Bool.false_eq_true, ite_false]
    refine maxLe_rotB hL4 ?_
    simp [cpS]; omega
  · simp only [ite_true]
    refine maxLe_cpB (by decide) hL4 ?_ ?_
    · simp only [cpS, ite_true, Function.update_of_ne (show (18 : Fin 27) ≠ 19 by decide),
        Function.update_self, List.length_append, e18]
      have := List.length_take_le (0 + j * Kp + i * 1) ((Function.update (Function.update t 24 w)
        25 w') 19)
      nlinarith
    · simp [cpS]; omega

theorem lenLe_zS {M : ℕ} (bs : List (List Bool)) {N Kp : ℕ} (hbs : Blocks N Kp bs)
    (t : Store 27) (r : ℕ) (o : List Bool) (hL : LenLe M t) (hY : bs.flatten.length ≤ M)
    (hO : o.length ≤ M) : LenLe M (zS bs t r o) :=
  (hL.update 18 hO).update 19 (by rw [length_flatten_rotate hbs]; exact hY)

theorem maxLe_blkB_zS {M N Kp : ℕ} (cp : Bool) (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : TP N Kp t) (r : ℕ) (o : List Bool) (hL : LenLe M t)
    (hY : bs.flatten.length + 1 ≤ M) (hO : o.length + N * Kp ≤ M) :
    MaxLe M (blkB cp) (zS bs t r o) := by
  have hL' := lenLe_zS bs hbs t r o hL (by omega) (by omega)
  have hbr := hbs.rotate r
  have e19 : zS bs t r o 19 = (bs.rotate r).flatten := by simp [zS]
  have e18 : zS bs t r o 18 = o := by simp [zS]
  refine maxLe_blkB (N := N) (Kp := Kp) cp _ (by rw [zS_U bs t r o (by decide) (by decide)]; exact ht.2.1)
    (by rw [zS_U bs t r o (by decide) (by decide)]; exact ht.2.2.1)
    (by rw [zS_U bs t r o (by decide) (by decide)]; exact ht.2.2.2) ?_ hL' ?_ (by rw [e18]; exact hO)
  · rw [e19, length_flatten_const _ hbr.2]
    exact Nat.le_mul_of_pos_left _ (List.length_pos_iff.2 hbr.1)
  · rw [e19, length_flatten_rotate hbs]; exact hY

theorem length_getD_blocks {N Kp : ℕ} {bs : List (List Bool)} (hbs : Blocks N Kp bs) (r : ℕ) :
    (bs.getD (r % bs.length) []).length = N * Kp := by
  rw [List.getD_eq_getElem _ _ (Nat.mod_lt _ (List.length_pos_iff.2 hbs.1))]
  exact hbs.2 _ (List.getElem_mem _)

theorem length_rowsW {N Kp : ℕ} {bs : List (List Bool)} (hbs : Blocks N Kp bs) (b2 r : ℕ) :
    ∀ n, (rowsW bs b2 r n).length = n * (N * Kp)
  | 0 => by simp
  | n + 1 => by rw [rowsW_succ, List.length_append, length_rowsW hbs b2 r n,
      length_getD_blocks hbs]; ring

theorem length_colsW {N Kp : ℕ} {bs : List (List Bool)} (hbs : Blocks N Kp bs) (K b2 r : ℕ) :
    ∀ j, (colsW bs K b2 r j).length = j * (2 * K * (N * Kp))
  | 0 => by simp
  | j + 1 => by
    rw [colsW_succ, List.length_append, List.length_append, length_colsW hbs K b2 r j,
      length_rowsW hbs, length_rowsW hbs]; ring

theorem maxLe_skipR {M N Kp b2 : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : TP N Kp t) (hb : (t 13).length = b2) (r : ℕ) (o : List Bool)
    (hL : LenLe M t) (hY : bs.flatten.length + 1 ≤ M) (hO : o.length + N * Kp ≤ M) :
    MaxLe M skipR (zS bs t r o) := by
  have hL0 := lenLe_zS bs hbs t r o hL (by omega) (by omega)
  have hbM : b2 ≤ M := hb ▸ hL 13
  refine ⟨hL0.maxLen, ?_, ?_⟩
  · simp only [run_copy]
    exact (hL0.update 26 (by rw [zS_U bs t r o (by decide) (by decide), hb]; exact hbM)).maxLen
  simp only [run_prim, Prim.apply, Function.update_self]
  rw [zS_U bs t r o (by decide) (by decide), zS_comm bs (by decide) (by decide),
    zS_comm bs (by decide) (by decide), Function.update_idem]
  have hLt : LenLe M (Function.update t 26 (t 13).tail) := hL.update 26 (by simp; omega)
  refine maxLe_loop_fam 26 (blkB false) (fun t m => zS bs t (r + m) o) (TP N Kp) 1
    (b2 - 1) (fun t m w => zS_comm bs (by decide) (by decide) t (r + m) o w)
    (fun t w h => h.update (by decide) w)
    (fun t m h _ => by
      rw [run_blkB_zS false bs hbs t h]; simp only [Bool.false_eq_true, ite_false]; rfl)
    _ 0 (ht.update (by decide) _) (by simp [hb]) ?_
  intro w j hj hw
  have hwM : w.length ≤ M := by simp at hw; omega
  have hL' := hLt.update 26 hwM
  exact ⟨(lenLe_zS bs hbs _ _ o hL' (by omega) (by omega)).maxLen,
    maxLe_blkB_zS false bs hbs _ ((ht.update (by decide) _).update (by decide) _) _ o hL' hY hO⟩

theorem maxLe_row {M N Kp b2 : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : TP N Kp t) (hb : (t 13).length = b2) (r : ℕ) (o : List Bool)
    (hL : LenLe M t) (hY : bs.flatten.length + 1 ≤ M) (hO : o.length + 2 * (N * Kp) ≤ M) :
    MaxLe M row (zS bs t r o) := by
  refine ⟨maxLe_blkB_zS true bs hbs t ht r o hL hY (by omega), ?_⟩
  rw [run_blkB_zS true bs hbs t ht]
  simp only [↓reduceIte]
  refine maxLe_skipR bs hbs t ht hb _ _ hL hY ?_
  rw [List.length_append, length_getD_blocks hbs]; omega

theorem maxLe_col {M N Kp b2 K : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : CP N Kp b2 t) (hK : (t 10).length = K) (hb1 : 1 ≤ b2) (r : ℕ)
    (o : List Bool) (hL : LenLe M t) (hY : bs.flatten.length + 1 ≤ M)
    (hO : o.length + (K + 1) * (N * Kp) ≤ M) :
    MaxLe M col (zS bs t r o) := by
  have key := maxLe_cloop_fam 23 row (fun t i => zS bs t (r + b2 * i) (o ++ rowsW bs b2 r i))
    (CP N Kp b2) 1 K 10 (M := M) (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => h.update (by decide) w)
    (fun t m h _ => by
      rw [run_row bs hbs t h.1 h.2.1 h.2.2 hb1, rowsW_succ, List.append_assoc]
      congr 1; ring) t 0 ht
  simp only [mul_zero, add_zero, rowsW_zero, List.append_nil,
    zS_U bs t _ _ (show (10 : Fin 27) ≠ 18 by decide) (by decide), hK] at key
  refine key (by simp) (lenLe_zS bs hbs t r o hL (by omega)
    ((Nat.le_add_right _ _).trans hO)).maxLen ?_
  intro w j hj hw
  have hwM : w.length ≤ M := hw.trans (hK ▸ hL 10)
  have hL' := hL.update 23 hwM
  have hlen : (o ++ rowsW bs b2 r (0 + j * 1)).length + 2 * (N * Kp) ≤ M := by
    rw [List.length_append, length_rowsW hbs]
    have : (0 + j * 1) + 2 ≤ K + 1 := by omega
    have := Nat.mul_le_mul_right (N * Kp) this
    nlinarith
  exact ⟨(lenLe_zS bs hbs _ _ _ hL' (by omega) (by omega)).maxLen,
    maxLe_row (b2 := b2) bs hbs _ (ht.update (by decide) _).1 (by simp [ht.2.2]) _ _ hL' hY hlen⟩

theorem maxLe_tpre {M N Kp b2 K : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : TP N Kp t) (h23 : t 23 = []) (hK : (t 10).length = K)
    (hb : (t 13).length = b2) (r : ℕ) (o : List Bool) (hL : LenLe M t)
    (hY : bs.flatten.length + 1 ≤ M) (hO : o.length + N * Kp ≤ M) :
    MaxLe M tpre (zS bs t r o) := by
  have step : ∀ t m, TP N Kp t → run (blkB false) (zS bs t (r + m) o) = zS bs t (r + (m + 1)) o :=
    fun t m h => by
      rw [run_blkB_zS false bs hbs t h]; simp only [Bool.false_eq_true, ite_false]; rfl
  have inner : ∀ t m, TP N Kp t ∧ t 23 = [] ∧ (t 13).length = b2 →
      run (cloop 23 13 (blkB false)) (zS bs t (r + m) o) = zS bs t (r + (m + b2)) o := by
    intro t m h
    have := run_cloop_fam 23 (blkB false) (fun t m => zS bs t (r + m) o) (TP N Kp) 1 (m + b2) 13
      (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
      (fun t w h => h.update (by decide) w) (fun t m h _ => step t m h) t m h.1
      (by rw [zS_U bs t _ _ (by decide) (by decide), h.2.2]; simp)
    rwa [zS_U bs t _ _ (by decide) (by decide), h.2.2, mul_one, upd_nil h.2.1] at this
  have key := maxLe_cloop_fam 22 (cloop 23 13 (blkB false)) (fun t m => zS bs t (r + m) o)
    (fun t => TP N Kp t ∧ t 23 = [] ∧ (t 13).length = b2) b2 (K * b2) 10 (M := M)
    (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩)
    (fun t m h _ => inner t m h) t 0 ⟨ht, h23, hb⟩
  simp only [add_zero, zS_U bs t _ _ (show (10 : Fin 27) ≠ 18 by decide) (by decide), hK] at key
  refine key (by simp) (lenLe_zS bs hbs t r o hL (by omega) (by omega)).maxLen ?_
  intro w j hj hw
  have hwM : w.length ≤ M := hw.trans (hK ▸ hL 10)
  have hL' := hL.update 22 hwM
  refine ⟨(lenLe_zS bs hbs _ _ o hL' (by omega) (by omega)).maxLen, ?_⟩
  have key2 := maxLe_cloop_fam 23 (blkB false) (fun t m => zS bs t (r + m) o) (TP N Kp) 1
    (0 + j * b2 + b2) 13 (M := M) (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => h.update (by decide) w) (fun t m h _ => step t m h) (Function.update t 22 w)
    (0 + j * b2) (ht.update (by decide) _)
  simp only [zS_U _ _ _ _ (show (13 : Fin 27) ≠ 18 by decide) (by decide),
    Function.update_of_ne (show (13 : Fin 27) ≠ 22 by decide), hb] at key2
  refine key2 (by simp) (lenLe_zS bs hbs _ _ o hL' (by omega) (by omega)).maxLen ?_
  intro w' i hi hw'
  have hwM' : w'.length ≤ M := hw'.trans (hb ▸ hL 13)
  have hL'' := hL'.update 23 hwM'
  exact ⟨(lenLe_zS bs hbs _ _ o hL'' (by omega) (by omega)).maxLen,
    maxLe_blkB_zS false bs hbs _ ((ht.update (by decide) _).update (by decide) _) _ o hL'' hY hO⟩

theorem maxLe_tmain {M N Kp b2 K : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (t : Store 27) (ht : CP N Kp b2 t) (h23 : t 23 = []) (hK : (t 10).length = K)
    (r : ℕ) (o : List Bool) (hL : LenLe M t) (hY : bs.flatten.length + 1 ≤ M)
    (hO : o.length + b2 * (2 * K * (N * Kp)) + N * Kp ≤ M) :
    MaxLe M tmain (zS bs t r o) := by
  have key := maxLe_cloop_fam 22 (.seq col (.seq col (blkB false)))
    (fun t j => zS bs t (r + j * (2 * K * b2 + 1)) (o ++ colsW bs K b2 r j))
    (fun t => CP N Kp b2 t ∧ t 23 = [] ∧ (t 10).length = K) 1 b2 13 (M := M)
    (fun t m w => zS_comm bs (by decide) (by decide) t _ _ w)
    (fun t w h => ⟨h.1.update (by decide) w, by simp [h.2.1], by simp [h.2.2]⟩)
    (fun t j h hj => by
      rw [run_seq, run_col bs hbs t h.1 h.2.1 h.2.2 (by omega), run_seq,
        run_col bs hbs t h.1 h.2.1 h.2.2 (by omega), run_blkB_zS false bs hbs t h.1.1,
        colsW_succ]
      simp only [List.append_assoc, Bool.false_eq_true, ite_false]
      congr 1
      · ring
      · congr 3; ring_nf) t 0 ⟨ht, h23, hK⟩
  simp only [zero_mul, add_zero, colsW_zero, List.append_nil,
    zS_U bs t _ _ (show (13 : Fin 27) ≠ 18 by decide) (by decide), ht.2.2] at key
  refine key (by simp) (lenLe_zS bs hbs t r o hL (by omega) (by omega)).maxLen ?_
  intro w j hj hw
  have hwM : w.length ≤ M := hw.trans (ht.2.2 ▸ hL 13)
  have hL' := hL.update 22 hwM
  have hc : CP N Kp b2 (Function.update t 22 w) := ht.update (by decide) _
  have h23' : (Function.update t 22 w) 23 = [] := by simp [h23]
  have hK' : (Function.update t 22 w 10).length = K := by simp [hK]
  have hb1 : 1 ≤ b2 := by omega
  have hj2 : (0 + j * 1 + 1) * (2 * K * (N * Kp)) ≤ b2 * (2 * K * (N * Kp)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hlen : (o ++ colsW bs K b2 r (0 + j * 1)).length + 2 * K * (N * Kp) + N * Kp ≤ M := by
    rw [List.length_append, length_colsW hbs]; nlinarith
  have hK1 : (K + 1) * (N * Kp) ≤ 2 * K * (N * Kp) + N * Kp := by
    have : K * (N * Kp) ≤ 2 * K * (N * Kp) := by
      rw [mul_assoc 2]; exact Nat.le_mul_of_pos_left _ (by norm_num)
    rw [add_mul, one_mul]; omega
  refine ⟨(lenLe_zS bs hbs _ _ _ hL' (by omega) (by omega)).maxLen, ?_, ?_⟩
  · exact maxLe_col bs hbs _ hc hK' hb1 _ _ hL' hY (by omega)
  rw [run_col bs hbs _ hc h23' hK' hb1]
  refine ⟨maxLe_col bs hbs _ hc hK' hb1 _ _ hL' hY ?_, ?_⟩
  · rw [List.length_append, length_rowsW hbs]; nlinarith
  rw [run_col bs hbs _ hc h23' hK' hb1]
  refine maxLe_blkB_zS false bs hbs _ hc.1 _ _ hL' hY ?_
  rw [List.length_append, List.length_append, length_rowsW hbs, length_rowsW hbs]; nlinarith

/-- No word of the transpose is longer than `M`. -/
theorem maxLe_trans {M N K Kp b2 : ℕ} (bs : List (List Bool)) (hbs : Blocks N Kp bs)
    (hlen : bs.length = 2 * K * b2) (t : Store 27) (ht : XP N K Kp b2 t) (o : List Bool)
    (hL : LenLe M t) (hY : bs.flatten.length + 1 ≤ M)
    (hO : o.length + bs.flatten.length + N * Kp ≤ M) :
    MaxLe M trans (zS bs t 0 o) := by
  obtain ⟨hc, h22, h23, hK⟩ := ht
  have hfl : bs.flatten.length = b2 * (2 * K * (N * Kp)) := by
    rw [length_flatten_const _ hbs.2, hlen]; ring
  refine ⟨maxLe_tpre bs hbs t hc.1 h23 hK hc.2.2 0 o hL hY (by omega), ?_⟩
  rw [run_tpre bs hbs t hc.1 h22 h23 hK hc.2.2]
  refine ⟨maxLe_tmain bs hbs t hc h23 hK _ o hL hY (by omega), ?_⟩
  rw [run_tmain bs hbs t hc h22 h23 hK]
  refine lenLe_zS bs hbs t _ _ hL (by omega) ?_ |>.maxLen
  rw [List.length_append, length_colsW hbs]; nlinarith

/-! ### Time of the transpose -/

/-- Primitive counts (lower `₁`, upper `₂`) of a block, a skip, a row, a column, `tpre`,
`tmain` and `trans`. -/
def be₁ (N Kp : ℕ) : ℕ := 1 + N * (2 + 3 * Kp)
def be₂ (N Kp : ℕ) : ℕ := 3 + N * (4 + 4 * Kp)
def re₁ (N Kp b2 : ℕ) : ℕ := be₁ N Kp + (2 + (b2 - 1) * (1 + be₁ N Kp))
def re₂ (N Kp b2 : ℕ) : ℕ := be₂ N Kp + (4 + (b2 - 1) * (1 + be₂ N Kp))
def ce₁ (N K Kp b2 : ℕ) : ℕ := 1 + K * (1 + re₁ N Kp b2)
def ce₂ (N K Kp b2 : ℕ) : ℕ := 3 + K * (1 + re₂ N Kp b2)
def te₁ (N K Kp b2 : ℕ) : ℕ := (1 + K * (1 + (1 + b2 * (1 + be₁ N Kp)))) +
  ((1 + b2 * (1 + (ce₁ N K Kp b2 + (ce₁ N K Kp b2 + be₁ N Kp)))) + 1)
def te₂ (N K Kp b2 : ℕ) : ℕ := (3 + K * (1 + (3 + b2 * (1 + be₂ N Kp)))) +
  ((3 + b2 * (1 + (ce₂ N K Kp b2 + (ce₂ N K Kp b2 + be₂ N Kp)))) + 1)

theorem bnd_blkB (M : ℕ) {N K Kp mk b2 : ℕ} (cp : Bool) (s : Store 27)
    (hs : UQ N K Kp mk b2 s) : Bnd M (blkB cp) s (be₁ N Kp) (be₂ N Kp) := by
  have hb : ∀ t : Store 27, Bnd M (if cp then cpB 18 19 else rotB 19) t 2 3 := fun t => by
    cases cp
    · exact (bnd_rotB M 19 t).mono le_rfl (by norm_num)
    · exact (bnd_cpB M 18 19 t).mono (by norm_num) le_rfl
  refine (bnd_cloop_uq 24 9 (by simp) (cloop 25 11 (if cp then cpB 18 19 else rotB 19))
    (by cases cp <;> exact ⟨rfl, rfl⟩) (b₁ := 1 + Kp * (1 + 2)) (b₂ := 3 + Kp * (1 + 3))
    (fun t ht => ?_) s hs hs.1).congr (by simp only [be₁]; ring) (by simp only [be₂]; ring)
  have h1 := Bnd.cloop 25 11 _ (fun _ => True) (fun _ _ => trivial) (fun _ _ => trivial)
    (fun t _ => hb t) t trivial
  rw [ht.2.2.1] at h1
  exact h1.congr rfl (by ring)

theorem bnd_skipR (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M skipR s (2 + (b2 - 1) * (1 + be₁ N Kp)) (4 + (b2 - 1) * (1 + be₂ N Kp)) := by
  have hq : UQ N K Kp mk b2 (run (.prim (.tail 26)) (run (.prim (.copy 26 13)) s)) := by
    simp only [run_copy, run_tail]; exact (hs.update (by simp) _).update (by simp) _
  have hl := Bnd.loop 26 (blkB false) (UQ N K Kp mk b2) (fun t h => h.update (by simp) _)
    (fun t h => h.run ⟨rfl, rfl⟩) (fun t h => bnd_blkB M false t h) _ hq
  have e : (run (.prim (.tail 26)) (run (.prim (.copy 26 13)) s) 26).length = b2 - 1 := by
    simp [hs.2.2.2.2]
  rw [e] at hl
  exact ((Bnd.prim M _ s).seq ((Bnd.prim M _ _).seq hl)).congr (by ring) (by ring)

theorem bnd_row (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M row s (re₁ N Kp b2) (re₂ N Kp b2) :=
  (bnd_blkB M true s hs).seq (bnd_skipR M _ (hs.run ⟨rfl, rfl⟩))

theorem bnd_col (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M col s (ce₁ N K Kp b2) (ce₂ N K Kp b2) :=
  (bnd_cloop_uq 23 10 (by simp) row ⟨rfl, rfl⟩ (fun t ht => bnd_row M t ht) s hs
    hs.2.1).congr rfl (by simp only [ce₂]; ring)

theorem bnd_trans (M : ℕ) {N K Kp mk b2 : ℕ} (s : Store 27) (hs : UQ N K Kp mk b2 s) :
    Bnd M trans s (te₁ N K Kp b2) (te₂ N K Kp b2) := by
  have hp := bnd_cloop_uq 22 10 (by simp) (cloop 23 13 (blkB false)) ⟨rfl, rfl⟩
    (fun t ht => bnd_cloop_uq 23 13 (by simp) (blkB false) ⟨rfl, rfl⟩
      (fun t' ht' => bnd_blkB M false t' ht') t ht ht.2.2.2.2) s hs hs.2.1
  have hm := bnd_cloop_uq 22 13 (by simp) (.seq col (.seq col (blkB false))) ⟨rfl, rfl⟩
    (fun t ht => (bnd_col M t ht).seq ((bnd_col M _ (ht.run (p := col) ⟨rfl, rfl⟩)).seq
      (bnd_blkB M false _ ((ht.run (p := col) ⟨rfl, rfl⟩).run (p := col) ⟨rfl, rfl⟩)))) _
    (hs.run (p := tpre) ⟨rfl, rfl⟩) (hs.run (p := tpre) ⟨rfl, rfl⟩).2.2.2.2
  exact (hp.seq (hm.seq (Bnd.prim M _ _))).congr (by simp only [te₁]) (by simp only [te₂]; ring)

end OutTM

end SigabaNeo.ComponentMachines.RingParser
