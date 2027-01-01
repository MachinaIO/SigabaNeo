import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Elem
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# Elementwise addition modulo `2^K − 1`

A program on 23 tapes for the elementwise sum of two words of `E` elements of `K` bits each,
modulo `2^K − 1`, with canonical results. The tapes `0`, `1`, `2` hold the parameters (only the
tape `2`, `K` in binary, is read), `3` and `4` the input words `x` and `y`; every other tape is
blank at the start. The source `y` is first mapped digitwise by `g` (the identity for a sum,
the complement for a difference: `2^K − 1 − b ≡ −b`).

* `setW`: `W := 1^K` from the binary `K` (`unaryB`).
* `setM`: the masks `LOW = 0 1^K`, `TOP = 1 0^K`, `ONE = 0^K 1`, the wide registers `P`, `B`, `D`
  at `0`, the queue `Q := x` and the source `S := g(y)`.
* `setU`: `U` of `E` cells, by a loop over `x` that shortens a copy of `x` in all rounds but every
  `K`-th one.
* `elemLoop` with the operation `P := canon(P + B)`.
* `fin`: the queue to tape `3`, every other tape from `4` on cleared.

The result (`run_prog`): tape `3` holds `canonV K (mfold K (x_i + g(y)_i))` for every element,
every tape from `4` on is blank. Its time is `Θ(E K M)` for words of length at most `M`
(`exactTime_prog_le`, `le_exactTime_prog`).
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic.Pointwise

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

/-- `W := 1^K`. -/
def setW : Prog 23 := unaryB 2 18 19 5 20

/-- The masks, the registers, the queue and the source. -/
def setM (g : DigitOp) : Prog 23 :=
  seqs (.prim (.copy 13 5)) [.prim (.cons 13 false), .prim (.copy 9 13), setZero 9,
    .prim (.copy 10 9), .prim (.copy 11 9), .prim (.copy 12 9), .prim (.tail 12),
    .prim (.cons 12 true), .prim (.copy 14 9), .prim (.tail 14), .prim (.snoc 14 true),
    .prim (.copy 7 3), .prim (.copy 8 4), .prim (.carry g 8 8)]

/-- One round of the element counter: shorten `U` except in every `K`-th round. -/
def uBody : Prog 23 := .seq (.prim (.tail 21)) (.ifBlank 21 (.prim (.copy 21 5)) (.prim (.tail 6)))

/-- `U` of `E` cells. -/
def setU : Prog 23 := seqs (.prim (.copy 6 3)) [.prim (.copy 21 5), cloop 22 3 uBody]

/-- `P := canon(P + B)` modulo `2^K − 1`. -/
def op : Prog 23 := .seq (maddB 9 10 11 12 13) (canonB 9 11 14)

/-- The element loop. -/
def main : Prog 23 := elemLoop 15 6 16 5 7 8 9 10 11 17 op

/-- The result to tape `3`, every tape from `4` on cleared. -/
def fin : Prog 23 :=
  seqs (.prim (.copy 3 7)) [.prim (.clear 4), .prim (.clear 5), .prim (.clear 6),
    .prim (.clear 7), .prim (.clear 8), .prim (.clear 9), .prim (.clear 10), .prim (.clear 11),
    .prim (.clear 12), .prim (.clear 13), .prim (.clear 14), .prim (.clear 15), .prim (.clear 16),
    .prim (.clear 17), .prim (.clear 18), .prim (.clear 19), .prim (.clear 20), .prim (.clear 21),
    .prim (.clear 22)]

/-- The whole program. -/
def prog (g : DigitOp) : Prog 23 := seqs setW [setM g, setU, main, fin]

/-! ### The setup -/

theorem run_setW (s : Store 23) (h18 : s 18 = []) (h19 : s 19 = []) (h5 : s 5 = [])
    (h20 : s 20 = []) :
    run setW s = Function.update s 5 (List.replicate (bitsVal (s 2)) true) :=
  run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) s h18 h19 h5 h20

/-- The store after `setM`. -/
def storeM (g : DigitOp) (K : ℕ) (s : Store 23) : Store 23 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update s 13 (lowM K)) 9 (wide K 0)) 10
    (wide K 0)) 11 (wide K 0)) 12 (topM K)) 14 (oneM K)) 7 (s 3)) 8 (carryOp g (s 4) (s 4)).2

theorem run_setM (g : DigitOp) (K : ℕ) (s : Store 23) (h5 : s 5 = List.replicate K true) :
    run (setM g) s = storeM g K s := by
  have hz : List.replicate (K + 1) false = wide K 0 := (wide_zero K).symm
  funext i
  fin_cases i <;> simp [setM, run_seqs_cons, run_seqs_nil, run_prim, run_setZero, Prim.apply,
    storeM, Function.update_apply, h5, lowM, topM, oneM, wide_zero, List.replicate_succ]

/-! ### The element counter -/

theorem mod_div_succ {K : ℕ} (hK : 0 < K) (j : ℕ) :
    ((j + 1) % K = 0 ∧ (j + 1) / K = j / K + 1 ∧ j % K + 1 = K) ∨
      ((j + 1) % K = j % K + 1 ∧ (j + 1) / K = j / K ∧ j % K + 1 < K) := by
  have h1 := Nat.div_add_mod j K
  have h2 := Nat.mod_lt j hK
  rcases Nat.lt_or_ge (j % K + 1) K with h | h
  · right
    have e : j + 1 = j % K + 1 + K * (j / K) := by omega
    rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h, Nat.add_mul_div_left _ _ hK,
      Nat.div_eq_of_lt h]
    omega
  · left
    have e : j + 1 = K * (j / K + 1) := by rw [Nat.mul_add]; omega
    rw [e, Nat.mul_mod_right, Nat.mul_div_cancel_left _ hK]
    omega

/-- The stores of the counter loop. -/
def gU (K : ℕ) (s : Store 23) (j : ℕ) : Store 23 :=
  Function.update (Function.update s 21 (List.replicate (K - j % K) true)) 6
    ((s 3).drop (j - j / K))

theorem run_setU {K E : ℕ} (hK : 0 < K) (s : Store 23) (h5 : s 5 = List.replicate K true)
    (h22 : s 22 = []) (h3 : (s 3).length = E * K) :
    run setU s = Function.update (Function.update s 21 (List.replicate K true)) 6
      ((s 3).drop (E * K - E)) := by
  have hloop : run (cloop 22 3 uBody) (Function.update (Function.update s 6 (s 3)) 21 (s 5)) =
      gU K s (E * K) := by
    have hG0 : gU K s 0 = Function.update (Function.update s 6 (s 3)) 21 (s 5) := by
      funext i
      simp only [gU, Nat.zero_mod, Nat.sub_zero, Nat.zero_div, List.drop_zero, h5,
        Function.update_apply]
      split_ifs <;> first | rfl | contradiction | (subst_vars; contradiction)
    have hl : ((Function.update (Function.update s 6 (s 3)) 21 (s 5)) 3).length = E * K := by
      simp [Function.update_apply, h3]
    rw [← hG0, run_cloop 22 3 uBody (gU K s) _ rfl, hG0, hl]
    · simp [gU, Function.update_apply, h22]
    · rw [hG0, hl]
      intro j hj w
      have hw : ∀ t : Store 23, (Function.update t 22 w) 5 = t 5 := fun t => by
        simp [Function.update_apply]
      rcases mod_div_succ hK j with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
      · have hb : (List.replicate (K - j % K) true).tail = [] := by
          rw [show K - j % K = 1 by omega]; rfl
        have hj' : j + 1 - (j / K + 1) = j - j / K := by omega
        funext i
        fin_cases i <;> simp [uBody, run_ifBlank, gU, e1, e2, hb, hj', h5]
      · have hb : (List.replicate (K - j % K) true).tail = List.replicate (K - (j % K + 1)) true := by
          rw [show K - j % K = (K - (j % K + 1)) + 1 by omega]; rfl
        have hne : List.replicate (K - (j % K + 1)) true ≠ [] := by
          simp; omega
        have hj' : j + 1 - j / K = j - j / K + 1 := by have := Nat.div_le_self j K; omega
        funext i
        fin_cases i <;> simp [uBody, run_ifBlank, gU, Function.update_apply, e1, e2, hb, hj', hne,
          List.tail_drop]
  have h65 : Function.update s 6 (s 3) 5 = s 5 := by simp
  simp only [setU, run_seqs_cons, run_seqs_nil, run_copy]
  rw [h65, hloop]
  simp only [gU, Nat.mul_mod_left, Nat.sub_zero, Nat.mul_div_cancel _ hK]

/-! ### The operation and the whole run -/

/-- The value of the operation: the canonical sum. -/
def addF (K v b : ℕ) : ℕ := canonV K (mfold K (v + b))

theorem canonV_le (K v : ℕ) : canonV K v ≤ v := by unfold canonV; split_ifs <;> omega

theorem addF_lt {K v b : ℕ} (hv : v < 2 ^ K) (hb : b < 2 ^ K) : addF K v b < 2 ^ K := by
  have hp := two_pow_succ_eq K
  exact lt_of_le_of_lt (canonV_le _ _) (mfold_lt (by omega))

theorem run_op {K v b : ℕ} (hv : v < 2 ^ K) (hb : b < 2 ^ K) (t : Store 23)
    (hP : t 9 = wide K v) (hB : t 10 = wide K b) (hT : t 12 = topM K) (hL : t 13 = lowM K)
    (hO : t 14 = oneM K) :
    run op t = Function.update (Function.update t 11 (wide K (mfold K (v + b) + 1))) 9
      (wide K (addF K v b)) := by
  have hp := two_pow_succ_eq K
  simp only [op, run_seq]
  rw [run_maddB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hv hb t
    hP hB hT hL]
  rw [run_canonB (by decide) (by decide) (by decide) (K := K) (v := mfold K (v + b))
    (mfold_lt (by omega)) _ (by simp)
    (by simp [hO])]
  funext i
  fin_cases i <;> simp [addF]

/-- The store before the element loop. -/
def storeU (g : DigitOp) (K E : ℕ) (s : Store 23) : Store 23 :=
  Function.update (Function.update (storeM g K (Function.update s 5 (List.replicate K true))) 21
    (List.replicate K true)) 6 ((s 3).drop (E * K - E))

theorem run_setup (g : DigitOp) {K E : ℕ} (hK : 0 < K) (s : Store 23)
    (hblank : ∀ i : Fin 23, 5 ≤ i.val → s i = []) (h2 : bitsVal (s 2) = K)
    (h3 : (s 3).length = E * K) :
    run (seqs setW [setM g, setU]) s = storeU g K E s := by
  simp only [run_seqs_cons, run_seqs_nil]
  rw [run_setW s (hblank 18 (by decide)) (hblank 19 (by decide)) (hblank 5 (by decide))
    (hblank 20 (by decide)), h2, run_setM g K _ (by simp)]
  rw [run_setU (E := E) hK _ (by simp [storeM, hblank 5 (by decide)])
    (by simp [storeM, hblank 22 (by decide)]) (by simp [storeM, h3])]
  simp [storeU, storeM]

theorem run_main (g : DigitOp) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (s : Store 23)
    (hblank : ∀ i : Fin 23, 5 ≤ i.val → s i = []) (h3 : (s 3).length = E * K)
    (hg : (carryOp g (s 4) (s 4)).2.length = E * K) :
    run main (storeU g K E s) = Function.update (storeU g K E s) 7
      ((List.range E).flatMap fun i =>
        Component.bitsBE K (addF K (blk K i (s 3)) (blk K i (carryOp g (s 4) (s 4)).2))) := by
  have e7 : storeU g K E s 7 = s 3 := by simp [storeU, storeM]
  have e8 : storeU g K E s 8 = (carryOp g (s 4) (s 4)).2 := by simp [storeU, storeM]
  rw [← e7, ← e8]
  refine run_elemLoop (by decide) hE (fun v b hv hb => addF_lt hv hb)
    (dv := fun v b => wide K (mfold K (v + b) + 1)) (fun v b => by simp) _ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    ?_ ?_ ?_ ?_
  · intro t v b hv hb hfr hP hB
    exact run_op hv hb t hP hB
      ((hfr 12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by simp [storeU, storeM]))
      ((hfr 13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by simp [storeU, storeM]))
      ((hfr 14 (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (by simp [storeU, storeM]))
  · simp [storeU, storeM, hblank 15 (by decide)]
  · simp [storeU, storeM, hblank 16 (by decide)]
  · simp [storeU, storeM, hblank 17 (by decide)]
  · simp [storeU, storeM]
  · simp [storeU, storeM, h3]
    rw [Nat.sub_sub_self (Nat.le_mul_of_pos_right E hK)]
  · simp [storeU, storeM, h3]
  · simp [storeU, storeM, hg]
  · simp [storeU, storeM]
  · simp [storeU, storeM]
  · simp [storeU, storeM]

theorem run_fin (t : Store 23) (i : Fin 23) (hi : 3 ≤ i.val) :
    run fin t i = if i.val = 3 then t 7 else [] := by
  fin_cases i <;> simp_all [fin, run_seqs_cons, run_seqs_nil]

/-- **The run**: tape `3` holds the canonical sums, every tape from `4` on is blank. -/
theorem run_prog (g : DigitOp) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (s : Store 23)
    (hblank : ∀ i : Fin 23, 5 ≤ i.val → s i = []) (h2 : bitsVal (s 2) = K)
    (h3 : (s 3).length = E * K) (hg : (carryOp g (s 4) (s 4)).2.length = E * K)
    (i : Fin 23) (hi : 3 ≤ i.val) :
    run (prog g) s i = if i.val = 3 then (List.range E).flatMap (fun e =>
      Component.bitsBE K (addF K (blk K e (s 3)) (blk K e (carryOp g (s 4) (s 4)).2))) else [] := by
  have h := run_setup g hK s hblank h2 h3
  simp only [run_seqs_cons, run_seqs_nil] at h
  simp only [prog, run_seqs_cons, run_seqs_nil, h, run_main g hK hE s hblank h3 hg,
    run_fin _ i hi]
  split_ifs <;> simp

/-! ### Running time -/

theorem cnt_op (M : ℕ) (t : Store 23) : cnt M op t = 9 * (2 * M + 3) + 2 := by
  simp only [op, maddB, maddRest, canonB, push, sin, setZero, add, cnt, Prim.pad, ite_self]
  ring

theorem cnt_uBody (M : ℕ) (t : Store 23) : cnt M uBody t = 2 * (2 * M + 3) + 1 := by
  simp only [uBody, cnt, Prim.pad, ite_self]
  ring

theorem noGrow_setU : setU.NoGrow := rfl
theorem noGrow_main : main.NoGrow := rfl
theorem noGrow_fin : fin.NoGrow := rfl
theorem coinFree_setM (g : DigitOp) : (setM g).CoinFree := rfl
theorem preserves_main : main.Preserves 3 := preserves_of_preservesB rfl
theorem coinFree_main : main.CoinFree := rfl
theorem preserves_op : op.Preserves 5 := preserves_of_preservesB rfl
theorem coinFree_op : op.CoinFree := rfl

theorem cnt_setU (M : ℕ) (s : Store 23) (h3 : 0 < (s 3).length) :
    cnt M setU s = 2 * (2 * M + 3) + (2 * M + 4 + (s 3).length * (2 * M + 4 +
      (2 * (2 * M + 3) + 1))) := by
  simp only [setU, seqs, cnt, Prim.pad]
  rw [cnt_cloop_const M 22 3 uBody _ (cnt_uBody M) _ (by simpa using h3)]
  simp
  ring

theorem cnt_main (M : ℕ) (g : DigitOp) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (s : Store 23)
    (h3 : (s 3).length = E * K) :
    cnt M main (storeU g K E s) = cElem M K E (9 * (2 * M + 3) + 2) :=
  cnt_elemLoop M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) preserves_op coinFree_op _ (by simp [storeU, storeM]) hK
    (by simp [storeU, h3]; rw [Nat.sub_sub_self (Nat.le_mul_of_pos_right E hK)]) hE
    (fun t _ => cnt_op M t)

theorem cnt_fin (M : ℕ) (t : Store 23) : cnt M fin t = 20 * (2 * M + 3) := by
  simp only [fin, seqs, cnt, Prim.pad]
  ring

theorem maxLen_storeM (g : DigitOp) {K M : ℕ} (s : Store 23) (hs : maxLen s ≤ M) (hK : K + 1 ≤ M)
    (h3 : (s 3).length ≤ M) (hg : (carryOp g (s 4) (s 4)).2.length ≤ M) :
    maxLen (storeM g K s) ≤ M := by
  unfold storeM
  repeat' refine maxLen_update_le _ _ _ ?_ ?_
  all_goals first | exact hs | simpa [lowM, topM, oneM] using hK | assumption

theorem maxLen_storeU (g : DigitOp) {K E M : ℕ} (s : Store 23) (hs : maxLen s ≤ M)
    (hK : K + 1 ≤ M) (h3 : (s 3).length ≤ M) (hg : (carryOp g (s 4) (s 4)).2.length ≤ M) :
    maxLen (storeU g K E s) ≤ M := by
  unfold storeU
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_storeM g _
    (maxLen_update_le _ _ _ hs (by simp; omega)) hK (by simpa using h3) (by simpa using hg))
    (by simp; omega)) (by simp; omega)

/-- **Upper bound on the time**, for words at most `L` long. -/
theorem exactTime_prog_le (g : DigitOp) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (s : Store 23)
    (hblank : ∀ i : Fin 23, 5 ≤ i.val → s i = []) (h2 : bitsVal (s 2) = K)
    (h3 : (s 3).length = E * K) (hg : (carryOp g (s 4) (s 4)).2.length = E * K) :
    exactTime (prog g) s ≤ 400 * (maxLen s + 1) * (maxLen s + 1) := by
  set L := maxLen s with hLdef
  have hL3 : E * K ≤ L := h3 ▸ length_le_maxLen s 3
  have hL2 : (s 2).length ≤ L := length_le_maxLen s 2
  have hL4 : (s 4).length ≤ L := length_le_maxLen s 4
  have hKE : K ≤ E * K := Nat.le_mul_of_pos_left K hE
  have hEK : E ≤ E * K := Nat.le_mul_of_pos_right E hK
  have hsetup := run_setup g hK s hblank h2 h3
  simp only [run_seqs_cons, run_seqs_nil] at hsetup
  have hW := run_setW s (hblank 18 (by decide)) (hblank 19 (by decide)) (hblank 5 (by decide))
    (hblank 20 (by decide))
  rw [h2] at hW
  have hM := run_setM g K (Function.update s 5 (List.replicate K true)) (by simp)
  simp only [prog, seqs, exactTime_seq, run_seq]
  rw [hsetup]
  simp only [← run_seq] at hsetup
  -- setW
  have t1 : exactTime setW s ≤ 20 * ((s 2).length + K + 1) * (L + 1) := by
    refine (exactTime_le_cnt (M := L) _ _ (maxLe_unaryB (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s
      (hblank 18 (by decide)) (hblank 19 (by decide)) (hblank 5 (by decide))
      (hblank 20 (by decide)) le_rfl (by omega))).trans ?_
    have := cnt_unaryB_le (src := (2 : Fin 23)) (rem := 18) (cnt := 19) (dst := 5) (tmp := 20)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) s (hblank 18 (by decide)) (hblank 19 (by decide))
      (hblank 5 (by decide)) (hblank 20 (by decide)) L
    rw [h2] at this
    exact this
  -- setM
  have hm1 : maxLen (run setW s) ≤ L := by
    rw [hW]; exact maxLen_update_le _ _ _ le_rfl (by simp; omega)
  have t2 : exactTime (setM g) (run setW s) ≤ 15 * (2 * (L + 15) + 3) := by
    refine (exactTime_le_timeBound _ (coinFree_setM g) L _ hm1).trans ?_
    simp only [setM, seqs, timeBound, lenBound, Prim.pad, Prim.grow, setZero]
    omega
  -- setU
  have hm2 : maxLen (run (setM g) (run setW s)) ≤ L + 1 := by
    rw [hW, hM]
    exact maxLen_storeM g _ (maxLen_update_le _ _ _ (Nat.le_succ_of_le le_rfl) (by simp; omega))
      (by omega)
      (by simp; omega) (by simp; omega)
  have t3 : exactTime setU (run (setM g) (run setW s)) ≤
      2 * (2 * (L + 1) + 3) + (2 * (L + 1) + 4 + (E * K) * (2 * (L + 1) + 4 +
        (2 * (2 * (L + 1) + 3) + 1))) := by
    refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_setU _ hm2)).trans (le_of_eq ?_)
    have e3 : (run (setM g) (run setW s) 3).length = E * K := by rw [hW, hM]; simp [storeM, h3]
    rw [cnt_setU _ _ (by omega), e3]
  -- main
  have hm3 : maxLen (storeU g K E s) ≤ L + 1 :=
    maxLen_storeU g s (Nat.le_succ_of_le le_rfl) (by omega) (by omega) (by omega)
  have t4 : exactTime main (storeU g K E s) ≤ cElem (L + 1) K E (9 * (2 * (L + 1) + 3) + 2) := by
    refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_main _ hm3)).trans (le_of_eq ?_)
    exact cnt_main _ g hK hE s h3
  -- fin
  have hm4 : maxLen (run main (storeU g K E s)) ≤ L + 1 := by
    rw [run_main g hK hE s hblank h3 hg]
    exact maxLen_update_le _ _ _ hm3 (by rw [length_flat_bitsBE]; omega)
  have t5 : exactTime fin (run main (storeU g K E s)) ≤ 20 * (2 * (L + 1) + 3) :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_fin _ hm4)).trans (le_of_eq (cnt_fin _ _))
  have p1 : E * K * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ hL3
  have p2 : E * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have p3 : K * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ (by omega)
  have p4 : (s 2).length * (L + 1) ≤ L * (L + 1) := Nat.mul_le_mul_right _ hL2
  simp only [cElem, cBody] at t4
  nlinarith [t1, t2, t3, t4, t5, p1, p2, p3, p4]

/-- **Lower bound on the time**: the element loop alone sweeps the input word `E K` times. -/
theorem le_exactTime_prog (g : DigitOp) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (s : Store 23)
    (hblank : ∀ i : Fin 23, 5 ≤ i.val → s i = []) (h2 : bitsVal (s 2) = K)
    (h3 : (s 3).length = E * K) :
    E * K * (E * K) ≤ exactTime (prog g) s := by
  have hsetup := run_setup g hK s hblank h2 h3
  simp only [run_seqs_cons, run_seqs_nil] at hsetup
  simp only [prog, seqs, exactTime_seq, run_seq]
  rw [hsetup]
  have e3 : (storeU g K E s 3).length = E * K := by simp [storeU, storeM, h3]
  have h := cnt_le_exactTime _ _ (maxGe_of_preserves main coinFree_main preserves_main
    (storeU g K E s))
  rw [e3, cnt_main _ g hK hE s h3] at h
  simp only [cElem, cBody] at h
  have : E * K * (E * K) ≤ E * (K * (18 * (E * K) + 33)) := by
    have h1 : E * K ≤ 18 * (E * K) + 33 := by omega
    calc E * K * (E * K) = E * (K * (E * K)) := by ring
      _ ≤ E * (K * (18 * (E * K) + 33)) := Nat.mul_le_mul_left E (Nat.mul_le_mul_left K h1)
  nlinarith [h, this]

/-! ### Well-formedness and obliviousness -/

theorem wf_prog (g : DigitOp) : (prog g).WF := wf_of_wfB rfl
theorem coinFree_prog (g : DigitOp) : (prog g).CoinFree := rfl

/-- The public tapes: `K` and the copy of it that `unaryB` branches on. -/
def pubP : Finset (Fin 23) := {2, 18}

theorem obl_main : main.Obl := by
  simp only [main, elemLoop, elemBody, cloop, swapG, loadG, swapStep, loadStep, push, sin,
    takeHead, setZero, op, maddB, maddRest, canonB, add]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

theorem obp_prog (g : DigitOp) : ObP pubP (prog g) := by
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq ?_ (.seq ?_ (.seq ?_ ?_)))
  · simp only [setM, seqs, setZero]; obp_tac
    exact ObP.prim' (show (8 : Fin 23) ∈ pubP → (8 : Fin 23) ∈ pubP from id)
  · simp only [setU, seqs, cloop, uBody]; obp_tac
  · exact ObP.of_obl obl_main coinFree_main fun t ht => by
      simp only [pubP, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact preserves_of_preservesB rfl
      · exact preserves_of_preservesB rfl
  · simp only [fin, seqs]; obp_tac

/-! ### Words of elements -/

theorem bitsVal_map_not : ∀ l : List Bool, bitsVal (l.map (!·)) = 2 ^ l.length - 1 - bitsVal l
  | [] => rfl
  | x :: xs => by
    have ih := bitsVal_map_not xs
    have hl := bitsVal_lt xs
    simp only [List.map_cons, bitsVal, List.length_map, List.length_cons, ih, pow_succ]
    cases x <;> simp <;> omega

theorem drop_take_flatMap (K : ℕ) : ∀ (x : List ℕ) (e : ℕ), e < x.length →
    ((x.flatMap (Component.bitsBE K)).drop (e * K)).take K = Component.bitsBE K (x.getD e 0)
  | [], _, h => absurd h (by simp)
  | v :: x, 0, _ => by simp [List.take_left' (Component.length_bitsBE K v)]
  | v :: x, e + 1, h => by
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
      List.drop_left' (Component.length_bitsBE K v)]
    simpa using drop_take_flatMap K x e (by simpa using h)

theorem blk_flatMap {K : ℕ} {x : List ℕ} (hx : ∀ v ∈ x, v < 2 ^ K) {e : ℕ} (he : e < x.length) :
    blk K e (x.flatMap (Component.bitsBE K)) = x.getD e 0 := by
  rw [blk, drop_take_flatMap K x e he]
  refine bitsVal_bitsBE_of_lt (hx _ ?_)
  rw [List.getD_eq_getElem _ _ he]; exact List.getElem_mem he

theorem blk_not {K e : ℕ} {l : List Bool} (h : (e + 1) * K ≤ l.length) :
    blk K e (l.map (!·)) = 2 ^ K - 1 - blk K e l := by
  rw [blk, blk, ← List.map_drop, ← List.map_take, bitsVal_map_not]
  rw [Nat.succ_mul] at h
  have : (List.take K (List.drop (e * K) l)).length = K := by
    simp only [List.length_take, List.length_drop]; omega
  rw [this]

theorem flatMap_range_ofFn {α : Type} (N : ℕ) (h : ℕ → α) : ∀ n : ℕ,
    (List.range n).flatMap (fun r => List.ofFn (fun i : Fin N => h (r * N + i))) =
      (List.range (n * N)).map h
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, flatMap_range_ofFn N h n, Nat.succ_mul,
      List.range_add, List.map_append, List.map_map]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.ofFn_eq_map]
    rw [← List.map_coe_finRange_eq_range, List.map_map]
    rfl

end SigabaNeo.ComponentMachines.RingArithmetic.Pointwise
