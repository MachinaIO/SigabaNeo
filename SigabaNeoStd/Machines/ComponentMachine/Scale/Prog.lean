import SigabaNeoStd.Machines.ComponentMachine.Scale.Expand

/-!
# Scaling ring elements by the gadget

A program on 40 tapes for `y_{k,(r,i)} = u_k x_r 2^i` over `ℤ_{2^K − 1}[X]/(X^N + 1)`, for `m`
ring elements `u` and two ring elements `x` (`N` blocks of `K` bits each). The tapes `0`–`2` hold
`m`, `N`, `K` in binary, `3` the word of `u` and `4` the word of `x`; every other tape is blank.

* `pre`: the words `1^N`, `1^K`, `1^(K−1)`, `1^(N K)` (`unaryB`, `rep`), a queue of `2 K N K`
  cells and a register of `N K` cells; `expand` writes on the queue the `2 K` ring elements
  `x_r 2^i` (`zW`); then the tapes are arranged for `RingArithmetic.MatMul.prog` with parameters
  `m`, `n = 1`, `p = 2 K`, `N`, `K`, `X = u`, `Y = zW K N x` (`run_pre`);
* `RingArithmetic.MatMul.prog`: `Z_{k b} = u_k Y_b`, canonical (`ring element k (2K) + b`);
* `post`: the result to tape `3`, tapes `4` and `5` cleared.

The time of `pre` is `O((M + 1)² + N K² (M + 1))` for words of at most `M` cells
(`exactTime_pre_le`), within that of the product.
-/

namespace SigabaNeo.ComponentMachines.Scale

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

/-! ### The program -/

/-- `1^N` on tape `10`, `1^K` on tape `11`. -/
def setU : Prog 40 := .seq (unaryB 1 7 9 10 39) (unaryB 2 7 9 11 39)

/-- `1^(K−1)` on tape `12`, `1^(N K)` on tape `15`, the queue `0^(2 K N K)` on tape `16` and the
register `0^(N K)` on tape `17`. -/
def setW : Prog 40 :=
  seqs (.prim (.copy 12 11)) [.prim (.tail 12), VecMat.crep 13 10 11 14 15 true,
    VecMat.crep 13 11 15 14 16 false, VecMat.crep 18 11 15 14 16 false, .prim (.copy 17 15),
    setZero 17]

/-- The words of the product: `u` to `5`, the expansion to `6`, `N` to `3`, `K` to `4`. -/
def arrange : Prog 40 :=
  seqs (.prim (.copy 5 3)) [.prim (.copy 6 16), .prim (.copy 3 1), .prim (.copy 4 2)]

/-- Clear the work tapes. -/
def cleanup : Prog 40 :=
  seqs (.prim (.clear 10)) [.prim (.clear 11), .prim (.clear 12), .prim (.clear 15),
    .prim (.clear 16), .prim (.clear 17)]

/-- Everything before the product; the last primitives write `n = 1` on tape `1` and double `K`
on tape `2`. -/
def pre : Prog 40 :=
  seqs setU [setW, expand, arrange, cleanup, .prim (.clear 1), .prim (.cons 1 true),
    .prim (.snoc 2 false)]

/-- The result to tape `3`. -/
def post : Prog 40 := seqs (.prim (.copy 3 5)) [.prim (.clear 4), .prim (.clear 5)]

/-- The whole program. -/
def prog : Prog 40 := seqs pre [MatMul.prog, post]

theorem wf_pre : pre.WF := wf_of_wfB rfl
theorem coinFree_pre : pre.CoinFree := rfl
theorem wf_prog : prog.WF := wf_of_wfB rfl
theorem coinFree_prog : prog.CoinFree := rfl

/-! ### The run of `pre` -/

/-- The store after `setW`. -/
def storeW (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update s 10 (List.replicate N true)) 11 (List.replicate K true)) 12
    (List.replicate (K - 1) true)) 15 (List.replicate (N * K) true)) 16
    (List.replicate (K * (N * K)) false ++ List.replicate (K * (N * K)) false)) 17
    (List.replicate (N * K) false)

/-- The store after `setU`. -/
def storeU (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (Function.update s 10 (List.replicate N true)) 11 (List.replicate K true)

theorem run_setU (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {N K : ℕ}
    (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K) :
    run setU s = storeU s N K := by
  have b := fun (i : Fin 40) (h : 5 ≤ i.val) => hblank i h
  have u := fun (src dst : Fin 40) (t : Store 40) (h1 : src ≠ 7) (h2 : src ≠ 9)
      (h3 : src ≠ dst) (h4 : src ≠ 39) (h6 : (7 : Fin 40) ≠ dst) (h8 : (9 : Fin 40) ≠ dst)
      (h10 : dst ≠ 39) (r : t 7 = []) (c : t 9 = []) (d : t dst = []) (e : t 39 = []) =>
    run_unaryB (src := src) (rem := 7) (cnt := 9) (dst := dst) (tmp := 39) h1 h2 h3 h4
      (by decide) h6 (by decide) h8 (by decide) h10 t r c d e
  rw [setU, run_seq]
  rw [u 1 10 s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (b 7 (by decide)) (b 9 (by decide)) (b 10 (by decide)) (b 39 (by decide))]
  rw [u 2 11 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 7 (by decide)]) (by simp [b 9 (by decide)]) (by simp [b 11 (by decide)])
    (by simp [b 39 (by decide)])]
  simp [storeU, h1, h2]

/-- The intermediate stores of `setW`. -/
def w0 (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (storeU s N K) 12 (List.replicate K true)
def w1 (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (storeU s N K) 12 (List.replicate (K - 1) true)
def w2 (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (Function.update (w1 s N K) 15 (List.replicate (N * K) true)) 13 []
def w3 (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (Function.update (w2 s N K) 16 (List.replicate (K * (N * K)) false)) 13 []
def w4 (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (Function.update (w3 s N K) 16
    (List.replicate (K * (N * K)) false ++ List.replicate (K * (N * K)) false)) 18 []
def w5 (s : Store 40) (N K : ℕ) : Store 40 :=
  Function.update (w4 s N K) 17 (List.replicate (N * K) true)

theorem run_setW_steps (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) (N K : ℕ) :
    run (.prim (.copy 12 11)) (storeU s N K) = w0 s N K ∧
    run (.prim (.tail 12)) (w0 s N K) = w1 s N K ∧
    run (VecMat.crep 13 10 11 14 15 true) (w1 s N K) = w2 s N K ∧
    run (VecMat.crep 13 11 15 14 16 false) (w2 s N K) = w3 s N K ∧
    run (VecMat.crep 18 11 15 14 16 false) (w3 s N K) = w4 s N K ∧
    run (.prim (.copy 17 15)) (w4 s N K) = w5 s N K ∧
    run (setZero 17) (w5 s N K) = storeW s N K := by
  have b := fun (i : Fin 40) (h : 5 ≤ i.val) => hblank i h
  have r := fun (A S B D : Fin 40) (hAB : A ≠ B) (hAC : A ≠ 14) (hAD : A ≠ D) (hBC : B ≠ 14)
      (hBD : B ≠ D) (hCD : (14 : Fin 40) ≠ D) (bb : Bool) (t : Store 40) (hC : t 14 = []) =>
    VecMat.run_crep (A := A) (S := S) (B := B) (C := 14) (D := D) hAB hAC hAD hBC hBD hCD bb t hC
  refine ⟨by simp [w0, w1, w2, w3, w4, w5, storeU], by simp [w0, w1, w2, w3, w4, w5, List.tail_replicate], ?_, ?_, ?_,
    by simp [w0, w1, w2, w3, w4, w5, storeU], ?_⟩
  · rw [r 13 10 11 15 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      true _ (by simp [w0, w1, w2, w3, w4, w5, storeU, b 14 (by decide)])]
    simp [w0, w1, w2, w3, w4, w5, storeU, b 15 (by decide)]
  · rw [r 13 11 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false _ (by simp [w0, w1, w2, w3, w4, w5, storeU, b 14 (by decide)])]
    simp [w0, w1, w2, w3, w4, w5, storeU, b 16 (by decide)]
  · rw [r 18 11 15 16 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false _ (by simp [w0, w1, w2, w3, w4, w5, storeU, b 14 (by decide)])]
    simp [w0, w1, w2, w3, w4, w5, storeU, b 16 (by decide)]
  · simp only [run_setZero]
    funext i
    fin_cases i <;> simp [w0, w1, w2, w3, w4, w5, storeW, storeU, b 13 (by decide), b 18 (by decide)]

theorem run_setUW (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {N K : ℕ}
    (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K) :
    run (.seq setU setW) s = storeW s N K := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := run_setW_steps s hblank N K
  simp only [run_seq, setW, run_seqs_cons, run_seqs_nil, run_setU s hblank h1 h2, e0, e1, e2,
    e3, e4, e5, e6]

/-- The store after `pre`: `m`, `1`, `2 K`, `N`, `K`, `u` and the expansion of `x`. -/
def storeP (s : Store 40) (N K : ℕ) : Store 40 := fun i =>
  [s 0, [true], s 2 ++ [false], s 1, s 2, s 3, zW K N (s 4)].getD i.val []

theorem run_pre (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {N K : ℕ}
    (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K) (hK : 0 < K)
    (h4 : (s 4).length = 2 * (N * K)) :
    run pre s = storeP s N K := by
  have b := fun (i : Fin 40) (h : 5 ≤ i.val) => hblank i h
  have hw := run_setUW s hblank h1 h2
  have he := run_expand (K := K) (N := N) hK (storeW s N K) (by simp [storeW, b 18 (by decide)])
    (by simp [storeW, b 19 (by decide)]) (by simp [storeW, b 20 (by decide)])
    (by simp [storeW, b 21 (by decide)]) (by simp [storeW, b 22 (by decide)])
    (by simp [storeW, b 23 (by decide)]) (by simp [storeW]; omega) (by simp [storeW])
    (by simp [storeW]) (by simp [storeW]) (by simp [storeW]) (by simp [storeW, h4])
    (by simp [storeW]; ring)
  have e : run pre s = run (seqs arrange [cleanup, .prim (.clear 1), .prim (.cons 1 true),
      .prim (.snoc 2 false)]) (run expand (run (.seq setU setW) s)) := rfl
  rw [e, hw, he]
  simp only [arrange, cleanup, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply]
  funext i
  fin_cases i <;> simp [storeP, storeW, b]

/-! ### The time of `pre` -/

theorem noGrow_arrange : arrange.NoGrow := rfl
theorem noGrow_cleanup : cleanup.NoGrow := rfl

theorem cnt_arrange (M : ℕ) (t : Store 40) : cnt M arrange t = 4 * (2 * M + 3) := by
  simp only [arrange, seqs, cnt, Prim.pad]; ring

theorem cnt_cleanup (M : ℕ) (t : Store 40) : cnt M cleanup t = 6 * (2 * M + 3) := by
  simp only [cleanup, seqs, cnt, Prim.pad]; ring

theorem exactTime_prim_le (p : Prim 40) (t : Store 40) {M : ℕ} (h : maxLen t ≤ M) :
    exactTime (.prim p) t ≤ 2 * M + 5 := by
  have : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]
  simp only [exactTime]; omega

theorem exactTime_setU_le (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {M : ℕ}
    (hs : maxLen s ≤ M) (h1 : bitsVal (s 1) ≤ M) (h2 : bitsVal (s 2) ≤ M) :
    exactTime setU s ≤ 40 * (2 * M + 1) * (M + 1) := by
  have b := fun (i : Fin 40) (h : 5 ≤ i.val) => hblank i h
  have r1 : run (unaryB 1 7 9 10 39) s = Function.update s 10
      (List.replicate (bitsVal (s 1)) true) :=
    run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) s (b 7 (by decide)) (b 9 (by decide))
      (b 10 (by decide)) (b 39 (by decide))
  have m1 : maxLen (Function.update s 10 (List.replicate (bitsVal (s 1)) true)) ≤ M :=
    maxLen_update_le _ _ _ hs (by simpa using h1)
  have t1 := MatMul.exactTime_unaryB_le (src := 1) (dst := 10) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) s (b 7 (by decide))
    (b 9 (by decide)) (b 10 (by decide)) (b 39 (by decide)) hs h1
  have t2 := MatMul.exactTime_unaryB_le (src := 2) (dst := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) _ (by simp [b 7 (by decide)])
    (by simp [b 9 (by decide)]) (by simp [b 11 (by decide)]) (by simp [b 39 (by decide)]) m1
    (by simpa using h2)
  rw [setU, exactTime_seq, r1]
  have : 40 * (2 * M + 1) * (M + 1) = 2 * (20 * (2 * M + 1) * (M + 1)) := by ring
  omega

theorem exactTime_pre_le (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {N K : ℕ}
    (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K) (hK : 0 < K)
    {M : ℕ} (hs : maxLen s ≤ M) (hNM : N ≤ M) (hKM : K ≤ M)
    (hQ : 2 * (K * (N * K)) ≤ M) :
    exactTime pre s ≤ 200 * (M + 1) * (M + 1) +
      120 * ((N + 1) * ((K + 1) * ((K + 1) * (M + 1)))) := by
  have b := fun (i : Fin 40) (h : 5 ≤ i.val) => hblank i h
  have hNK : N * K ≤ K * (N * K) := Nat.le_mul_of_pos_left _ hK
  obtain ⟨e0, e1, e2, e3, e4, e5, e6⟩ := run_setW_steps s hblank N K
  have mU : maxLen (storeU s N K) ≤ M :=
    maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hs (by simp; omega)) (by simp; omega)
  have m0 : maxLen (w0 s N K) ≤ M := maxLen_update_le _ _ _ mU (by simp; omega)
  have m1 : maxLen (w1 s N K) ≤ M := maxLen_update_le _ _ _ mU (by simp; omega)
  have m2 : maxLen (w2 s N K) ≤ M :=
    maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m1 (by simp; omega)) (by simp)
  have m3 : maxLen (w3 s N K) ≤ M :=
    maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m2 (by simp; omega)) (by simp)
  have m4 : maxLen (w4 s N K) ≤ M :=
    maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m3 (by simp; omega)) (by simp)
  have m5 : maxLen (w5 s N K) ≤ M := maxLen_update_le _ _ _ m4 (by simp; omega)
  have mW : maxLen (storeW s N K) ≤ M := by
    rw [← e6]; exact (maxLen_run_noGrow (show (setZero 17 : Prog 40).NoGrow from rfl) _).trans m5
  have q := fun (A S B D : Fin 40) (hAB : A ≠ B) (hAC : A ≠ 14) (hAD : A ≠ D) (hBC : B ≠ 14)
      (hBD : B ≠ D) (hCD : (14 : Fin 40) ≠ D) (bb : Bool) (u : Store 40) (hC : u 14 = [])
      (hu : maxLen u ≤ M) (hD : (u D).length + (u S).length * (u B).length ≤ M) =>
    VecMat.exactTime_crep_le (A := A) (S := S) (B := B) (C := 14) (D := D) hAB hAC hAD hBC hBD
      hCD bb u hC hu hD
  have c1 := q 13 10 11 15 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) true (w1 s N K) (by simp [w1, storeU, b 14 (by decide)]) m1
    (by simp [w1, storeU, b 15 (by decide)]; omega)
  have c2 := q 13 11 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) false (w2 s N K) (by simp [w2, w1, storeU, b 14 (by decide)]) m2
    (by simp [w2, w1, storeU, b 16 (by decide)]; omega)
  have c3 := q 18 11 15 16 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) false (w3 s N K) (by simp [w3, w2, w1, storeU, b 14 (by decide)]) m3
    (by simp [w3, w2, w1, storeU]; omega)
  have tU := exactTime_setU_le s hblank hs (by omega) (by omega)
  set E := run expand (storeW s N K)
  have mE : maxLen E ≤ M := (maxLen_run_noGrow noGrow_expand _).trans mW
  have tE : exactTime expand (storeW s N K) ≤ 2 * cE M K N :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_expand _ mW)).trans
      (cnt_expand_le M _ (by simp [storeW]; omega) (by simp [storeW]) (by simp [storeW])
        (by simp [storeW]))
  have hcE := cE_le M K N
  have tA : exactTime arrange E ≤ 4 * (2 * M + 3) :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_arrange _ mE)).trans
      (le_of_eq (cnt_arrange M _))
  have mA : maxLen (run arrange E) ≤ M := (maxLen_run_noGrow noGrow_arrange _).trans mE
  have tC : exactTime cleanup (run arrange E) ≤ 6 * (2 * M + 3) :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_cleanup _ mA)).trans
      (le_of_eq (cnt_cleanup M _))
  have mC : maxLen (run cleanup (run arrange E)) ≤ M :=
    (maxLen_run_noGrow noGrow_cleanup _).trans mA
  have tS1 := exactTime_prim_le (.clear 1) _ mC
  set C1 := run (.prim (.clear 1)) (run cleanup (run arrange E))
  have mC1 : maxLen C1 ≤ M := (maxLen_run_noGrow (show (Prog.prim (.clear 1) : Prog 40).NoGrow
    from rfl) _).trans mC
  have tS2 := exactTime_prim_le (.cons 1 true) _ mC1
  have mC2 : maxLen (run (.prim (.cons 1 true)) C1) ≤ M + 1 := by
    have := maxLen_run_le_add (.prim (.cons 1 true) : Prog 40) C1
    have := (Prim.cons (1 : Fin 40) true).maxLen_apply C1 mC1
    simpa [run_prim, Prim.grow] using this
  have tS := exactTime_prim_le (.snoc 2 false) _ mC2
  have p0 := exactTime_prim_le (.copy 12 11) _ mU
  have p1 := exactTime_prim_le (.tail 12) _ m0
  have p2 := exactTime_prim_le (.copy 17 15) _ m4
  have p3 : exactTime (setZero 17) (w5 s N K) ≤ 2 * M + 5 := exactTime_prim_le _ _ m5
  have e : exactTime pre s = exactTime setU s + (exactTime (.prim (.copy 12 11)) (storeU s N K) +
      (exactTime (.prim (.tail 12)) (w0 s N K) +
      (exactTime (VecMat.crep 13 10 11 14 15 true) (w1 s N K) +
      (exactTime (VecMat.crep 13 11 15 14 16 false) (w2 s N K) +
      (exactTime (VecMat.crep 18 11 15 14 16 false) (w3 s N K) +
      (exactTime (.prim (.copy 17 15)) (w4 s N K) + exactTime (setZero 17) (w5 s N K))))))) +
      (exactTime expand (storeW s N K) + (exactTime arrange E + (exactTime cleanup
        (run arrange E) + (exactTime (.prim (.clear 1)) (run cleanup (run arrange E)) +
        (exactTime (.prim (.cons 1 true)) C1 +
        exactTime (.prim (.snoc 2 false)) (run (.prim (.cons 1 true)) C1)))))) := by
    simp only [pre, setW, seqs, exactTime_seq, run_seq, run_setU s hblank h1 h2, e0, e1, e2, e3,
      e4, e5, e6, E, C1]
    omega
  rw [e]
  have k1 : 200 * (M + 1) * (M + 1) = 200 * ((M + 1) * (M + 1)) := by ring
  have k2 : 40 * (2 * M + 1) * (M + 1) ≤ 80 * ((M + 1) * (M + 1)) := by
    have := Nat.mul_le_mul_right (M + 1) (show 40 * (2 * M + 1) ≤ 80 * (M + 1) by omega)
    calc _ ≤ 80 * (M + 1) * (M + 1) := this
      _ = _ := by ring
  have k3 : 20 * (M + 1) * (M + 1) = 20 * ((M + 1) * (M + 1)) := by ring
  have k4 : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [k3] at c1 c2 c3
  omega

theorem length_zW {K N : ℕ} {X : List Bool} (hX : X.length = 2 * (N * K)) :
    (zW K N X).length = 2 * (K * (N * K)) := by
  rw [zW, List.length_append, length_gexpE (by simp; omega), length_gexpE (by simp; omega)]
  ring

/-! ### Obliviousness of `pre` -/

/-- The public tapes of `pre`: the parameters `m`, `N`, `K` and the scratch tape of `unaryB`. -/
def pubPre : Finset (Fin 40) := {0, 1, 2, 7}

theorem obp_pre : ObP pubPre pre := by
  have hu : ∀ {src dst : Fin 40}, src ∈ pubPre → dst ∉ pubPre →
      ObP pubPre (unaryB src 7 9 dst 39) := fun hs hd =>
    obp_unaryB hs (by decide) (by decide) hd (by decide)
  refine .seq (.seq (hu (by decide) (by decide)) (hu (by decide) (by decide)))
    (.seq ?_ (.seq ?_ (.seq ?_ (.seq ?_ (.seq ?_ (.seq ?_ ?_))))))
  · simp only [setW, VecMat.crep, rep, fill, seqs, setZero]; obp_tac
  · refine ObP.of_obl obl_expand coinFree_expand fun t ht => ?_
    simp only [pubPre, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  · simp only [arrange, seqs]; obp_tac
  · simp only [cleanup, seqs]; obp_tac
  · exact ObP.prim' (by decide)
  · exact ObP.prim' (by decide)
  · exact ObP.prim' (by decide)

/-! ### The whole program -/

/-- **The run**: tape `3` holds the canonical blocks of `u_k x_r 2^i` (ring element
`k (2 K) + r K + i`), every tape from `4` on is blank. -/
theorem run_prog (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {m N K : ℕ}
    (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K) (hm : 0 < m)
    (hN : 0 < N) (hK : 0 < K) (h3 : (s 3).length = m * (N * K))
    (h4 : (s 4).length = 2 * (N * K)) (i : Fin 40) (hi : 3 ≤ i.val) :
    run prog s i = if i.val = 3 then (List.range (m * (2 * K) * N)).flatMap (fun e =>
      Component.bitsBE K (canonV K (blk K e (MatMul.zF m 1 (2 * K) N K (s 3) (zW K N (s 4))))))
      else [] := by
  have hp := run_pre s hblank h1 h2 hK h4
  have hb : ∀ j : Fin 40, 7 ≤ j.val → storeP s N K j = [] := fun j hj =>
    List.getD_eq_default _ _ (by simp; omega)
  have hmm := MatMul.run_prog (storeP s N K) hb (m := m) (n := 1) (p := 2 * K) (N := N) (K := K)
    h0 (by simp [storeP, bitsVal]) (by simp [storeP, bitsVal_append_one, h2])
    (by simp [storeP, h1]) (by simp [storeP, h2]) hm (by omega) hN hK
    (by simp [storeP, h3]) (by simp [storeP, length_zW h4]; ring)
  simp only [prog, run_seqs_cons, run_seqs_nil, hp, post, run_copy, run_clear]
  by_cases i3 : i.val = 3
  · rw [show i = 3 from Fin.ext i3]
    simp [hmm 5 (by decide), storeP]
  simp only [i3, ite_false]
  by_cases i4 : i.val = 4
  · rw [show i = 4 from Fin.ext i4]; simp
  by_cases i5 : i.val = 5
  · rw [show i = 5 from Fin.ext i5]; simp
  have hi' : i ≠ 3 := fun h => i3 (by rw [h]; rfl)
  have hi4 : i ≠ 4 := fun h => i4 (by rw [h]; rfl)
  have hi5 : i ≠ 5 := fun h => i5 (by rw [h]; rfl)
  rw [Function.update_of_ne hi5, Function.update_of_ne hi4, Function.update_of_ne hi',
    hmm i (by omega)]
  simp [i5]

theorem exactTime_prog_eq (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = []) {N K : ℕ}
    (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K) (hK : 0 < K)
    (h4 : (s 4).length = 2 * (N * K)) :
    exactTime prog s = exactTime pre s + exactTime MatMul.prog (storeP s N K) +
      exactTime post (run MatMul.prog (storeP s N K)) := by
  simp only [prog, seqs, exactTime_seq, run_seq, run_pre s hblank h1 h2 hK h4]
  omega

theorem noGrow_post : post.NoGrow := rfl

theorem cnt_post (M : ℕ) (t : Store 40) : cnt M post t = 3 * (2 * M + 3) := by
  simp only [post, seqs, cnt, Prim.pad]; ring

/-- The cells of the words of the product: `u`, the expansion and the result. -/
def sS (m N K : ℕ) : ℕ := m * (1 * (N * K)) + 2 * K * (1 * (N * K)) + m * (2 * K) * (N * K)

/-- **Upper bound on the time.** -/
theorem exactTime_prog_le (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = [])
    {m N K : ℕ} (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K)
    (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (h3 : (s 3).length = m * (N * K))
    (h4 : (s 4).length = 2 * (N * K)) (l0 : (s 0).length ≤ m) (l1 : (s 1).length ≤ N)
    (l2 : (s 2).length ≤ K) :
    exactTime prog s ≤ 7200 * (sS m N K + 3) * (sS m N K + 3) +
      2100 * (MatMul.wM K N 1 m (2 * K) * (sS m N K + 3)) +
      120 * ((N + 1) * ((K + 1) * ((K + 1) * (sS m N K + 3)))) + 6 * sS m N K + 21 := by
  set S := sS m N K with hS
  have hL : 1 ≤ N * K := Nat.mul_pos hN hK
  have a1 : m ≤ m * (N * K) := Nat.le_mul_of_pos_right m hL
  have a2 : N * K ≤ K * (N * K) := Nat.le_mul_of_pos_left _ hK
  have a3 : N ≤ N * K := Nat.le_mul_of_pos_right N hK
  have a4 : K ≤ N * K := Nat.le_mul_of_pos_left K hN
  have hSd : S = m * (N * K) + 2 * (K * (N * K)) + m * (2 * (K * (N * K))) := by
    rw [hS, sS]; ring
  have hms : maxLen s ≤ S + 2 := by
    refine (maxLen_le_iff _ _).mpr fun i => ?_
    by_cases h : 5 ≤ i.val
    · rw [hblank i h]; simp
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
  have tp := exactTime_pre_le s hblank h1 h2 hK hms (by omega) (by omega) (by omega)
  have hb : ∀ j : Fin 40, 7 ≤ j.val → storeP s N K j = [] := fun j hj =>
    List.getD_eq_default _ _ (by simp; omega)
  have hmP : maxLen (storeP s N K) ≤ S + 2 := by
    refine (maxLen_le_iff _ _).mpr fun i => ?_
    by_cases h : 7 ≤ i.val
    · rw [hb i h]; simp
    · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
      rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [storeP, length_zW h4] <;> omega
  have tm := MatMul.exactTime_prog_le (storeP s N K) hb (m := m) (n := 1) (p := 2 * K) (N := N)
    (K := K) h0 (by simp [storeP, bitsVal]) (by simp [storeP, bitsVal_append_one, h2])
    (by simp [storeP, h1]) (by simp [storeP, h2]) hm (by omega) hN hK
    (by simp [storeP, h3]) (by simp [storeP, length_zW h4]; ring) hmP (by omega) (by omega)
    (by omega) (by rw [hSd]; nlinarith)
  have mR := maxLen_run_le_add MatMul.prog (storeP s N K)
  have tq : exactTime post (run MatMul.prog (storeP s N K)) ≤
      3 * (2 * (S + 2 + exactTime MatMul.prog (storeP s N K)) + 3) :=
    (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_post _ (by omega))).trans
      (le_of_eq (cnt_post _ _))
  rw [exactTime_prog_eq s hblank h1 h2 hK h4]
  have e1 : 200 * (S + 2 + 1) * (S + 2 + 1) = 200 * ((S + 3) * (S + 3)) := by ring
  have e2 : 1000 * (S + 2 + 1) * (S + 2 + 1) = 1000 * ((S + 3) * (S + 3)) := by ring
  have e3 : 7200 * (S + 3) * (S + 3) = 7200 * ((S + 3) * (S + 3)) := by ring
  rw [e1] at tp
  rw [e2] at tm
  rw [e3]
  simp only [show S + 2 + 1 = S + 3 from rfl] at tp tm
  omega

/-- **Lower bound on the time**: that of the product. -/
theorem le_exactTime_prog (s : Store 40) (hblank : ∀ i : Fin 40, 5 ≤ i.val → s i = [])
    {m N K : ℕ} (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = N) (h2 : bitsVal (s 2) = K)
    (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) (h3 : (s 3).length = m * (N * K))
    (h4 : (s 4).length = 2 * (N * K)) :
    10 * (MatMul.wM K N 1 m (2 * K) * sS m N K) ≤ 3 * exactTime prog s := by
  have hb : ∀ j : Fin 40, 7 ≤ j.val → storeP s N K j = [] := fun j hj =>
    List.getD_eq_default _ _ (by simp; omega)
  have hl := MatMul.le_exactTime_prog (storeP s N K) hb (m := m) (n := 1) (p := 2 * K) (N := N)
    (K := K) h0 (by simp [storeP, bitsVal]) (by simp [storeP, bitsVal_append_one, h2])
    (by simp [storeP, h1]) (by simp [storeP, h2]) hm (by omega) hN hK
    (by simp [storeP, h3]) (by simp [storeP, length_zW h4]; ring)
  have e5 : (storeP s N K 5).length = m * (1 * (N * K)) := by simp [storeP, h3]
  have e6 : (storeP s N K 6).length = 2 * K * (1 * (N * K)) := by
    simp [storeP, length_zW h4]; ring
  rw [e5, e6] at hl
  rw [exactTime_prog_eq s hblank h1 h2 hK h4]
  unfold sS
  omega

end SigabaNeo.ComponentMachines.Scale
