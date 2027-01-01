import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.RingLoops
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Rep
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# A vector-matrix product of ring elements

A program on 40 tapes for `y_c = Σ_{a<m} x_a M_{a c}` over `ℤ_{2^K − 1}[X]/(X^N + 1)`, with ring
elements of `N` blocks of `K` bits (coefficient `0` first, blocks read modulo `2^K − 1`, results
canonical). The tapes `0`–`3` hold `m`, `n`, `N`, `K` in binary, `4` the word of `x` (`m` ring
elements) and `5` the word of `M` (`m × n` ring elements, row-major); every other tape is blank.

* `setU`: `W = 1^K`, `U = 1^N`, `Un = 1^n`, `Um = 1^m` (`unaryB`);
* `setK`: the masks and registers of the ring block (`RingMac`);
* `setZ`: zero words of `N K` and `n N K` cells and the counter `1^(n N)` (`rep`), the queue, the
  accumulators and the sources;
* `outer` (`RingLoops`): every ring element `c` of the queue gains `Σ_a x_a M_{a c}`;
* `canP`: the canonical representative of every block (`elemLoop` with `canonB`);
* `finP`: the result to tape `4`, every tape from `5` on cleared.

The result (`run_prog`) holds for `n, N, K > 0` and any `m`. The time is
`Θ((m n N K)² N + (n N K)²)` (`exactTime_prog_le`, `le_exactTime_prog`).
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic.VecMat

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines.RingArithmetic

/-! ### The program -/

/-- The unary parameters. -/
def setU : Prog 40 :=
  seqs (unaryB 3 35 36 11 37) [unaryB 2 35 36 20 37, unaryB 1 35 36 31 37, unaryB 0 35 36 33 37]

/-- The masks and registers. -/
def setK : Prog 40 :=
  seqs (.prim (.copy 16 11)) [.prim (.cons 16 false), .prim (.copy 12 16), setZero 12,
    .prim (.copy 13 12), .prim (.copy 14 12), .prim (.copy 15 12), .prim (.tail 15),
    .prim (.cons 15 true), .prim (.copy 17 12), .prim (.tail 17), .prim (.snoc 17 true),
    .prim (.copy 22 11), setZero 22]

/-- `D := D ++ b^(|S| |B|)` through the blank counter `C`, with `A` a copy of `S`. -/
def crep (A S B C D : Fin 40) (b : Bool) : Prog 40 := .seq (.prim (.copy A S)) (rep A B C D b)

/-- The final copies of the setup: the queue, the accumulators and the sources. -/
def setC : Prog 40 :=
  seqs (.prim (.copy 28 6)) [.prim (.copy 23 26), .prim (.copy 24 26), .prim (.copy 25 26),
    .prim (.copy 29 4), .prim (.copy 30 5)]

/-- The zero words, the counter of the canonical pass, the queue and the sources. -/
def setZ : Prog 40 :=
  seqs (crep 38 20 11 39 26 false) [crep 38 31 26 39 6 false, crep 38 31 20 39 7 true, setC]

/-- The canonical pass. -/
def canP : Prog 40 :=
  .seq (.prim (.copy 37 6)) (elemLoop 36 7 10 11 28 37 12 13 14 18 (canonB 12 14 17))

/-- The result to tape `4`, every tape from `5` on cleared. -/
def finP : Prog 40 :=
  seqs (.prim (.copy 4 28)) [.prim (.clear 5), .prim (.clear 6), .prim (.clear 7),
    .prim (.clear 8), .prim (.clear 9), .prim (.clear 10), .prim (.clear 11), .prim (.clear 12),
    .prim (.clear 13), .prim (.clear 14), .prim (.clear 15), .prim (.clear 16), .prim (.clear 17),
    .prim (.clear 18), .prim (.clear 19), .prim (.clear 20), .prim (.clear 21), .prim (.clear 22),
    .prim (.clear 23), .prim (.clear 24), .prim (.clear 25), .prim (.clear 26), .prim (.clear 27),
    .prim (.clear 28), .prim (.clear 29), .prim (.clear 30), .prim (.clear 31), .prim (.clear 32),
    .prim (.clear 33), .prim (.clear 34), .prim (.clear 35), .prim (.clear 36), .prim (.clear 37),
    .prim (.clear 38), .prim (.clear 39)]

/-- The whole program. -/
def prog : Prog 40 := seqs setU [setK, setZ, outer, canP, finP]

/-! ### The setup -/

/-- The store after `setU`. -/
def storeU (s : Store 40) (m n N K : ℕ) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update s 11
    (List.replicate K true)) 20 (List.replicate N true)) 31 (List.replicate n true)) 33
    (List.replicate m true)

theorem run_setU (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) :
    run setU s = storeU s (bitsVal (s 0)) (bitsVal (s 1)) (bitsVal (s 2)) (bitsVal (s 3)) := by
  have b := fun (i : Fin 40) (h : 6 ≤ i.val) => hblank i h
  have u := fun (src dst : Fin 40) (t : Store 40) (h1 : src ≠ 35) (h2 : src ≠ 36)
      (h3 : src ≠ dst) (h4 : src ≠ 37) (h6 : (35 : Fin 40) ≠ dst) (h8 : (36 : Fin 40) ≠ dst)
      (h10 : dst ≠ 37) (r : t 35 = []) (c : t 36 = []) (d : t dst = []) (e : t 37 = []) =>
    run_unaryB (src := src) (rem := 35) (cnt := 36) (dst := dst) (tmp := 37) h1 h2 h3 h4
      (by decide) h6 (by decide) h8 (by decide) h10 t r c d e
  simp only [setU, run_seqs_cons, run_seqs_nil]
  rw [u 3 11 s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (b 35 (by decide)) (b 36 (by decide)) (b 11 (by decide)) (b 37 (by decide))]
  rw [u 2 20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 35 (by decide)]) (by simp [b 36 (by decide)]) (by simp [b 20 (by decide)])
    (by simp [b 37 (by decide)])]
  rw [u 1 31 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 35 (by decide)]) (by simp [b 36 (by decide)]) (by simp [b 31 (by decide)])
    (by simp [b 37 (by decide)])]
  rw [u 0 33 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 35 (by decide)]) (by simp [b 36 (by decide)]) (by simp [b 33 (by decide)])
    (by simp [b 37 (by decide)])]
  simp [storeU]

/-- The store after `setK`. -/
def storeK (K : ℕ) (t : Store 40) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update t 16 (lowM K)) 12 (wide K 0)) 13 (wide K 0)) 14
    (wide K 0)) 15 (topM K)) 17 (oneM K)) 22 (List.replicate K false)

theorem run_setK (K : ℕ) (t : Store 40) (h11 : t 11 = List.replicate K true) :
    run setK t = storeK K t := by
  funext i
  fin_cases i <;> simp [setK, run_seqs_cons, run_seqs_nil, run_prim, run_setZero, Prim.apply,
    storeK, Function.update_apply, h11, lowM, topM, oneM, wide_zero, List.replicate_succ]

/-- The store after `setZ`. -/
def storeZ (n N K : ℕ) (t : Store 40) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update t
    26 (List.replicate (N * K) false)) 6 (List.replicate (n * (N * K)) false)) 7
    (List.replicate (n * N) true)) 28 (List.replicate (n * (N * K)) false)) 23
    (List.replicate (N * K) false)) 24 (List.replicate (N * K) false)) 25
    (List.replicate (N * K) false)) 29 (t 4)) 30 (t 5)) 38 []

theorem run_setZ {n N K : ℕ} (t : Store 40) (h6 : t 6 = []) (h7 : t 7 = []) (h26 : t 26 = [])
    (h39 : t 39 = []) (h11 : t 11 = List.replicate K true) (h20 : t 20 = List.replicate N true)
    (h31 : t 31 = List.replicate n true) :
    run setZ t = storeZ n N K t := by
  set T1 := Function.update t 26 (List.replicate (N * K) false)
  have e1 : run (rep 38 11 39 26 false) (Function.update t 38 (t 20)) =
      Function.update T1 38 [] := by
    rw [run_rep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false _
      (by simp [h39])]
    simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, h20, h11, h26, List.length_replicate, List.nil_append,
      Function.update_idem, T1]
    funext i
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; contradiction)
  set T2 := Function.update T1 6 (List.replicate (n * (N * K)) false)
  have e2 : run (rep 38 26 39 6 false) (Function.update (Function.update T1 38 []) 38 (T1 31)) =
      Function.update T2 38 [] := by
    rw [Function.update_idem, run_rep (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) false _ (by simp [T1, h39])]
    simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, T1, h31, h6, List.length_replicate, List.nil_append,
      Function.update_idem, T2]
    funext i
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; contradiction)
  set T3 := Function.update T2 7 (List.replicate (n * N) true)
  have e3 : run (rep 38 20 39 7 true) (Function.update (Function.update T2 38 []) 38 (T2 31)) =
      Function.update T3 38 [] := by
    rw [Function.update_idem, run_rep (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) true _ (by simp [T2, T1, h39])]
    simp only [Function.update_self, ne_eq, Fin.reduceEq, not_false_eq_true,
      Function.update_of_ne, T2, T1, h31, h20, h7, List.length_replicate, List.nil_append,
      Function.update_idem, T3]
    funext i
    simp only [Function.update_apply]
    split_ifs <;> first | rfl | (subst_vars; contradiction)
  have f31 : ∀ T : Store 40, (Function.update T 38 []) 31 = T 31 := fun T =>
    Function.update_of_ne (by decide) _ _
  simp only [setZ, setC, crep, run_seqs_cons, run_seqs_nil, run_seq, run_copy]
  rw [e1, f31, e2, f31, e3]
  funext i
  fin_cases i <;> simp [storeZ, T3, T2, T1]

/-- The store before the loops. -/
def storeS (s : Store 40) (m n N K : ℕ) : Store 40 := storeZ n N K (storeK K (storeU s m n N K))

theorem run_setup (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) {m n N K : ℕ}
    (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = N)
    (h3 : bitsVal (s 3) = K) :
    run (seqs setU [setK, setZ]) s = storeS s m n N K := by
  simp only [run_seqs_cons, run_seqs_nil]
  rw [run_setU s hblank, h0, h1, h2, h3, run_setK K _ (by simp [storeU])]
  rw [run_setZ (n := n) (N := N) (K := K) _ (by simp [storeK, storeU, hblank 6 (by decide)])
    (by simp [storeK, storeU, hblank 7 (by decide)]) (by simp [storeK, storeU, hblank 26 (by decide)])
    (by simp [storeK, storeU, hblank 39 (by decide)]) (by simp [storeK, storeU])
    (by simp [storeK, storeU]) (by simp [storeK, storeU])]
  rfl

theorem qPre_storeS (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) {m n N K : ℕ}
    (hN : 0 < N) (hK : 0 < K) : QPre K N (storeS s m n N K) := by
  refine ⟨hK, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [storeS, storeZ, storeK, storeU, hblank 10 (by decide), hblank 18 (by decide),
      hblank 19 (by decide), hblank 21 (by decide), hblank 27 (by decide)]

/-! ### The loops and the canonical pass -/

theorem run_outer_nil (s : Store 40) (h33 : s 33 = []) (h34 : s 34 = []) : run outer s = s := by
  have := run_cloop 34 33 oBody (fun _ => s) s rfl (by simp [h34]) (by simp [h33])
  rw [outer, this]

/-- The queue after the loops. -/
def yF (m n N K : ℕ) (X Mw : List Bool) : List Bool :=
  oY K N (N * K) n X Mw (List.replicate (n * (N * K)) false) m

theorem run_outer_S (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) {m n N K : ℕ}
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (h4 : (s 4).length = m * (N * K))
    (h5 : (s 5).length = m * (n * (N * K))) :
    run outer (storeS s m n N K) =
      Function.update (storeS s m n N K) 28 (yF m n N K (s 4) (s 5)) := by
  rcases Nat.eq_zero_or_pos m with hm | hm
  · subst hm
    rw [run_outer_nil _ (by simp [storeS, storeZ, storeK, storeU])
      (by simp [storeS, storeZ, storeK, storeU, hblank 34 (by decide)])]
    have e : storeS s 0 n N K 28 = yF 0 n N K (s 4) (s 5) := by
      simp [storeS, storeZ, yF, oY]
    rw [← e, Function.update_eq_self]
  · rw [run_outer rfl (qPre_storeS s hblank hN hK) hn hm (by simp [storeS, storeZ])
      (by simp [storeS, storeZ]) (by simp [storeS, storeZ]) (by simp [storeS, storeZ, storeK, storeU, h4])
      (by simp [storeS, storeZ, storeK, storeU, h5])
      (by simp [storeS, storeZ, storeK, storeU])
      (by simp [storeS, storeZ, storeK, storeU, hblank 32 (by decide)])
      (by simp [storeS, storeZ, storeK, storeU])
      (by simp [storeS, storeZ, storeK, storeU, hblank 34 (by decide)])]
    have e4 : storeS s m n N K 29 = s 4 := by simp [storeS, storeZ, storeK, storeU]
    have e5 : storeS s m n N K 30 = s 5 := by simp [storeS, storeZ, storeK, storeU]
    have e28 : storeS s m n N K 28 = List.replicate (n * (N * K)) false := by
      simp [storeS, storeZ]
    rw [e4, e5, e28]; rfl

theorem length_yF {m n N K : ℕ} (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) {X Mw : List Bool}
    (hX : X.length = m * (N * K)) (hM : Mw.length = m * (n * (N * K))) :
    (yF m n N K X Mw).length = n * (N * K) :=
  (decW_oY hK hN rfl (by simp) hX hM hn m le_rfl).1

/-- The store before the canonical pass. -/
def storeL (s : Store 40) (m n N K : ℕ) : Store 40 :=
  Function.update (storeS s m n N K) 28 (yF m n N K (s 4) (s 5))

theorem run_canP (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) {m n N K : ℕ}
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (h4 : (s 4).length = m * (N * K))
    (h5 : (s 5).length = m * (n * (N * K))) :
    run canP (storeL s m n N K) 28 = (List.range (n * N)).flatMap fun e =>
      Component.bitsBE K (canonV K (blk K e (yF m n N K (s 4) (s 5)))) := by
  have hyl := length_yF hn hN hK h4 h5
  set t := Function.update (storeL s m n N K) 37 (storeL s m n N K 6)
  have tv : ∀ i : Fin 40, i ≠ 28 → i ≠ 37 → t i = storeS s m n N K i := fun i a b => by
    simp [t, storeL, a, b]
  have t28 : t 28 = yF m n N K (s 4) (s 5) := by simp [t, storeL]
  have t37 : t 37 = List.replicate (n * (N * K)) false := by
    simp [t, storeL, storeS, storeZ]
  have hE : 0 < n * N := Nat.mul_pos hn hN
  have hl := run_elemLoop (Ce := 36) (U := 7) (Cw := 10) (W := 11) (Q := 28) (S := 37) (P := 12)
    (B := 13) (D := 14) (f := 18) (op := canonB 12 14 17) (by decide) (K := K) hE
    (F := fun v _ => canonV K v) (dv := fun v _ => wide K (v + 1))
    (fun v b hv _ => lt_of_le_of_lt (Pointwise.canonV_le K v) hv) (fun v b => by simp) t
    (fun u v b hv _ hfr hP _ => run_canonB (by decide) (by decide) (by decide) hv u hP (by
      rw [hfr 17 (by decide) (by decide) (by decide) (by decide) (by decide),
        tv 17 (by decide) (by decide)]
      simp [storeS, storeZ, storeK]))
    (by rw [tv 36 (by decide) (by decide)]; simp [storeS, storeZ, storeK, storeU, hblank 36 (by decide)])
    (by rw [tv 10 (by decide) (by decide)]; simp [storeS, storeZ, storeK, storeU, hblank 10 (by decide)])
    (by rw [tv 18 (by decide) (by decide)]; simp [storeS, storeZ, storeK, storeU, hblank 18 (by decide)])
    (by rw [tv 11 (by decide) (by decide)]; simp [storeS, storeZ, storeK, storeU])
    (by rw [tv 7 (by decide) (by decide)]; simp [storeS, storeZ])
    (by rw [t28, hyl]; ring) (by rw [t37]; simp; ring)
    (by rw [tv 12 (by decide) (by decide)]; simp [storeS, storeZ, storeK])
    (by rw [tv 13 (by decide) (by decide)]; simp [storeS, storeZ, storeK])
    (by rw [tv 14 (by decide) (by decide)]; simp [storeS, storeZ, storeK])
  simp only [canP, run_seq, run_copy]
  rw [hl, t28]
  simp

theorem run_finP (t : Store 40) (i : Fin 40) (hi : 4 ≤ i.val) :
    run finP t i = if i.val = 4 then t 28 else [] := by
  fin_cases i <;> simp_all [finP, run_seqs_cons, run_seqs_nil]

/-- **The run**: tape `4` holds the canonical blocks of the queue, every tape from `5` on is
blank. -/
theorem run_prog (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) {m n N K : ℕ}
    (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = N)
    (h3 : bitsVal (s 3) = K) (hn : 0 < n) (hN : 0 < N) (hK : 0 < K)
    (h4 : (s 4).length = m * (N * K)) (h5 : (s 5).length = m * (n * (N * K)))
    (i : Fin 40) (hi : 4 ≤ i.val) :
    run prog s i = if i.val = 4 then (List.range (n * N)).flatMap (fun e =>
      Component.bitsBE K (canonV K (blk K e (yF m n N K (s 4) (s 5))))) else [] := by
  have hs := run_setup s hblank h0 h1 h2 h3
  simp only [run_seqs_cons, run_seqs_nil] at hs
  simp only [prog, run_seqs_cons, run_seqs_nil, hs, run_outer_S s hblank hn hN hK h4 h5,
    run_finP _ i hi]
  split_ifs
  · exact run_canP s hblank hn hN hK h4 h5
  · rfl

/-! ### Values -/

open SigabaNeo.Lattices.Algo.NegaG in
theorem blk_blkW {K N : ℕ} (w : List Bool) {c i : ℕ} (hi : i < N) :
    blk K i (blkW (N * K) c w) = blk K (c * N + i) w := by
  have h1 : i * K + K ≤ N * K := by
    have := Nat.mul_le_mul_right K (show i + 1 ≤ N by omega); rw [Nat.succ_mul] at this
    exact this
  simp only [blk, blkW, List.drop_take, List.take_take, List.drop_drop]
  rw [Nat.min_eq_left (by omega), show c * (N * K) + i * K = (c * N + i) * K by ring]

open SigabaNeo.Lattices.Algo.NegaG in
/-- **The value of the queue**: block `i` of ring element `c` is coefficient `i` of
`Σ_a x_a M_{a c}`. -/
theorem cast_blk_yF {m n N K : ℕ} (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) {X Mw : List Bool}
    (hX : X.length = m * (N * K)) (hM : Mw.length = m * (n * (N * K))) {c i : ℕ} (hc : c < n)
    (hi : i < N) :
    ((blk K (c * N + i) (yF m n N K X Mw) : ℕ) : ZMod (2 ^ K - 1)) =
      coefG (∑ a ∈ Finset.range m, decW N K (blkW (N * K) a X) *
        decW N K (blkW (N * K) (a * n + c) Mw)) i := by
  obtain ⟨-, h⟩ := decW_oY hK hN rfl (q := List.replicate (n * (N * K)) false) (by simp) hX hM hc
    m le_rfl
  have hz : decW N K (blkW (N * K) c (List.replicate (n * (N * K)) false)) = 0 := by
    refine ext_coefG fun j hj => ?_
    rw [coefG_decW _ hj, coefG_zero]
    simp [blk, blkW, List.drop_replicate, List.take_replicate, bitsVal_replicate_false]
  rw [← blk_blkW _ hi, ← coefG_decW _ hi, yF, h, hz, zero_add]

/-! ### Bounds on the step counts of the loops -/

section Counts

variable (M K N n m : ℕ)

theorem cRound_le (hK : 1 ≤ K) (hN : 1 ≤ N) : cRound M K N ≤ 170 * (N * K) * (M + 1) := by
  have h1 : cBody M K (2 * M + 4 + K * (30 * M + 50)) ≤ 105 * K * (M + 1) := by
    simp only [cBody]; nlinarith
  have a1 : N * (M + 1) ≤ N * K * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right N hK)
  have a2 : K * (M + 1) ≤ N * K * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left K hN)
  have a3 : M + 1 ≤ K * (M + 1) := Nat.le_mul_of_pos_left _ hK
  have h2 : cElem M K N (2 * M + 4 + K * (30 * M + 50)) ≤ 142 * (N * K) * (M + 1) := by
    simp only [cElem]
    have := Nat.mul_le_mul_left N h1
    have e : N * (105 * K * (M + 1)) = 105 * (N * K * (M + 1)) := by ring
    rw [e] at this
    nlinarith
  simp only [cRound]
  nlinarith

theorem cO_le (hK : 1 ≤ K) (hN : 1 ≤ N) (hn : 1 ≤ n) :
    cO M K N (N * K) n m ≤ 4 * (M + 1) + 300 * (m * (n * (N * (N * K)))) * (M + 1) := by
  have h1 := cRound_le M K N hK hN
  have a1 : M + 1 ≤ N * K * (M + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have a2 : N * K * (M + 1) ≤ N * (N * K) * (M + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hN)
  have h2 : cRmac M K N ≤ 181 * (N * (N * K)) * (M + 1) := by
    simp only [cRmac]
    have := Nat.mul_le_mul_left N h1
    have e : N * (170 * (N * K) * (M + 1)) = 170 * (N * (N * K) * (M + 1)) := by ring
    rw [e] at this
    have a3 : N * (M + 1) ≤ N * (N * K) * (M + 1) := by nlinarith
    nlinarith
  have h3 : cQ M K N (N * K) ≤ 228 * (N * (N * K)) * (M + 1) := by
    simp only [cQ]; nlinarith
  have h4 : cI M K N (N * K) n ≤ 261 * (n * (N * (N * K))) * (M + 1) := by
    simp only [cI]
    have := Nat.mul_le_mul_left n h3
    have e : n * (228 * (N * (N * K)) * (M + 1)) = 228 * (n * (N * (N * K)) * (M + 1)) := by ring
    rw [e] at this
    have a3 : N * (N * K) * (M + 1) ≤ n * (N * (N * K)) * (M + 1) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn)
    have a4 : n * (M + 1) ≤ n * (N * (N * K)) * (M + 1) := by
      rw [Nat.mul_assoc]
      exact Nat.mul_le_mul_left n (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega)
        (Nat.mul_pos (by omega) (by omega))))
    nlinarith
  simp only [cO]
  have := Nat.mul_le_mul_left m h4
  have e : m * (261 * (n * (N * (N * K))) * (M + 1)) =
      261 * (m * (n * (N * (N * K))) * (M + 1)) := by ring
  rw [e] at this
  have a3 : m * (N * K * (M + 1)) ≤ m * (n * (N * (N * K))) * (M + 1) := by
    rw [Nat.mul_assoc m]
    refine Nat.mul_le_mul_left m ?_
    calc N * K * (M + 1) ≤ N * (N * K) * (M + 1) := a2
      _ ≤ n * (N * (N * K)) * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hn)
  have a4 : m * (M + 1) ≤ m * (N * K * (M + 1)) := Nat.mul_le_mul_left m a1
  have a5 : m ≤ m * (M + 1) := Nat.le_mul_of_pos_right m (by omega)
  have e2 : m * (2 * M + 4 + (2 * M + 4 + N * K * (6 * M + 12) + cI M K N (N * K) n +
      (2 * M + 3))) = m * cI M K N (N * K) n + 6 * (m * (N * K * (M + 1))) +
        6 * (m * (N * K)) + 6 * (m * (M + 1)) + 5 * m := by ring
  have a6 : m * (N * K) ≤ m * (N * K * (M + 1)) :=
    Nat.mul_le_mul_left m (Nat.le_mul_of_pos_right _ (by omega))
  have e3 : 300 * (m * (n * (N * (N * K)))) * (M + 1) =
      300 * (m * (n * (N * (N * K))) * (M + 1)) := by ring
  rw [e2, e3]
  omega

theorem le_cO : 18 * (m * (n * (N * (N * K)))) * M ≤ cO M K N (N * K) n m := by
  have h1 : 18 * K * M ≤ cBody M K (2 * M + 4 + K * (30 * M + 50)) := by
    simp only [cBody]; nlinarith
  have h2 : 18 * (N * K) * M ≤ cRound M K N := by
    simp only [cRound, cElem]
    have := Nat.mul_le_mul_left N h1
    have e : N * (18 * K * M) = 18 * (N * K) * M := by ring
    rw [e] at this
    have : N * cBody M K (2 * M + 4 + K * (30 * M + 50)) ≤
        N * (2 * M + 4 + cBody M K (2 * M + 4 + K * (30 * M + 50))) :=
      Nat.mul_le_mul_left N (by omega)
    omega
  have h3 : 18 * (N * (N * K)) * M ≤ cQ M K N (N * K) := by
    simp only [cQ, cRmac]
    have := Nat.mul_le_mul_left N h2
    have e : N * (18 * (N * K) * M) = 18 * (N * (N * K)) * M := by ring
    rw [e] at this
    have : N * cRound M K N ≤ N * (2 * M + 4 + cRound M K N) := Nat.mul_le_mul_left N (by omega)
    omega
  have h4 : 18 * (n * (N * (N * K))) * M ≤ cI M K N (N * K) n := by
    simp only [cI]
    have := Nat.mul_le_mul_left n h3
    have e : n * (18 * (N * (N * K)) * M) = 18 * (n * (N * (N * K))) * M := by ring
    rw [e] at this
    have : n * cQ M K N (N * K) ≤ n * (2 * M + 4 + cQ M K N (N * K)) :=
      Nat.mul_le_mul_left n (by omega)
    omega
  simp only [cO]
  have := Nat.mul_le_mul_left m h4
  have e : m * (18 * (n * (N * (N * K))) * M) = 18 * (m * (n * (N * (N * K)))) * M := by ring
  rw [e] at this
  have : m * cI M K N (N * K) n ≤ m * (2 * M + 4 + (2 * M + 4 + N * K * (6 * M + 12) +
      cI M K N (N * K) n + (2 * M + 3))) := Nat.mul_le_mul_left m (by omega)
  omega

end Counts

/-! ### The time of the phases -/

theorem exactTime_unaryB_le {src dst : Fin 40} (h1 : src ≠ 35) (h2 : src ≠ 36) (h3 : src ≠ dst)
    (h4 : src ≠ 37) (h6 : (35 : Fin 40) ≠ dst) (h8 : (36 : Fin 40) ≠ dst) (h10 : dst ≠ 37)
    (t : Store 40) (r : t 35 = []) (c : t 36 = []) (d : t dst = []) (e : t 37 = []) {M : ℕ}
    (hM : maxLen t ≤ M) (hv : bitsVal (t src) ≤ M) :
    exactTime (unaryB src 35 36 dst 37) t ≤ 20 * (2 * M + 1) * (M + 1) := by
  refine (exactTime_le_cnt _ _ (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8
    (by decide) h10 t r c d e hM hv)).trans ((cnt_unaryB_le h1 h2 h3 h4 (by decide) h6
    (by decide) h8 (by decide) h10 t r c d e M).trans ?_)
  have := (length_le_maxLen t src).trans hM
  have : (t src).length + bitsVal (t src) + 1 ≤ 2 * M + 1 := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)

theorem exactTime_setU_le (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = []) {M : ℕ}
    (hs : maxLen s ≤ M) (h0 : bitsVal (s 0) ≤ M) (h1 : bitsVal (s 1) ≤ M)
    (h2 : bitsVal (s 2) ≤ M) (h3 : bitsVal (s 3) ≤ M) :
    exactTime setU s ≤ 80 * (2 * M + 1) * (M + 1) := by
  have b := fun (i : Fin 40) (h : 6 ≤ i.val) => hblank i h
  set s1 := Function.update s 11 (List.replicate (bitsVal (s 3)) true)
  set s2 := Function.update s1 20 (List.replicate (bitsVal (s 2)) true)
  set s3 := Function.update s2 31 (List.replicate (bitsVal (s 1)) true)
  have r1 : run (unaryB 3 35 36 11 37) s = s1 := run_unaryB (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) s
    (b 35 (by decide)) (b 36 (by decide)) (b 11 (by decide)) (b 37 (by decide))
  have r2 : run (unaryB 2 35 36 20 37) s1 = s2 := by
    have := run_unaryB (src := 2) (rem := 35) (cnt := 36) (dst := 20) (tmp := 37) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s1 (by simp [s1, b 35 (by decide)]) (by simp [s1, b 36 (by decide)])
      (by simp [s1, b 20 (by decide)]) (by simp [s1, b 37 (by decide)])
    rw [this]; simp [s2, s1]
  have r3 : run (unaryB 1 35 36 31 37) s2 = s3 := by
    have := run_unaryB (src := 1) (rem := 35) (cnt := 36) (dst := 31) (tmp := 37) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) s2 (by simp [s2, s1, b 35 (by decide)])
      (by simp [s2, s1, b 36 (by decide)]) (by simp [s2, s1, b 31 (by decide)])
      (by simp [s2, s1, b 37 (by decide)])
    rw [this]; simp [s3, s2, s1]
  have m1 : maxLen s1 ≤ M := maxLen_update_le _ _ _ hs (by simp; omega)
  have m2 : maxLen s2 ≤ M := maxLen_update_le _ _ _ m1 (by simp; omega)
  have m3 : maxLen s3 ≤ M := maxLen_update_le _ _ _ m2 (by simp; omega)
  simp only [setU, seqs, exactTime_seq]
  rw [r1, r2, r3]
  have t1 := exactTime_unaryB_le (src := 3) (dst := 11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s (b 35 (by decide)) (b 36 (by decide))
    (b 11 (by decide)) (b 37 (by decide)) hs h3
  have t2 := exactTime_unaryB_le (src := 2) (dst := 20) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s1 (by simp [s1, b 35 (by decide)])
    (by simp [s1, b 36 (by decide)]) (by simp [s1, b 20 (by decide)])
    (by simp [s1, b 37 (by decide)]) m1 (by simpa [s1] using h2)
  have t3 := exactTime_unaryB_le (src := 1) (dst := 31) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s2 (by simp [s2, s1, b 35 (by decide)])
    (by simp [s2, s1, b 36 (by decide)]) (by simp [s2, s1, b 31 (by decide)])
    (by simp [s2, s1, b 37 (by decide)]) m2 (by simpa [s2, s1] using h1)
  have t4 := exactTime_unaryB_le (src := 0) (dst := 33) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s3 (by simp [s3, s2, s1, b 35 (by decide)])
    (by simp [s3, s2, s1, b 36 (by decide)]) (by simp [s3, s2, s1, b 33 (by decide)])
    (by simp [s3, s2, s1, b 37 (by decide)]) m3 (by simpa [s3, s2, s1] using h0)
  have : 80 * (2 * M + 1) * (M + 1) = 4 * (20 * (2 * M + 1) * (M + 1)) := by ring
  omega

theorem exactTime_setK_le (t : Store 40) {M : ℕ} (ht : maxLen t ≤ M) :
    exactTime setK t ≤ 200 * (M + 1) := by
  refine (exactTime_le_timeBound _ (show setK.CoinFree from rfl) M t ht).trans ?_
  simp only [setK, seqs, timeBound, lenBound, Prim.pad, Prim.grow, setZero]
  omega

theorem run_crep {A S B C D : Fin 40} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D) (hBC : B ≠ C)
    (hBD : B ≠ D) (hCD : C ≠ D) (b : Bool) (t : Store 40) (hC : t C = []) :
    run (crep A S B C D b) t = Function.update (Function.update t D
      (t D ++ List.replicate ((t S).length * (t B).length) b)) A [] := by
  rw [crep, run_seq, run_copy, run_rep hAB hAC hAD hBC hBD hCD b _
    (by rw [Function.update_of_ne hAC.symm, hC])]
  simp only [Function.update_self, Function.update_of_ne hAB.symm, Function.update_of_ne hAD.symm,
    Function.update_idem]
  funext i
  simp only [Function.update_apply]
  split_ifs <;> first | rfl | (subst_vars; contradiction)

theorem exactTime_crep_le {A S B C D : Fin 40} (hAB : A ≠ B) (hAC : A ≠ C) (hAD : A ≠ D)
    (hBC : B ≠ C) (hBD : B ≠ D) (hCD : C ≠ D) (b : Bool) (t : Store 40) (hC : t C = []) {M : ℕ}
    (hM : maxLen t ≤ M) (hD : (t D).length + (t S).length * (t B).length ≤ M) :
    exactTime (crep A S B C D b) t ≤ 20 * (M + 1) * (M + 1) := by
  have hS := (length_le_maxLen t S).trans hM
  set u := Function.update t A (t S)
  have uA : u A = t S := by simp [u]
  have uB : u B = t B := by simp [u, Function.update_of_ne hAB.symm]
  have uC : u C = [] := by simp [u, Function.update_of_ne hAC.symm, hC]
  have uD : u D = t D := by simp [u, Function.update_of_ne hAD.symm]
  have hu : maxLen u ≤ M := maxLen_update_le _ _ _ hM hS
  have e : exactTime (crep A S B C D b) t = exactTime (.prim (.copy A S)) t +
      exactTime (rep A B C D b) u := rfl
  rw [e]
  have t1 : exactTime (Prog.prim (Prim.copy A S)) t ≤ 2 * M + 3 := by
    simp only [exactTime, Prim.pad]; omega
  have t2 := (exactTime_le_cnt _ _ (maxLe_rep hAB hAC hAD hBC hBD hCD b u uC hu
    (by rw [uA, uB, uD]; exact hD))).trans (le_of_eq (cnt_rep hAB hAC hAD hBC hBD hCD b M u uC))
  rw [uA, uB] at t2
  have i1 := ite_nil_le (t B) (4 * M + 9)
  have i2 := ite_nil_le (t S) (2 * M + 4 + (2 * M + 3 + (1 + if t B = [] then 1 else
    (t B).length * (4 * M + 9))))
  have i3 : (t S).length * (2 * M + 4 + (2 * M + 3 + (1 + if t B = [] then 1 else
      (t B).length * (4 * M + 9)))) ≤ (t S).length * (4 * M + 9) +
        (t S).length * (t B).length * (4 * M + 9) := by
    have := Nat.mul_le_mul_left (t S).length (show 2 * M + 4 + (2 * M + 3 + (1 + if t B = [] then 1
      else (t B).length * (4 * M + 9))) ≤ 4 * M + 9 + (t B).length * (4 * M + 9) by omega)
    exact this.trans (le_of_eq (by ring))
  have i4 : (t S).length * (4 * M + 9) ≤ M * (4 * M + 9) := Nat.mul_le_mul_right _ hS
  have i5 : (t S).length * (t B).length * (4 * M + 9) ≤ M * (4 * M + 9) :=
    Nat.mul_le_mul_right _ (by omega)
  nlinarith

theorem noGrow_setC : setC.NoGrow := rfl
theorem noGrow_canP : canP.NoGrow := rfl
theorem noGrow_finP : finP.NoGrow := rfl
theorem coinFree_canP : canP.CoinFree := rfl

theorem cnt_setC (M : ℕ) (t : Store 40) : cnt M setC t = 6 * (2 * M + 3) := by
  simp only [setC, seqs, cnt, Prim.pad]; ring

theorem cnt_finP (M : ℕ) (t : Store 40) : cnt M finP t = 36 * (2 * M + 3) := by
  simp only [finP, seqs, cnt, Prim.pad]; ring

theorem cnt_outer_nil (M : ℕ) (t : Store 40) (h33 : t 33 = []) :
    cnt M outer t = 2 * M + 5 := by
  simp [outer, cloop, cnt, Prim.pad, h33]

theorem exactTime_setZ_le (t : Store 40) {n N K M : ℕ} (h6 : t 6 = []) (h7 : t 7 = [])
    (h26 : t 26 = []) (h38 : t 38 = []) (h39 : t 39 = []) (h11 : (t 11).length = K)
    (h20 : (t 20).length = N) (h31 : (t 31).length = n) (hM : maxLen t ≤ M)
    (hZ : n * (N * K) ≤ M) (hn : 0 < n) (hK : 0 < K) :
    exactTime setZ t ≤ 60 * (M + 1) * (M + 1) + 6 * (2 * M + 3) := by
  have hNK : N * K ≤ M := le_trans (Nat.le_mul_of_pos_left _ hn) hZ
  have hnN : n * N ≤ M := le_trans (Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right N hK)) hZ
  set z1 := Function.update (Function.update t 26 (List.replicate (N * K) false)) 38 []
  set z2 := Function.update (Function.update z1 6 (List.replicate (n * (N * K)) false)) 38 []
  set z3 := Function.update (Function.update z2 7 (List.replicate (n * N) true)) 38 []
  have r1 : run (crep 38 20 11 39 26 false) t = z1 := by
    rw [run_crep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false t
      h39, h26, h20, h11, List.nil_append]
  have r2 : run (crep 38 31 26 39 6 false) z1 = z2 := by
    rw [run_crep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false z1
      (by simp [z1, h39])]
    simp [z2, z1, h6, h31]
  have r3 : run (crep 38 31 20 39 7 true) z2 = z3 := by
    rw [run_crep (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) true z2
      (by simp [z2, z1, h39])]
    simp [z3, z2, z1, h7, h31, h20]
  have m1 : maxLen z1 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hM (by simp; omega))
    (by simp)
  have m2 : maxLen z2 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m1 (by simp; omega))
    (by simp)
  have m3 : maxLen z3 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m2 (by simp; omega))
    (by simp)
  simp only [setZ, seqs, exactTime_seq]
  rw [r1, r2, r3]
  have t1 := exactTime_crep_le (A := 38) (S := 20) (B := 11) (C := 39) (D := 26) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) false t h39 hM
    (by rw [h26, h20, h11]; simpa using hNK)
  have t2 := exactTime_crep_le (A := 38) (S := 31) (B := 26) (C := 39) (D := 6) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) false z1 (by simp [z1, h39]) m1
    (by simp [z1, h6, h31]; omega)
  have t3 := exactTime_crep_le (A := 38) (S := 31) (B := 20) (C := 39) (D := 7) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) true z2 (by simp [z2, z1, h39]) m2
    (by simp [z2, z1, h7, h31, h20]; omega)
  have t4 := (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_setC _ m3)).trans
    (le_of_eq (cnt_setC M z3))
  have : 60 * (M + 1) * (M + 1) = 3 * (20 * (M + 1) * (M + 1)) := by ring
  omega

theorem cnt_canonB (M : ℕ) (t : Store 40) : cnt M (canonB 12 14 17 : Prog 40) t = 3 * (2 * M + 3) + 1 := by
  simp only [canonB, add, setZero, cnt, Prim.pad, ite_self]; ring

theorem cnt_canP (M : ℕ) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (t : Store 40)
    (h11 : (t 11).length = K) (h7 : (t 7).length = E) :
    cnt M canP t = 2 * M + 3 + cElem M K E (3 * (2 * M + 3) + 1) := by
  have e : cnt M canP t = 2 * M + 3 + cnt M (elemLoop 36 7 10 11 28 37 12 13 14 18
      (canonB 12 14 17)) (Function.update t 37 (t 6)) := by
    simp only [canP, cnt, run_copy, Prim.pad, Nat.add_zero]
  rw [e, cnt_elemLoop M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (preserves_of_preservesB rfl)
    (show (canonB 12 14 17 : Prog 40).CoinFree from rfl) _ (by simpa using h11) hK
    (by simpa using h7) hE (fun u _ => cnt_canonB M u)]

theorem cElem_le (M K E : ℕ) (hK : 1 ≤ K) (hE : 1 ≤ E) :
    cElem M K E (3 * (2 * M + 3) + 1) ≤ 100 * (E * K) * (M + 1) := by
  simp only [cElem, cBody]
  have a1 : E * (M + 1) ≤ E * K * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right E hK)
  have a2 : K * (M + 1) ≤ E * K * (M + 1) := Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left K hE)
  have a3 : M + 1 ≤ E * K * (M + 1) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hE hK)
  nlinarith

theorem le_cElem (M K E : ℕ) : 18 * (E * K) * M ≤ cElem M K E (3 * (2 * M + 3) + 1) := by
  simp only [cElem, cBody]
  have : E * (K * (18 * M + 33)) ≤ E * (2 * M + 4 + (10 * M + 18 + K * (18 * M + 33) +
      (3 * (2 * M + 3) + 1))) := Nat.mul_le_mul_left E (by omega)
  nlinarith

/-! ### The time of the program -/

theorem maxLen_storeS (s : Store 40) {m n N K M : ℕ} (hs : maxLen s ≤ M) (hm : m ≤ M)
    (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) (hZ : n * (N * K) + 1 ≤ M) :
    maxLen (storeU s m n N K) ≤ M ∧ maxLen (storeK K (storeU s m n N K)) ≤ M ∧
      maxLen (storeS s m n N K) ≤ M := by
  have hNK : N * K ≤ n * (N * K) := Nat.le_mul_of_pos_left _ hn
  have hnN : n * N ≤ n * (N * K) := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right N hK)
  have hK' : K ≤ N * K := Nat.le_mul_of_pos_left _ hN
  have hN' : N ≤ N * K := Nat.le_mul_of_pos_right _ hK
  have hn' : n ≤ n * N := Nat.le_mul_of_pos_right _ hN
  have h1 : maxLen (storeU s m n N K) ≤ M := by
    unfold storeU
    repeat' refine maxLen_update_le _ _ _ ?_ ?_
    all_goals first | exact hs | (simp <;> omega)
  have h2 : maxLen (storeK K (storeU s m n N K)) ≤ M := by
    unfold storeK
    generalize storeU s m n N K = T at h1 ⊢
    repeat' refine maxLen_update_le _ _ _ ?_ ?_
    all_goals first | exact h1 | (simp [lowM, topM, oneM, wide] <;> omega)
  refine ⟨h1, h2, ?_⟩
  unfold storeS storeZ
  generalize storeK K (storeU s m n N K) = T at h2 ⊢
  repeat' refine maxLen_update_le _ _ _ ?_ ?_
  all_goals first | exact h2 | exact (length_le_maxLen _ _).trans h2 | (simp <;> omega)

/-- **Upper bound on the time**, for words at most `M` long with `m ≤ M`, `n N K < M`. -/
theorem exactTime_prog_le (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = [])
    {m n N K : ℕ} (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = N)
    (h3 : bitsVal (s 3) = K) (hn : 0 < n) (hN : 0 < N) (hK : 0 < K)
    (h4 : (s 4).length = m * (N * K)) (h5 : (s 5).length = m * (n * (N * K))) {M : ℕ}
    (hs : maxLen s ≤ M) (hm : m ≤ M) (hZ : n * (N * K) + 1 ≤ M) :
    exactTime prog s ≤ 1000 * (M + 1) * (M + 1) + 300 * (m * (n * (N * (N * K)))) * (M + 1) := by
  have hb := fun (i : Fin 40) (h : 6 ≤ i.val) => hblank i h
  obtain ⟨mU, mK, mS⟩ := maxLen_storeS s hs hm hn hN hK hZ
  have hNK : N * K ≤ n * (N * K) := Nat.le_mul_of_pos_left _ hn
  have hnN : n * N ≤ n * (N * K) := Nat.mul_le_mul_left n (Nat.le_mul_of_pos_right N hK)
  have hK' : K ≤ N * K := Nat.le_mul_of_pos_left _ hN
  have hN' : N ≤ N * K := Nat.le_mul_of_pos_right _ hK
  have hn' : n ≤ n * N := Nat.le_mul_of_pos_right _ hN
  have rU := run_setU s hblank
  rw [h0, h1, h2, h3] at rU
  have rK := run_setK K (storeU s m n N K) (by simp [storeU])
  have rZ := run_setZ (n := n) (N := N) (K := K) (storeK K (storeU s m n N K))
    (by simp [storeK, storeU, hb 6 (by decide)]) (by simp [storeK, storeU, hb 7 (by decide)])
    (by simp [storeK, storeU, hb 26 (by decide)]) (by simp [storeK, storeU, hb 39 (by decide)])
    (by simp [storeK, storeU]) (by simp [storeK, storeU]) (by simp [storeK, storeU])
  have rO := run_outer_S s hblank hn hN hK h4 h5
  have hyl := length_yF hn hN hK h4 h5
  have mL : maxLen (storeL s m n N K) ≤ M := maxLen_update_le _ _ _ mS (by rw [hyl]; omega)
  simp only [prog, seqs, exactTime_seq]
  rw [rU, rK, rZ, show storeZ n N K (storeK K (storeU s m n N K)) = storeS s m n N K from rfl, rO,
    show Function.update (storeS s m n N K) 28 (yF m n N K (s 4) (s 5)) = storeL s m n N K
      from rfl]
  have t1 := exactTime_setU_le s hblank hs (h0 ▸ hm) (by omega) (by omega) (by omega)
  have t2 := exactTime_setK_le _ mU
  have t3 := exactTime_setZ_le (n := n) (N := N) (K := K) (storeK K (storeU s m n N K))
    (by simp [storeK, storeU, hb 6 (by decide)]) (by simp [storeK, storeU, hb 7 (by decide)])
    (by simp [storeK, storeU, hb 26 (by decide)]) (by simp [storeK, storeU, hb 38 (by decide)])
    (by simp [storeK, storeU, hb 39 (by decide)]) (by simp [storeK, storeU])
    (by simp [storeK, storeU]) (by simp [storeK, storeU]) mK (by omega) hn hK
  have t4 : exactTime outer (storeS s m n N K) ≤
      4 * (M + 1) + 300 * (m * (n * (N * (N * K)))) * (M + 1) := by
    refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_outer _ mS)).trans ?_
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h
      rw [cnt_outer_nil M _ (by simp [storeS, storeZ, storeK, storeU])]
      omega
    · rw [cnt_outer M hK hN (Nat.mul_pos hN hK) hn h _ (by simp [storeS, storeZ])
        (by simp [storeS, storeZ, storeK, storeU]) (by simp [storeS, storeZ, storeK, storeU])
        (by simp [storeS, storeZ, storeK, storeU]) (by simp [storeS, storeZ, storeK, storeU])]
      exact cO_le M K N n m hK hN hn
  have t5 : exactTime canP (storeL s m n N K) ≤ 2 * M + 3 + 100 * (n * N * K) * (M + 1) := by
    refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_canP _ mL)).trans ?_
    rw [cnt_canP M hK (Nat.mul_pos hn hN) _ (by simp [storeL, storeS, storeZ, storeK, storeU])
      (by simp [storeL, storeS, storeZ])]
    have := cElem_le M K (n * N) hK (Nat.mul_pos hn hN)
    omega
  have mC : maxLen (run canP (storeL s m n N K)) ≤ M :=
    (maxLen_run_noGrow noGrow_canP _).trans mL
  have t6 := (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_finP _ mC)).trans
    (le_of_eq (cnt_finP M _))
  have p1 : 100 * (n * N * K) * (M + 1) ≤ 100 * (M + 1) * (M + 1) := by
    rw [Nat.mul_assoc n]; nlinarith
  have p2 : 80 * (2 * M + 1) * (M + 1) ≤ 160 * (M + 1) * (M + 1) := by nlinarith
  have q1 : ∀ c, c * (M + 1) * (M + 1) = c * ((M + 1) * (M + 1)) := fun c => by ring
  have q2 : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [q1] at p1 p2 t3 ⊢
  omega

/-- **Lower bound on the time**: the loops sweep the word of `M` and the canonical pass the
queue. -/
theorem le_exactTime_prog (s : Store 40) (hblank : ∀ i : Fin 40, 6 ≤ i.val → s i = [])
    {m n N K : ℕ} (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = N)
    (h3 : bitsVal (s 3) = K) (hn : 0 < n) (hN : 0 < N) (hK : 0 < K)
    (h4 : (s 4).length = m * (N * K)) (h5 : (s 5).length = m * (n * (N * K))) :
    18 * (m * (n * (N * (N * K)))) * (m * (n * (N * K))) +
      18 * (n * N * K) * (n * (N * K)) ≤ exactTime prog s := by
  have rU := run_setU s hblank
  rw [h0, h1, h2, h3] at rU
  have hb := fun (i : Fin 40) (h : 6 ≤ i.val) => hblank i h
  have rK := run_setK K (storeU s m n N K) (by simp [storeU])
  have rZ := run_setZ (n := n) (N := N) (K := K) (storeK K (storeU s m n N K))
    (by simp [storeK, storeU, hb 6 (by decide)]) (by simp [storeK, storeU, hb 7 (by decide)])
    (by simp [storeK, storeU, hb 26 (by decide)]) (by simp [storeK, storeU, hb 39 (by decide)])
    (by simp [storeK, storeU]) (by simp [storeK, storeU]) (by simp [storeK, storeU])
  have rO := run_outer_S s hblank hn hN hK h4 h5
  simp only [prog, seqs, exactTime_seq]
  rw [rU, rK, rZ, show storeZ n N K (storeK K (storeU s m n N K)) = storeS s m n N K from rfl, rO,
    show Function.update (storeS s m n N K) 28 (yF m n N K (s 4) (s 5)) = storeL s m n N K
      from rfl]
  have t4 : 18 * (m * (n * (N * (N * K)))) * (m * (n * (N * K))) ≤
      exactTime outer (storeS s m n N K) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · subst h; simp
    have e5 : (storeS s m n N K 5).length = m * (n * (N * K)) := by
      simp [storeS, storeZ, storeK, storeU, h5]
    have := cnt_le_exactTime _ _ (maxGe_of_preserves outer coinFree_outer
      (preserves_of_preservesB (i := 5) rfl) (storeS s m n N K))
    rw [e5, cnt_outer _ hK hN (Nat.mul_pos hN hK) hn h _ (by simp [storeS, storeZ])
        (by simp [storeS, storeZ, storeK, storeU]) (by simp [storeS, storeZ, storeK, storeU])
        (by simp [storeS, storeZ, storeK, storeU]) (by simp [storeS, storeZ, storeK, storeU])]
      at this
    exact (le_cO _ K N n m).trans this
  have t5 : 18 * (n * N * K) * (n * (N * K)) ≤ exactTime canP (storeL s m n N K) := by
    have e6 : (storeL s m n N K 6).length = n * (N * K) := by simp [storeL, storeS, storeZ]
    have := cnt_le_exactTime _ _ (maxGe_of_preserves canP coinFree_canP
      (preserves_of_preservesB (i := 6) rfl) (storeL s m n N K))
    rw [e6, cnt_canP _ hK (Nat.mul_pos hn hN) _ (by simp [storeL, storeS, storeZ, storeK, storeU])
      (by simp [storeL, storeS, storeZ])] at this
    have := le_cElem (n * (N * K)) K (n * N)
    omega
  omega

/-! ### Well-formedness and obliviousness -/

theorem wf_prog : prog.WF := wf_of_wfB rfl
theorem coinFree_prog : prog.CoinFree := rfl

/-- The public tapes: the parameters and the copy of them that `unaryB` branches on. -/
def pubP : Finset (Fin 40) := {0, 1, 2, 3, 35}

theorem obl_outer : outer.Obl := by
  simp only [outer, oBody, inner, qBody, seqs, cloop, swapG, loadG, swapStep, loadStep, push,
    sin, takeHead, setZero]
  repeat' first
    | exact obl_rmac
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

theorem obl_canP : canP.Obl := by
  simp only [canP, elemLoop, elemBody, cloop, swapG, loadG, swapStep, loadStep, push, sin,
    takeHead, setZero, canonB, add]
  repeat' first
    | exact Obl.prim _
    | apply Obl.seq
    | apply Obl.loop
    | apply Obl.ifBlank
    | exact Obl.ifBit _ (Obl.prim _) (Obl.prim _) rfl

theorem obp_prog : ObP pubP prog := by
  have hu : ∀ {src dst : Fin 40}, src ∈ pubP → dst ∉ pubP →
      ObP pubP (unaryB src 35 36 dst 37) := fun hs hd =>
    obp_unaryB hs (by decide) (by decide) hd (by decide)
  refine .seq (.seq (hu (by decide) (by decide)) (.seq (hu (by decide) (by decide))
    (.seq (hu (by decide) (by decide)) (hu (by decide) (by decide))))) (.seq ?_ (.seq ?_
    (.seq ?_ (.seq ?_ ?_))))
  · simp only [setK, seqs, setZero]; obp_tac
  · simp only [setZ, setC, crep, rep, fill, seqs]; obp_tac
  · refine ObP.of_obl obl_outer coinFree_outer fun t ht => ?_
    simp only [pubP, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  · refine ObP.of_obl obl_canP coinFree_canP fun t ht => ?_
    simp only [pubP, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  · simp only [finP, seqs]; obp_tac

end SigabaNeo.ComponentMachines.RingArithmetic.VecMat
