import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.MatLoops
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.VecMat

/-!
# A product of matrices of ring elements

A program on 40 tapes for `Z_{a b} = Σ_{c<n} X_{a c} Y_{b c}` over `ℤ_{2^K − 1}[X]/(X^N + 1)`, for
an `m × n` matrix `X` and a `p × n` matrix `Y` (row-major), with ring elements of `N` blocks of
`K` bits (coefficient `0` first, blocks read modulo `2^K − 1`, results canonical). The tapes
`0`–`4` hold `m`, `n`, `p`, `N`, `K` in binary, `5` the word of `X` and `6` the word of `Y`; every
other tape is blank.

* `setU`: `W = 1^K`, `U = 1^N`, `Un = 1^n`, `Up = 1^p`, `Um = 1^m` (`unaryB`);
* `setK`: the masks and registers of the ring block (`VecMat.setK`);
* `setZ`: zero words of `L = N K`, `n L` and `m p L` cells, the counter `1^(m p N)` of the
  canonical pass, the template of a row of `X`, and copies of `X` and `Y` (`rep`);
* `MatLoops.outer`: ring element `a p + b` of the queue becomes `Σ_c X_{a c} Y_{b c}`;
* `canP`: the canonical representative of every block (`elemLoop` with `canonB`);
* `finP`: the result to tape `5`, every tape from `6` on cleared.

The result (`run_prog`) holds for `m, p, N, K > 0` and any `n`. With
`W = m p n N L + m p L` and `S = m n L + p n L + m p L` the time is `Θ(W S)`
(`exactTime_prog_le`, `le_exactTime_prog`).
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic.MatMul

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines.RingArithmetic

/-! ### The program -/

/-- The unary parameters. -/
def setU : Prog 40 :=
  seqs (unaryB 4 7 9 11 39) [unaryB 3 7 9 20 39, unaryB 1 7 9 31 39, unaryB 2 7 9 33 39,
    unaryB 0 7 9 35 39]

/-- The final copies of the setup. -/
def setC : Prog 40 :=
  seqs (.prim (.copy 38 28)) [.prim (.copy 8 37), .prim (.copy 23 26), .prim (.copy 24 26),
    .prim (.copy 25 26), .prim (.copy 29 5), .prim (.copy 30 6)]

/-- The zero words, the counter of the canonical pass and the copies. -/
def setZ : Prog 40 :=
  seqs (VecMat.crep 36 20 11 39 26 false) [VecMat.crep 36 31 26 39 37 false,
    VecMat.crep 36 33 20 39 29 true, VecMat.crep 36 35 29 39 9 true,
    VecMat.crep 36 33 26 39 30 false, VecMat.crep 36 35 30 39 28 false, setC]

/-- The canonical pass. -/
def canP : Prog 40 :=
  .seq (.prim (.copy 37 38)) (elemLoop 36 9 10 11 28 37 12 13 14 18 (canonB 12 14 17))

/-- The result to tape `5`, every tape from `6` on cleared. -/
def finP : Prog 40 :=
  seqs (.prim (.copy 5 28)) [.prim (.clear 6), .prim (.clear 7),
    .prim (.clear 8), .prim (.clear 9), .prim (.clear 10), .prim (.clear 11), .prim (.clear 12),
    .prim (.clear 13), .prim (.clear 14), .prim (.clear 15), .prim (.clear 16), .prim (.clear 17),
    .prim (.clear 18), .prim (.clear 19), .prim (.clear 20), .prim (.clear 21), .prim (.clear 22),
    .prim (.clear 23), .prim (.clear 24), .prim (.clear 25), .prim (.clear 26), .prim (.clear 27),
    .prim (.clear 28), .prim (.clear 29), .prim (.clear 30), .prim (.clear 31), .prim (.clear 32),
    .prim (.clear 33), .prim (.clear 34), .prim (.clear 35), .prim (.clear 36), .prim (.clear 37),
    .prim (.clear 38), .prim (.clear 39)]

/-- The whole program. -/
def prog : Prog 40 := seqs setU [VecMat.setK, setZ, MatLoops.outer, canP, finP]

/-! ### The setup -/

/-- The store after `setU`. -/
def storeU (s : Store 40) (m n p N K : ℕ) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update (Function.update s 11
    (List.replicate K true)) 20 (List.replicate N true)) 31 (List.replicate n true)) 33
    (List.replicate p true)) 35 (List.replicate m true)

theorem run_setU (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = []) :
    run setU s = storeU s (bitsVal (s 0)) (bitsVal (s 1)) (bitsVal (s 2)) (bitsVal (s 3))
      (bitsVal (s 4)) := by
  have b := fun (i : Fin 40) (h : 7 ≤ i.val) => hblank i h
  have u := fun (src dst : Fin 40) (t : Store 40) (h1 : src ≠ 7) (h2 : src ≠ 9)
      (h3 : src ≠ dst) (h4 : src ≠ 39) (h6 : (7 : Fin 40) ≠ dst) (h8 : (9 : Fin 40) ≠ dst)
      (h10 : dst ≠ 39) (r : t 7 = []) (c : t 9 = []) (d : t dst = []) (e : t 39 = []) =>
    run_unaryB (src := src) (rem := 7) (cnt := 9) (dst := dst) (tmp := 39) h1 h2 h3 h4
      (by decide) h6 (by decide) h8 (by decide) h10 t r c d e
  simp only [setU, run_seqs_cons, run_seqs_nil]
  rw [u 4 11 s (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (b 7 (by decide)) (b 9 (by decide)) (b 11 (by decide)) (b 39 (by decide))]
  rw [u 3 20 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 7 (by decide)]) (by simp [b 9 (by decide)]) (by simp [b 20 (by decide)])
    (by simp [b 39 (by decide)])]
  rw [u 1 31 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 7 (by decide)]) (by simp [b 9 (by decide)]) (by simp [b 31 (by decide)])
    (by simp [b 39 (by decide)])]
  rw [u 2 33 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 7 (by decide)]) (by simp [b 9 (by decide)]) (by simp [b 33 (by decide)])
    (by simp [b 39 (by decide)])]
  rw [u 0 35 _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by simp [b 7 (by decide)]) (by simp [b 9 (by decide)]) (by simp [b 35 (by decide)])
    (by simp [b 39 (by decide)])]
  simp [storeU]

/-- The store after `setZ`. -/
def storeZ (m n p N K : ℕ) (t : Store 40) : Store 40 :=
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update (Function.update t
    26 (List.replicate (N * K) false)) 37 (List.replicate (n * (N * K)) false)) 9
    (List.replicate (m * (p * N)) true)) 28 (List.replicate (m * p * (N * K)) false)) 38
    (List.replicate (m * p * (N * K)) false)) 8 (List.replicate (n * (N * K)) false)) 23
    (List.replicate (N * K) false)) 24 (List.replicate (N * K) false)) 25
    (List.replicate (N * K) false)) 29 (t 5)) 30 (t 6)) 36 []) 39 []

theorem run_setZ {m n p N K : ℕ} (t : Store 40) (h9 : t 9 = []) (h26 : t 26 = [])
    (h28 : t 28 = []) (h29 : t 29 = []) (h30 : t 30 = []) (h37 : t 37 = []) (h39 : t 39 = [])
    (h11 : t 11 = List.replicate K true) (h20 : t 20 = List.replicate N true)
    (h31 : t 31 = List.replicate n true) (h33 : t 33 = List.replicate p true)
    (h35 : t 35 = List.replicate m true) :
    run setZ t = storeZ m n p N K t := by
  have r := fun (A S B D : Fin 40) (hAB : A ≠ B) (hAC : A ≠ 39) (hAD : A ≠ D) (hBC : B ≠ 39)
      (hBD : B ≠ D) (hCD : (39 : Fin 40) ≠ D) (b : Bool) (u : Store 40) (hC : u 39 = []) =>
    VecMat.run_crep (A := A) (S := S) (B := B) (C := 39) (D := D) hAB hAC hAD hBC hBD hCD b u hC
  simp only [setZ, setC, run_seqs_cons, run_seqs_nil]
  rw [r 36 20 11 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false t
    h39]
  rw [r 36 31 26 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false]
  rw [r 36 33 20 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) true]
  rw [r 36 35 29 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) true]
  rw [r 36 33 26 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false]
  rw [r 36 35 30 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) false]
  · funext i
    fin_cases i <;> simp [storeZ, h9, h26, h28, h29, h30, h37, h39, h11, h20, h31, h33, h35,
      Nat.mul_assoc]
  all_goals simp [h39]

/-- The store before the loops. -/
def storeS (s : Store 40) (m n p N K : ℕ) : Store 40 :=
  storeZ m n p N K (VecMat.storeK K (storeU s m n p N K))

theorem run_setup (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = []) {m n p N K : ℕ}
    (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = p)
    (h3 : bitsVal (s 3) = N) (h4 : bitsVal (s 4) = K) :
    run (seqs setU [VecMat.setK, setZ]) s = storeS s m n p N K := by
  have b := fun (i : Fin 40) (h : 7 ≤ i.val) => hblank i h
  simp only [run_seqs_cons, run_seqs_nil]
  rw [run_setU s hblank, h0, h1, h2, h3, h4, VecMat.run_setK K _ (by simp [storeU])]
  rw [run_setZ (m := m) (n := n) (p := p) (N := N) (K := K) _
    (by simp [VecMat.storeK, storeU, b 9 (by decide)])
    (by simp [VecMat.storeK, storeU, b 26 (by decide)])
    (by simp [VecMat.storeK, storeU, b 28 (by decide)])
    (by simp [VecMat.storeK, storeU, b 29 (by decide)])
    (by simp [VecMat.storeK, storeU, b 30 (by decide)])
    (by simp [VecMat.storeK, storeU, b 37 (by decide)])
    (by simp [VecMat.storeK, storeU, b 39 (by decide)])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU])]
  rfl

theorem mPre_storeS (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = [])
    {m n p N K : ℕ} (hN : 0 < N) (hK : 0 < K) : MatLoops.MPre K N (storeS s m n p N K) := by
  refine ⟨hK, hN, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [storeS, storeZ, VecMat.storeK, storeU, hblank 10 (by decide), hblank 18 (by decide),
      hblank 19 (by decide), hblank 21 (by decide), hblank 27 (by decide)]

/-! ### The loops and the canonical pass -/

/-- The queue after the loops. -/
def zF (m n p N K : ℕ) (X Y : List Bool) : List Bool :=
  MatLoops.mRes K N (N * K) n m p (List.replicate (m * p * (N * K)) false) X Y

theorem run_outer_S (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = [])
    {m n p N K : ℕ} (hm : 0 < m) (hp : 0 < p) (hN : 0 < N) (hK : 0 < K)
    (h5 : (s 5).length = m * (n * (N * K))) (h6 : (s 6).length = p * (n * (N * K))) :
    run MatLoops.outer (storeS s m n p N K) =
      Function.update (storeS s m n p N K) 28 (zF m n p N K (s 5) (s 6)) := by
  have b := fun (i : Fin 40) (h : 7 ≤ i.val) => hblank i h
  have e5 : storeS s m n p N K 5 = s 5 := by simp [storeS, storeZ, VecMat.storeK, storeU]
  have e6 : storeS s m n p N K 6 = s 6 := by simp [storeS, storeZ, VecMat.storeK, storeU]
  have e28 : storeS s m n p N K 28 = List.replicate (m * p * (N * K)) false := by
    simp [storeS, storeZ]
  rw [MatLoops.run_outer (n := n) rfl (mPre_storeS s hblank hN hK) hm hp (by simp [storeS, storeZ])
    (by simp [storeS, storeZ]) (by simp [storeS, storeZ]) (by rw [e5, h5]) (by rw [e6, h6])
    (by rw [e28, List.length_replicate])
    (by simp [storeS, storeZ, VecMat.storeK, storeU])
    (by simp [storeS, storeZ, VecMat.storeK, storeU, b 32 (by decide)])
    (by simp [storeS, storeZ, VecMat.storeK, storeU])
    (by simp [storeS, storeZ, VecMat.storeK, storeU, b 34 (by decide)])
    (by simp [storeS, storeZ, VecMat.storeK, storeU])
    (by simp [storeS, storeZ]), e5, e6, e28]
  rfl

theorem length_zF {m n p N K : ℕ} (hp : 0 < p) (hN : 0 < N) (hK : 0 < K) {X Y : List Bool}
    (hX : X.length = m * (n * (N * K))) (hY : Y.length = p * (n * (N * K))) :
    (zF m n p N K X Y).length = m * p * (N * K) :=
  (MatLoops.decW_mRes hK hN rfl hp (by simp) hX hY).1

/-- The store before the canonical pass. -/
def storeL (s : Store 40) (m n p N K : ℕ) : Store 40 :=
  Function.update (storeS s m n p N K) 28 (zF m n p N K (s 5) (s 6))

theorem run_canP (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = [])
    {m n p N K : ℕ} (hm : 0 < m) (hp : 0 < p) (hN : 0 < N) (hK : 0 < K)
    (h5 : (s 5).length = m * (n * (N * K))) (h6 : (s 6).length = p * (n * (N * K))) :
    run canP (storeL s m n p N K) 28 = (List.range (m * p * N)).flatMap fun e =>
      Component.bitsBE K (canonV K (blk K e (zF m n p N K (s 5) (s 6)))) := by
  have hzl := length_zF hp hN hK h5 h6
  set t := Function.update (storeL s m n p N K) 37 (storeL s m n p N K 38)
  have tv : ∀ i : Fin 40, i ≠ 28 → i ≠ 37 → t i = storeS s m n p N K i := fun i a b => by
    simp [t, storeL, a, b]
  have t28 : t 28 = zF m n p N K (s 5) (s 6) := by simp [t, storeL]
  have t37 : t 37 = List.replicate (m * p * (N * K)) false := by
    simp [t, storeL, storeS, storeZ]
  have hE : 0 < m * p * N := Nat.mul_pos (Nat.mul_pos hm hp) hN
  have hl := run_elemLoop (Ce := 36) (U := 9) (Cw := 10) (W := 11) (Q := 28) (S := 37) (P := 12)
    (B := 13) (D := 14) (f := 18) (op := canonB 12 14 17) (by decide) (K := K) hE
    (F := fun v _ => canonV K v) (dv := fun v _ => wide K (v + 1))
    (fun v b hv _ => lt_of_le_of_lt (Pointwise.canonV_le K v) hv) (fun v b => by simp) t
    (fun u v b hv _ hfr hP _ => run_canonB (by decide) (by decide) (by decide) hv u hP (by
      rw [hfr 17 (by decide) (by decide) (by decide) (by decide) (by decide),
        tv 17 (by decide) (by decide)]
      simp [storeS, storeZ, VecMat.storeK]))
    (by rw [tv 36 (by decide) (by decide)]; simp [storeS, storeZ])
    (by rw [tv 10 (by decide) (by decide)]
        simp [storeS, storeZ, VecMat.storeK, storeU, hblank 10 (by decide)])
    (by rw [tv 18 (by decide) (by decide)]
        simp [storeS, storeZ, VecMat.storeK, storeU, hblank 18 (by decide)])
    (by rw [tv 11 (by decide) (by decide)]; simp [storeS, storeZ, VecMat.storeK, storeU])
    (by rw [tv 9 (by decide) (by decide)]; simp [storeS, storeZ, Nat.mul_assoc])
    (by rw [t28, hzl]; ring) (by rw [t37]; simp; ring)
    (by rw [tv 12 (by decide) (by decide)]; simp [storeS, storeZ, VecMat.storeK])
    (by rw [tv 13 (by decide) (by decide)]; simp [storeS, storeZ, VecMat.storeK])
    (by rw [tv 14 (by decide) (by decide)]; simp [storeS, storeZ, VecMat.storeK])
  simp only [canP, run_seq, run_copy]
  rw [hl, t28]
  simp

theorem run_finP (t : Store 40) (i : Fin 40) (hi : 5 ≤ i.val) :
    run finP t i = if i.val = 5 then t 28 else [] := by
  fin_cases i <;> simp_all [finP, run_seqs_cons, run_seqs_nil]

/-- **The run**: tape `5` holds the canonical blocks of the queue, every tape from `6` on is
blank. -/
theorem run_prog (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = []) {m n p N K : ℕ}
    (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = p)
    (h3 : bitsVal (s 3) = N) (h4 : bitsVal (s 4) = K) (hm : 0 < m) (hp : 0 < p) (hN : 0 < N)
    (hK : 0 < K) (h5 : (s 5).length = m * (n * (N * K))) (h6 : (s 6).length = p * (n * (N * K)))
    (i : Fin 40) (hi : 5 ≤ i.val) :
    run prog s i = if i.val = 5 then (List.range (m * p * N)).flatMap (fun e =>
      Component.bitsBE K (canonV K (blk K e (zF m n p N K (s 5) (s 6))))) else [] := by
  have hs := run_setup s hblank h0 h1 h2 h3 h4
  simp only [run_seqs_cons, run_seqs_nil] at hs
  simp only [prog, run_seqs_cons, run_seqs_nil, hs, run_outer_S s hblank hm hp hN hK h5 h6,
    run_finP _ i hi]
  split_ifs
  · exact run_canP s hblank hm hp hN hK h5 h6
  · rfl

/-! ### Values -/

open SigabaNeo.Lattices.Algo.NegaG in
/-- **The value of the queue**: block `i` of ring element `k = a p + b` is coefficient `i` of
`Σ_c X_{a c} Y_{b c}`. -/
theorem cast_blk_zF {m n p N K : ℕ} (hp : 0 < p) (hN : 0 < N) (hK : 0 < K) {X Y : List Bool}
    (hX : X.length = m * (n * (N * K))) (hY : Y.length = p * (n * (N * K))) {k i : ℕ}
    (hk : k < m * p) (hi : i < N) :
    ((blk K (k * N + i) (zF m n p N K X Y) : ℕ) : ZMod (2 ^ K - 1)) =
      coefG (∑ c ∈ Finset.range n, decW N K (blkW (N * K) (k / p * n + c) X) *
        decW N K (blkW (N * K) (k % p * n + c) Y)) i := by
  obtain ⟨-, h⟩ := MatLoops.decW_mRes hK hN rfl hp
    (q := List.replicate (m * p * (N * K)) false) (by simp) hX hY
  have hz : decW N K (blkW (N * K) k (List.replicate (m * p * (N * K)) false)) = 0 := by
    refine ext_coefG fun j hj => ?_
    rw [coefG_decW _ hj, coefG_zero]
    simp [blk, blkW, List.drop_replicate, List.take_replicate, bitsVal_replicate_false]
  rw [← VecMat.blk_blkW _ hi, ← coefG_decW _ hi, zF, h k hk, hz, zero_add]

/-! ### Bounds on the step counts of the loops -/

section Counts

variable (M K N n m p : ℕ)

theorem cLp_le {M w R B : ℕ} (hR : 2 * M + 4 + R ≤ B) : MatLoops.cLp M w R ≤ 2 * M + 5 + w * B := by
  unfold MatLoops.cLp
  have := Nat.mul_le_mul_left w hR
  split_ifs <;> omega

theorem le_cLp {M w R : ℕ} : w * R ≤ MatLoops.cLp M w R := by
  unfold MatLoops.cLp
  split_ifs with h
  · simp [h]
  · have := Nat.mul_le_mul_left w (show R ≤ 2 * M + 4 + R by omega); omega

theorem cRmac_le (hK : 1 ≤ K) (hN : 1 ≤ N) : cRmac M K N ≤ 181 * (N * (N * K) * (M + 1)) := by
  have h1 := VecMat.cRound_le M K N hK hN
  have a1 : M + 1 ≤ N * K * (M + 1) :=
    Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have a2 : N * K * (M + 1) ≤ N * (N * K) * (M + 1) :=
    Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hN)
  simp only [cRmac]
  have := Nat.mul_le_mul_left N h1
  have e : N * (170 * (N * K) * (M + 1)) = 170 * (N * (N * K) * (M + 1)) := by ring
  rw [e] at this
  have a3 : N * (M + 1) ≤ N * (N * K) * (M + 1) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left N a1
  have e2 : N * (2 * M + 4 + cRound M K N) = N * cRound M K N + 2 * (N * (M + 1)) + 2 * N := by
    ring
  have a4 : N ≤ N * (M + 1) := Nat.le_mul_of_pos_right N (by omega)
  rw [e2]
  omega

theorem le_cRmac : 18 * (N * (N * K) * M) ≤ cRmac M K N := by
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
  simp only [cRmac]
  have := Nat.mul_le_mul_left N h2
  have e : N * (18 * (N * K) * M) = 18 * (N * (N * K) * M) := by ring
  rw [e] at this
  have : N * cRound M K N ≤ N * (2 * M + 4 + cRound M K N) := Nat.mul_le_mul_left N (by omega)
  omega

/-- The work measure of the loops: `m p n N L + m p L`. -/
def wM : ℕ := m * p * (n * (N * (N * K))) + m * p * (N * K)

theorem cOut_le (hK : 1 ≤ K) (hN : 1 ≤ N) (hm : 1 ≤ m) (hp : 1 ≤ p) :
    MatLoops.cOut M K N (N * K) n m p ≤ 300 * (wM K N n m p * (M + 1)) := by
  set A := M + 1 with hA
  set L := N * K with hL
  set P := N * L with hP
  have hL1 : 1 ≤ L := Nat.mul_pos (by omega) (by omega)
  have hLP : L ≤ P := Nat.le_mul_of_pos_left _ (by omega)
  have hA1 : 1 ≤ A := by omega
  have aLA : A ≤ L * A := Nat.le_mul_of_pos_left _ hL1
  have aPA : L * A ≤ P * A := Nat.mul_le_mul_right _ hLP
  have hrm : cRmac M K N ≤ 181 * (P * A) := cRmac_le M K N hK hN
  -- the inner round
  have c1 : MatLoops.cLp M L (4 * M + 8) ≤ 2 * M + 5 + L * (12 * A) := cLp_le (by omega)
  have e1 : L * (12 * A) = 12 * (L * A) := by ring
  have hIB : MatLoops.cIB M K N L ≤ 225 * (P * A) := by
    simp only [MatLoops.cIB]; rw [e1] at c1; omega
  -- the inner loop
  have hIn : MatLoops.cIn M K N L n ≤ 5 * A + 229 * (n * (P * A)) := by
    have c2 : MatLoops.cIn M K N L n ≤ 2 * M + 5 + n * (229 * (P * A)) :=
      cLp_le (by omega)
    have e2 : n * (229 * (P * A)) = 229 * (n * (P * A)) := by ring
    omega
  -- the middle loop
  have c3 : MatLoops.cLp M L (10 * M + 17) ≤ 2 * M + 5 + L * (21 * A) := cLp_le (by omega)
  have e3 : L * (21 * A) = 21 * (L * A) := by ring
  have hMid : MatLoops.cMid M K N L n p ≤ 5 * A + 35 * (p * (L * A)) + 229 * (p * (n * (P * A))) := by
    have c4 : MatLoops.cMid M K N L n p ≤ 2 * M + 5 + p * (35 * (L * A) + 229 * (n * (P * A))) :=
      cLp_le (by omega)
    have e4 : p * (35 * (L * A) + 229 * (n * (P * A))) =
        35 * (p * (L * A)) + 229 * (p * (n * (P * A))) := by ring
    omega
  -- the outer round
  have c5 : MatLoops.cLp M (n * L) (4 * M + 8) ≤ 2 * M + 5 + n * L * (12 * A) := cLp_le (by omega)
  have e5 : n * L * (12 * A) = 12 * (n * (L * A)) := by ring
  have f1 : n * (L * A) ≤ p * (n * (P * A)) := by
    calc n * (L * A) ≤ n * (P * A) := Nat.mul_le_mul_left n aPA
      _ ≤ p * (n * (P * A)) := Nat.le_mul_of_pos_left _ (by omega)
  have f2 : A ≤ p * (L * A) := le_trans aLA (Nat.le_mul_of_pos_left _ (by omega))
  have hOB : MatLoops.cLp M (n * L) (4 * M + 8) + MatLoops.cMid M K N L n p + (2 * M + 3) ≤
      48 * (p * (L * A)) + 241 * (p * (n * (P * A))) := by
    rw [e5] at c5; omega
  -- the outer loop
  have c6 : MatLoops.cLp M m (MatLoops.cLp M (n * L) (4 * M + 8) + MatLoops.cMid M K N L n p +
      (2 * M + 3)) ≤ 2 * M + 5 + m * (52 * (p * (L * A)) + 241 * (p * (n * (P * A)))) :=
    cLp_le (by omega)
  have e6 : m * (52 * (p * (L * A)) + 241 * (p * (n * (P * A)))) =
      52 * (m * p * L * A) + 241 * (m * p * (n * P) * A) := by ring
  have g1 : A ≤ m * p * L * A := by
    have : 1 ≤ m * p * L := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hL1
    exact Nat.le_mul_of_pos_left _ this
  have g2 : L * A ≤ m * p * L * A := by
    rw [show m * p * L * A = m * p * (L * A) by ring]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
  have ew : 300 * (wM K N n m p * A) = 300 * (m * p * (n * P) * A) + 300 * (m * p * L * A) := by
    simp only [wM, hP, hL]; ring
  simp only [MatLoops.cOut]
  rw [e3] at c3
  rw [e6] at c6
  omega

theorem le_cOut : 10 * (wM K N n m p * M) ≤ MatLoops.cOut M K N (N * K) n m p := by
  have hrm := le_cRmac M K N
  have h1 : 18 * (N * (N * K) * M) ≤ MatLoops.cIB M K N (N * K) := by
    simp only [MatLoops.cIB]; omega
  have h2 : n * (18 * (N * (N * K) * M)) ≤ MatLoops.cIn M K N (N * K) n :=
    le_trans (Nat.mul_le_mul_left n h1) le_cLp
  have h3 : N * K * (10 * M) ≤ MatLoops.cLp M (N * K) (10 * M + 17) :=
    le_trans (Nat.mul_le_mul_left _ (by omega)) le_cLp
  have h4 : p * (N * K * (10 * M) + n * (18 * (N * (N * K) * M))) ≤
      MatLoops.cMid M K N (N * K) n p :=
    le_trans (Nat.mul_le_mul_left p (by omega)) le_cLp
  have h5 : m * (p * (N * K * (10 * M) + n * (18 * (N * (N * K) * M)))) ≤
      MatLoops.cLp M m (MatLoops.cLp M (n * (N * K)) (4 * M + 8) +
        MatLoops.cMid M K N (N * K) n p + (2 * M + 3)) :=
    le_trans (Nat.mul_le_mul_left m (by omega)) le_cLp
  have e : 10 * (wM K N n m p * M) + 8 * (m * p * (n * (N * (N * K))) * M) =
      m * (p * (N * K * (10 * M) + n * (18 * (N * (N * K) * M)))) := by
    simp only [wM]; ring
  simp only [MatLoops.cOut]
  omega

end Counts

/-! ### The time of the phases -/

theorem exactTime_unaryB_le {src dst : Fin 40} (h1 : src ≠ 7) (h2 : src ≠ 9) (h3 : src ≠ dst)
    (h4 : src ≠ 39) (h6 : (7 : Fin 40) ≠ dst) (h8 : (9 : Fin 40) ≠ dst) (h10 : dst ≠ 39)
    (t : Store 40) (r : t 7 = []) (c : t 9 = []) (d : t dst = []) (e : t 39 = []) {M : ℕ}
    (hM : maxLen t ≤ M) (hv : bitsVal (t src) ≤ M) :
    exactTime (unaryB src 7 9 dst 39) t ≤ 20 * (2 * M + 1) * (M + 1) := by
  refine (exactTime_le_cnt _ _ (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8
    (by decide) h10 t r c d e hM hv)).trans ((cnt_unaryB_le h1 h2 h3 h4 (by decide) h6
    (by decide) h8 (by decide) h10 t r c d e M).trans ?_)
  have := (length_le_maxLen t src).trans hM
  have : (t src).length + bitsVal (t src) + 1 ≤ 2 * M + 1 := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)

theorem exactTime_setU_le (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = []) {M : ℕ}
    (hs : maxLen s ≤ M) (h0 : bitsVal (s 0) ≤ M) (h1 : bitsVal (s 1) ≤ M)
    (h2 : bitsVal (s 2) ≤ M) (h3 : bitsVal (s 3) ≤ M) (h4 : bitsVal (s 4) ≤ M) :
    exactTime setU s ≤ 100 * (2 * M + 1) * (M + 1) := by
  have b := fun (i : Fin 40) (h : 7 ≤ i.val) => hblank i h
  set s1 := Function.update s 11 (List.replicate (bitsVal (s 4)) true)
  set s2 := Function.update s1 20 (List.replicate (bitsVal (s 3)) true)
  set s3 := Function.update s2 31 (List.replicate (bitsVal (s 1)) true)
  set s4 := Function.update s3 33 (List.replicate (bitsVal (s 2)) true)
  have u := fun (src dst : Fin 40) (t : Store 40) (h1 : src ≠ 7) (h2 : src ≠ 9)
      (h3 : src ≠ dst) (h4 : src ≠ 39) (h6 : (7 : Fin 40) ≠ dst) (h8 : (9 : Fin 40) ≠ dst)
      (h10 : dst ≠ 39) (r : t 7 = []) (c : t 9 = []) (d : t dst = []) (e : t 39 = []) =>
    run_unaryB (src := src) (rem := 7) (cnt := 9) (dst := dst) (tmp := 39) h1 h2 h3 h4
      (by decide) h6 (by decide) h8 (by decide) h10 t r c d e
  have r1 : run (unaryB 4 7 9 11 39) s = s1 := u 4 11 s (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (b 7 (by decide)) (b 9 (by decide))
    (b 11 (by decide)) (b 39 (by decide))
  have r2 : run (unaryB 3 7 9 20 39) s1 = s2 := by
    rw [u 3 20 s1 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [s1, b 7 (by decide)]) (by simp [s1, b 9 (by decide)])
      (by simp [s1, b 20 (by decide)]) (by simp [s1, b 39 (by decide)])]
    simp [s2, s1]
  have r3 : run (unaryB 1 7 9 31 39) s2 = s3 := by
    rw [u 1 31 s2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [s2, s1, b 7 (by decide)]) (by simp [s2, s1, b 9 (by decide)])
      (by simp [s2, s1, b 31 (by decide)]) (by simp [s2, s1, b 39 (by decide)])]
    simp [s3, s2, s1]
  have r4 : run (unaryB 2 7 9 33 39) s3 = s4 := by
    rw [u 2 33 s3 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by simp [s3, s2, s1, b 7 (by decide)]) (by simp [s3, s2, s1, b 9 (by decide)])
      (by simp [s3, s2, s1, b 33 (by decide)]) (by simp [s3, s2, s1, b 39 (by decide)])]
    simp [s4, s3, s2, s1]
  have m1 : maxLen s1 ≤ M := maxLen_update_le _ _ _ hs (by simp; omega)
  have m2 : maxLen s2 ≤ M := maxLen_update_le _ _ _ m1 (by simp; omega)
  have m3 : maxLen s3 ≤ M := maxLen_update_le _ _ _ m2 (by simp; omega)
  have m4 : maxLen s4 ≤ M := maxLen_update_le _ _ _ m3 (by simp; omega)
  simp only [setU, seqs, exactTime_seq]
  rw [r1, r2, r3, r4]
  have t1 := exactTime_unaryB_le (src := 4) (dst := 11) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s (b 7 (by decide)) (b 9 (by decide))
    (b 11 (by decide)) (b 39 (by decide)) hs h4
  have t2 := exactTime_unaryB_le (src := 3) (dst := 20) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s1 (by simp [s1, b 7 (by decide)])
    (by simp [s1, b 9 (by decide)]) (by simp [s1, b 20 (by decide)])
    (by simp [s1, b 39 (by decide)]) m1 (by simpa [s1] using h3)
  have t3 := exactTime_unaryB_le (src := 1) (dst := 31) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s2 (by simp [s2, s1, b 7 (by decide)])
    (by simp [s2, s1, b 9 (by decide)]) (by simp [s2, s1, b 31 (by decide)])
    (by simp [s2, s1, b 39 (by decide)]) m2 (by simpa [s2, s1] using h1)
  have t4 := exactTime_unaryB_le (src := 2) (dst := 33) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s3 (by simp [s3, s2, s1, b 7 (by decide)])
    (by simp [s3, s2, s1, b 9 (by decide)]) (by simp [s3, s2, s1, b 33 (by decide)])
    (by simp [s3, s2, s1, b 39 (by decide)]) m3 (by simpa [s3, s2, s1] using h2)
  have t5 := exactTime_unaryB_le (src := 0) (dst := 35) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) s4
    (by simp [s4, s3, s2, s1, b 7 (by decide)]) (by simp [s4, s3, s2, s1, b 9 (by decide)])
    (by simp [s4, s3, s2, s1, b 35 (by decide)]) (by simp [s4, s3, s2, s1, b 39 (by decide)]) m4
    (by simpa [s4, s3, s2, s1] using h0)
  have : 100 * (2 * M + 1) * (M + 1) = 5 * (20 * (2 * M + 1) * (M + 1)) := by ring
  omega

theorem noGrow_setC : setC.NoGrow := rfl
theorem noGrow_canP : canP.NoGrow := rfl
theorem noGrow_finP : finP.NoGrow := rfl
theorem coinFree_canP : canP.CoinFree := rfl

theorem cnt_setC (M : ℕ) (t : Store 40) : cnt M setC t = 7 * (2 * M + 3) := by
  simp only [setC, seqs, cnt, Prim.pad]; ring

theorem cnt_finP (M : ℕ) (t : Store 40) : cnt M finP t = 35 * (2 * M + 3) := by
  simp only [finP, seqs, cnt, Prim.pad]; ring

theorem exactTime_setZ_le (t : Store 40) {m n p N K M : ℕ} (h9 : t 9 = []) (h26 : t 26 = [])
    (h28 : t 28 = []) (h29 : t 29 = []) (h30 : t 30 = []) (h37 : t 37 = []) (h36 : t 36 = [])
    (h39 : t 39 = []) (h11 : (t 11).length = K) (h20 : (t 20).length = N)
    (h31 : (t 31).length = n) (h33 : (t 33).length = p) (h35 : (t 35).length = m)
    (hM : maxLen t ≤ M) (hZ : m * (p * (N * K)) + n * (N * K) ≤ M) (hm : 0 < m) (hp : 0 < p)
    (hK : 0 < K) :
    exactTime setZ t ≤ 120 * (M + 1) * (M + 1) + 7 * (2 * M + 3) := by
  have hpL : p * (N * K) ≤ m * (p * (N * K)) := Nat.le_mul_of_pos_left _ hm
  have hL : N * K ≤ p * (N * K) := Nat.le_mul_of_pos_left _ hp
  have hpN : p * N ≤ p * (N * K) := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right N hK)
  have hmpN : m * (p * N) ≤ m * (p * (N * K)) := Nat.mul_le_mul_left m hpN
  set z1 := Function.update (Function.update t 26 (List.replicate (N * K) false)) 36 []
  set z2 := Function.update (Function.update z1 37 (List.replicate (n * (N * K)) false)) 36 []
  set z3 := Function.update (Function.update z2 29 (List.replicate (p * N) true)) 36 []
  set z4 := Function.update (Function.update z3 9 (List.replicate (m * (p * N)) true)) 36 []
  set z5 := Function.update (Function.update z4 30 (List.replicate (p * (N * K)) false)) 36 []
  set z6 := Function.update (Function.update z5 28 (List.replicate (m * (p * (N * K))) false)) 36 []
  have r := fun (A S B D : Fin 40) (hAB : A ≠ B) (hAC : A ≠ 39) (hAD : A ≠ D) (hBC : B ≠ 39)
      (hBD : B ≠ D) (hCD : (39 : Fin 40) ≠ D) (b : Bool) (u : Store 40) (hC : u 39 = []) =>
    VecMat.run_crep (A := A) (S := S) (B := B) (C := 39) (D := D) hAB hAC hAD hBC hBD hCD b u hC
  have r1 : run (VecMat.crep 36 20 11 39 26 false) t = z1 := by
    rw [r 36 20 11 26 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false t h39, h26, h20, h11, List.nil_append]
  have r2 : run (VecMat.crep 36 31 26 39 37 false) z1 = z2 := by
    rw [r 36 31 26 37 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false z1 (by simp [z1, h39])]
    simp [z2, z1, h37, h31]
  have r3 : run (VecMat.crep 36 33 20 39 29 true) z2 = z3 := by
    rw [r 36 33 20 29 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      true z2 (by simp [z2, z1, h39])]
    simp [z3, z2, z1, h29, h33, h20]
  have r4 : run (VecMat.crep 36 35 29 39 9 true) z3 = z4 := by
    rw [r 36 35 29 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      true z3 (by simp [z3, z2, z1, h39])]
    simp [z4, z3, z2, z1, h9, h35]
  have r5 : run (VecMat.crep 36 33 26 39 30 false) z4 = z5 := by
    rw [r 36 33 26 30 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false z4 (by simp [z4, z3, z2, z1, h39])]
    simp [z5, z4, z3, z2, z1, h30, h33]
  have r6 : run (VecMat.crep 36 35 30 39 28 false) z5 = z6 := by
    rw [r 36 35 30 28 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      false z5 (by simp [z5, z4, z3, z2, z1, h39])]
    simp [z6, z5, z4, z3, z2, z1, h28, h35]
  have m1 : maxLen z1 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hM (by simp; omega))
    (by simp)
  have m2 : maxLen z2 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m1 (by simp; omega))
    (by simp)
  have m3 : maxLen z3 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m2 (by simp; omega))
    (by simp)
  have m4 : maxLen z4 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m3 (by simp; omega))
    (by simp)
  have m5 : maxLen z5 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m4 (by simp; omega))
    (by simp)
  have m6 : maxLen z6 ≤ M := maxLen_update_le _ _ _ (maxLen_update_le _ _ _ m5 (by simp; omega))
    (by simp)
  have q := fun (A S B D : Fin 40) (hAB : A ≠ B) (hAC : A ≠ 39) (hAD : A ≠ D) (hBC : B ≠ 39)
      (hBD : B ≠ D) (hCD : (39 : Fin 40) ≠ D) (b : Bool) (u : Store 40) (hC : u 39 = [])
      (hu : maxLen u ≤ M) (hD : (u D).length + (u S).length * (u B).length ≤ M) =>
    VecMat.exactTime_crep_le (A := A) (S := S) (B := B) (C := 39) (D := D) hAB hAC hAD hBC hBD
      hCD b u hC hu hD
  simp only [setZ, seqs, exactTime_seq]
  rw [r1, r2, r3, r4, r5, r6]
  have t1 := q 36 20 11 26 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) false t h39 hM (by rw [h26, h20, h11]; simp; omega)
  have t2 := q 36 31 26 37 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) false z1 (by simp [z1, h39]) m1 (by simp [z1, h37, h31]; omega)
  have t3 := q 36 33 20 29 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) true z2 (by simp [z2, z1, h39]) m2 (by simp [z2, z1, h29, h33, h20]; omega)
  have t4 := q 36 35 29 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) true z3 (by simp [z3, z2, z1, h39]) m3 (by simp [z3, z2, z1, h9, h35]; omega)
  have t5 := q 36 33 26 30 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) false z4 (by simp [z4, z3, z2, z1, h39]) m4
    (by simp [z4, z3, z2, z1, h30, h33]; omega)
  have t6 := q 36 35 30 28 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) false z5 (by simp [z5, z4, z3, z2, z1, h39]) m5
    (by simp [z5, z4, z3, z2, z1, h28, h35] <;> omega)
  have t7 := (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_setC _ m6)).trans
    (le_of_eq (cnt_setC M z6))
  have : 120 * (M + 1) * (M + 1) = 6 * (20 * (M + 1) * (M + 1)) := by ring
  omega

theorem cnt_canP (M : ℕ) {K E : ℕ} (hK : 0 < K) (hE : 0 < E) (t : Store 40)
    (h11 : (t 11).length = K) (h9 : (t 9).length = E) :
    cnt M canP t = 2 * M + 3 + cElem M K E (3 * (2 * M + 3) + 1) := by
  have e : cnt M canP t = 2 * M + 3 + cnt M (elemLoop 36 9 10 11 28 37 12 13 14 18
      (canonB 12 14 17)) (Function.update t 37 (t 38)) := by
    simp only [canP, cnt, run_copy, Prim.pad, Nat.add_zero]
  rw [e, cnt_elemLoop M (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (preserves_of_preservesB rfl)
    (show (canonB 12 14 17 : Prog 40).CoinFree from rfl) _ (by simpa using h11) hK
    (by simpa using h9) hE (fun u _ => VecMat.cnt_canonB M u)]

/-! ### The time of the program -/

theorem maxLen_storeS (s : Store 40) {m n p N K M : ℕ} (hs : maxLen s ≤ M) (hm' : m ≤ M)
    (hn' : n ≤ M) (hp' : p ≤ M) (hm : 0 < m) (hp : 0 < p) (hN : 0 < N) (hK : 0 < K)
    (hZ : m * (p * (N * K)) + n * (N * K) + 1 ≤ M) :
    maxLen (storeU s m n p N K) ≤ M ∧ maxLen (VecMat.storeK K (storeU s m n p N K)) ≤ M ∧
      maxLen (storeS s m n p N K) ≤ M := by
  have hpL : p * (N * K) ≤ m * (p * (N * K)) := Nat.le_mul_of_pos_left _ hm
  have hL : N * K ≤ p * (N * K) := Nat.le_mul_of_pos_left _ hp
  have hpN : p * N ≤ p * (N * K) := Nat.mul_le_mul_left p (Nat.le_mul_of_pos_right N hK)
  have hmpN : m * (p * N) ≤ m * (p * (N * K)) := Nat.mul_le_mul_left m hpN
  have hmpL : m * p * (N * K) = m * (p * (N * K)) := by ring
  have hK' : K ≤ N * K := Nat.le_mul_of_pos_left _ hN
  have hN' : N ≤ N * K := Nat.le_mul_of_pos_right _ hK
  have h1 : maxLen (storeU s m n p N K) ≤ M := by
    unfold storeU
    repeat' refine maxLen_update_le _ _ _ ?_ ?_
    all_goals first | exact hs | (simp <;> omega)
  have h2 : maxLen (VecMat.storeK K (storeU s m n p N K)) ≤ M := by
    unfold VecMat.storeK
    generalize storeU s m n p N K = T at h1 ⊢
    repeat' refine maxLen_update_le _ _ _ ?_ ?_
    all_goals first | exact h1 | (simp [lowM, topM, oneM, wide] <;> omega)
  refine ⟨h1, h2, ?_⟩
  unfold storeS storeZ
  generalize VecMat.storeK K (storeU s m n p N K) = T at h2 ⊢
  repeat' refine maxLen_update_le _ _ _ ?_ ?_
  all_goals first | exact h2 | exact (length_le_maxLen _ _).trans h2 | (simp <;> omega)

/-- **Upper bound on the time**, for words at most `M` long with `m, n, p ≤ M` and
`m p N K + n N K < M`. -/
theorem exactTime_prog_le (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = [])
    {m n p N K : ℕ} (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = p)
    (h3 : bitsVal (s 3) = N) (h4 : bitsVal (s 4) = K) (hm : 0 < m) (hp : 0 < p) (hN : 0 < N)
    (hK : 0 < K) (h5 : (s 5).length = m * (n * (N * K))) (h6 : (s 6).length = p * (n * (N * K)))
    {M : ℕ} (hs : maxLen s ≤ M) (hm' : m ≤ M) (hn' : n ≤ M) (hp' : p ≤ M)
    (hZ : m * (p * (N * K)) + n * (N * K) + 1 ≤ M) :
    exactTime prog s ≤ 1000 * (M + 1) * (M + 1) + 300 * (wM K N n m p * (M + 1)) := by
  have hb := fun (i : Fin 40) (h : 7 ≤ i.val) => hblank i h
  obtain ⟨mU, mK, mS⟩ := maxLen_storeS s hs hm' hn' hp' hm hp hN hK hZ
  have hK' : K ≤ N * K := Nat.le_mul_of_pos_left _ hN
  have hN' : N ≤ N * K := Nat.le_mul_of_pos_right _ hK
  have hpL : p * (N * K) ≤ m * (p * (N * K)) := Nat.le_mul_of_pos_left _ hm
  have hL : N * K ≤ p * (N * K) := Nat.le_mul_of_pos_left _ hp
  have rU := run_setU s hblank
  rw [h0, h1, h2, h3, h4] at rU
  have rK := VecMat.run_setK K (storeU s m n p N K) (by simp [storeU])
  have rZ := run_setZ (m := m) (n := n) (p := p) (N := N) (K := K)
    (VecMat.storeK K (storeU s m n p N K))
    (by simp [VecMat.storeK, storeU, hb 9 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 26 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 28 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 29 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 30 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 37 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 39 (by decide)])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU])
  have rO := run_outer_S s hblank hm hp hN hK h5 h6
  have hzl := length_zF hp hN hK h5 h6
  have mL : maxLen (storeL s m n p N K) ≤ M := maxLen_update_le _ _ _ mS (by
    rw [hzl, show m * p * (N * K) = m * (p * (N * K)) by ring]; omega)
  simp only [prog, seqs, exactTime_seq]
  rw [rU, rK, rZ, show storeZ m n p N K (VecMat.storeK K (storeU s m n p N K)) =
    storeS s m n p N K from rfl, rO,
    show Function.update (storeS s m n p N K) 28 (zF m n p N K (s 5) (s 6)) = storeL s m n p N K
      from rfl]
  have t1 := exactTime_setU_le s hblank hs (by rw [h0]; exact hm') (by rw [h1]; exact hn')
    (by rw [h2]; exact hp') (by rw [h3]; omega) (by rw [h4]; omega)
  have t2 := VecMat.exactTime_setK_le _ mU
  have t3 := exactTime_setZ_le (m := m) (n := n) (p := p) (N := N) (K := K)
    (VecMat.storeK K (storeU s m n p N K))
    (by simp [VecMat.storeK, storeU, hb 9 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 26 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 28 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 29 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 30 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 37 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 36 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 39 (by decide)])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU]) mK (by omega) hm hp hK
  have t4 : exactTime MatLoops.outer (storeS s m n p N K) ≤ 300 * (wM K N n m p * (M + 1)) := by
    refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ MatLoops.noGrow_outer _ mS)).trans ?_
    rw [MatLoops.cnt_outer M (L := N * K) (n := n) (m := m) (p := p) hK hN _ (by simp [storeS, storeZ])
      (by simp [storeS, storeZ]) (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])]
    exact cOut_le M K N n m p hK hN hm hp
  have hE : 0 < m * (p * N) := Nat.mul_pos hm (Nat.mul_pos hp hN)
  have t5 : exactTime canP (storeL s m n p N K) ≤
      2 * M + 3 + 100 * (m * (p * N) * K) * (M + 1) := by
    refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_canP _ mL)).trans ?_
    rw [cnt_canP M hK hE _ (by simp [storeL, storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeL, storeS, storeZ])]
    have := VecMat.cElem_le M K (m * (p * N)) hK hE
    omega
  have mC : maxLen (run canP (storeL s m n p N K)) ≤ M :=
    (maxLen_run_noGrow noGrow_canP _).trans mL
  have t6 := (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_finP _ mC)).trans
    (le_of_eq (cnt_finP M _))
  have p1 : 100 * (m * (p * N) * K) * (M + 1) ≤ 100 * (M + 1) * (M + 1) := by
    have : m * (p * N) * K ≤ M + 1 := by
      rw [show m * (p * N) * K = m * (p * (N * K)) by ring]; omega
    have := Nat.mul_le_mul_right (M + 1) (Nat.mul_le_mul_left 100 this)
    simpa [Nat.mul_assoc] using this
  have p2 : 100 * (2 * M + 1) * (M + 1) ≤ 200 * (M + 1) * (M + 1) := by nlinarith
  have q1 : ∀ c, c * (M + 1) * (M + 1) = c * ((M + 1) * (M + 1)) := fun c => by ring
  have q2 : M + 1 ≤ (M + 1) * (M + 1) := Nat.le_mul_of_pos_left _ (by omega)
  rw [q1] at p1 p2 t3 ⊢
  omega

/-- **Lower bound on the time**: the loops sweep the copies of `X` and `Y` and the zero word of
the queue, `W = m p n N L + m p L` primitives each. -/
theorem le_exactTime_prog (s : Store 40) (hblank : ∀ i : Fin 40, 7 ≤ i.val → s i = [])
    {m n p N K : ℕ} (h0 : bitsVal (s 0) = m) (h1 : bitsVal (s 1) = n) (h2 : bitsVal (s 2) = p)
    (h3 : bitsVal (s 3) = N) (h4 : bitsVal (s 4) = K) (hm : 0 < m) (hp : 0 < p) (hN : 0 < N)
    (hK : 0 < K) (h5 : (s 5).length = m * (n * (N * K))) (h6 : (s 6).length = p * (n * (N * K))) :
    10 * (wM K N n m p * ((s 5).length + (s 6).length + m * p * (N * K))) ≤
      3 * exactTime prog s := by
  have hb := fun (i : Fin 40) (h : 7 ≤ i.val) => hblank i h
  have rU := run_setU s hblank
  rw [h0, h1, h2, h3, h4] at rU
  have rK := VecMat.run_setK K (storeU s m n p N K) (by simp [storeU])
  have rZ := run_setZ (m := m) (n := n) (p := p) (N := N) (K := K)
    (VecMat.storeK K (storeU s m n p N K))
    (by simp [VecMat.storeK, storeU, hb 9 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 26 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 28 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 29 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 30 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 37 (by decide)])
    (by simp [VecMat.storeK, storeU, hb 39 (by decide)])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU]) (by simp [VecMat.storeK, storeU])
    (by simp [VecMat.storeK, storeU])
  simp only [prog, seqs, exactTime_seq]
  rw [rU, rK, rZ, show storeZ m n p N K (VecMat.storeK K (storeU s m n p N K)) =
    storeS s m n p N K from rfl]
  have lb : ∀ i : Fin 40, MatLoops.outer.Preserves i →
      10 * (wM K N n m p * (storeS s m n p N K i).length) ≤
        exactTime MatLoops.outer (storeS s m n p N K) := by
    intro i hi
    have := cnt_le_exactTime _ _ (maxGe_of_preserves MatLoops.outer MatLoops.coinFree_outer hi
      (storeS s m n p N K))
    rw [MatLoops.cnt_outer _ (L := N * K) (n := n) (m := m) (p := p) hK hN _ (by simp [storeS, storeZ])
      (by simp [storeS, storeZ]) (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])
      (by simp [storeS, storeZ, VecMat.storeK, storeU])] at this
    exact (le_cOut _ K N n m p).trans this
  have l29 := lb 29 (preserves_of_preservesB rfl)
  have l30 := lb 30 (preserves_of_preservesB rfl)
  have l38 := lb 38 (preserves_of_preservesB rfl)
  have e29 : storeS s m n p N K 29 = s 5 := by simp [storeS, storeZ, VecMat.storeK, storeU]
  have e30 : storeS s m n p N K 30 = s 6 := by simp [storeS, storeZ, VecMat.storeK, storeU]
  have e38 : (storeS s m n p N K 38).length = m * p * (N * K) := by simp [storeS, storeZ]
  rw [e29] at l29
  rw [e30] at l30
  rw [e38] at l38
  have e : 10 * (wM K N n m p * ((s 5).length + (s 6).length + m * p * (N * K))) =
      10 * (wM K N n m p * (s 5).length) + 10 * (wM K N n m p * (s 6).length) +
        10 * (wM K N n m p * (m * p * (N * K))) := by ring
  rw [e]
  omega

/-! ### Well-formedness and obliviousness -/

theorem wf_prog : prog.WF := wf_of_wfB rfl
theorem coinFree_prog : prog.CoinFree := rfl

/-- The public tapes: the parameters and the copy of them that `unaryB` branches on. -/
def pubP : Finset (Fin 40) := {0, 1, 2, 3, 4, 7}

theorem obl_outer : MatLoops.outer.Obl := by
  simp only [MatLoops.outer, MatLoops.oBody, MatLoops.mid, MatLoops.mBody, MatLoops.inner,
    MatLoops.iBody, seqs, cloop, swapG, loadG, swapStep, loadStep, push, sin, takeHead, setZero]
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
      ObP pubP (unaryB src 7 9 dst 39) := fun hs hd =>
    obp_unaryB hs (by decide) (by decide) hd (by decide)
  refine .seq (.seq (hu (by decide) (by decide)) (.seq (hu (by decide) (by decide))
    (.seq (hu (by decide) (by decide)) (.seq (hu (by decide) (by decide))
    (hu (by decide) (by decide)))))) (.seq ?_ (.seq ?_ (.seq ?_ (.seq ?_ ?_))))
  · simp only [VecMat.setK, seqs, setZero]; obp_tac
  · simp only [setZ, setC, VecMat.crep, rep, fill, seqs]; obp_tac
  · refine ObP.of_obl obl_outer MatLoops.coinFree_outer fun t ht => ?_
    simp only [pubP, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  · refine ObP.of_obl obl_canP coinFree_canP fun t ht => ?_
    simp only [pubP, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB rfl
  · simp only [finP, seqs]; obp_tac

end SigabaNeo.ComponentMachines.RingArithmetic.MatMul
