import SigabaNeoStd.Circuit.RingOps.Impl.RingAutBody

/-!
# `Aut` on column primitives: the run of the program

The element loop (`run_nloop`), the setup of the main branch and the runs of the three branches
(`run_prog`).
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

/-- The results of the first `r` elements. -/
def resL (N K d : ℕ) (X : List Bool) (r : ℕ) : List Bool :=
  (List.range r).flatMap fun i => canonW N K (autW N K d ((rot (i * (N * K)) X).take (N * K)))

theorem length_resL (N K d : ℕ) (X : List Bool) : ∀ r, (resL N K d X r).length = r * (N * K)
  | 0 => by simp [resL]
  | r + 1 => by
    rw [resL, List.range_succ, List.flatMap_append, List.length_append, ← resL,
      length_resL N K d X r]
    simp [length_canonW, Nat.succ_mul]

theorem resL_succ (N K d : ℕ) (X : List Bool) (r : ℕ) : resL N K d X (r + 1) =
    resL N K d X r ++ canonW N K (autW N K d ((rot (r * (N * K)) X).take (N * K))) := by
  simp [resL, List.range_succ, List.flatMap_append]

/-- The store after `r` elements. -/
def nlG (S : Tape.Store 59) (n N K d : ℕ) (X : List Bool) (r : ℕ) : Tape.Store 59 :=
  Function.update (Function.update S 40 (rot (r * (N * K)) X)) 44
    (rep ((n - r) * (N * K)) false ++ resL N K d X r)

theorem Inv_nlG {S : Tape.Store 59} {n N K G d : ℕ} {E X : List Bool} (h : Inv S N K G d E)
    (r : ℕ) (w : List Bool) : Inv (Function.update (nlG S n N K d X r) 11 w) N K G d E :=
  ((h.update 40 (by simp) _).update 44 (by simp) _).update 11 (by simp) w

theorem nloop_step (S : Tape.Store 59) {n N K G d : ℕ} {E X : List Bool} (h : Inv S N K G d E)
    (hX : X.length = n * (N * K)) (r : ℕ) (hr : r < n) (w : List Bool) :
    run body (Function.update (nlG S n N K d X r) 11 w) =
      Function.update (nlG S n N K d X (r + 1)) 11 w := by
  have hrK : r * (N * K) + N * K ≤ n * (N * K) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr
  have hnr : (n - r) * (N * K) = N * K + (n - (r + 1)) * (N * K) := by
    rw [show n - r = 1 + (n - (r + 1)) by omega, Nat.add_mul, Nat.one_mul]
  rw [run_body _ (Inv_nlG h r w) (xs := rot (r * (N * K)) X)
    (y := rep ((n - r) * (N * K)) false ++ resL N K d X r)
    (by rw [length_rot _ _ (by omega), hX]; omega) (by simp [hnr]; omega)
    (by simp only [rep]; rw [hnr, List.replicate_add, List.append_assoc,
      List.take_append_of_le_length (by simp), List.take_of_length_le (by simp)])
    (by simp [nlG]) (by simp [nlG])]
  simp only [rep]
  rw [hnr, List.replicate_add, List.append_assoc, List.drop_append_of_le_length (by simp),
    List.drop_of_length_le (by simp), List.nil_append, rot_rot (by rw [hX]; exact hrK),
    ← Nat.succ_mul, List.append_assoc, ← resL_succ]
  funext i; simp only [nlG, Function.update_apply]; split_ifs <;> simp_all

theorem nlG_zero (S : Tape.Store 59) {n N K d : ℕ} {X : List Bool} (h40 : S 40 = X)
    (h44 : S 44 = rep (n * (N * K)) false) : nlG S n N K d X 0 = S := by
  funext i; simp only [nlG, Function.update_apply]; split_ifs <;> simp_all [resL, rot_zero]

/-- **The element loop.** -/
theorem run_nloop (S : Tape.Store 59) {n N K G d : ℕ} {E X : List Bool} (h : Inv S N K G d E)
    (hX : X.length = n * (N * K)) (h10 : S 10 = rep n) (h11 : S 11 = []) (h40 : S 40 = X)
    (h44 : S 44 = rep (n * (N * K)) false) :
    run (cloop 11 10 body) S = Function.update S 44 (resL N K d X n) := by
  have r := run_cloop 11 10 body (nlG S n N K d X) S (nlG_zero S h40 h44)
    (by simp [nlG, h11]) (fun r hr w => by
      rw [h10, List.length_replicate] at hr
      exact nloop_step S h hX r hr w)
  rw [r, h10, List.length_replicate]
  have e : rot (n * (N * K)) X = X := by rw [← hX]; exact rot_length X
  funext i; simp only [nlG, Function.update_apply, e, Nat.sub_self, Nat.zero_mul]
  split_ifs <;> simp_all

theorem run_clr7 (s : Tape.Store 59) : run clr7 s = fun i => if i.val < 7 then s i else [] := by
  funext i
  fin_cases i <;> rfl

/-! ### The main branch -/

/-- The tapes at the start. -/
def store0 (n N K W j neg : ℕ) (X : List Bool) : Tape.Store 59 := fun i =>
  [pw n, pw N, pw K, pw W, pw j, pw neg, X].getD i.val []

/-- The exponent word. -/
abbrev eW (W j neg : ℕ) : List Bool := bw (Nat.size W + Nat.size j + 1) (expOf W j neg)

/-- The tapes after `setUn`, `setQ` and `setE`. -/
def stT (n N K W j neg : ℕ) (X : List Bool) : Tape.Store 59 :=
  Function.update (Function.update (Function.update (Function.update (store0 n N K W j neg X) 10
    (rep n)) 12 (bw (Nat.size N + 3) (2 * N))) 13 (bw (Nat.size N + 3) 1)) 15 (eW W j neg)

/-- The exponent `d = g^e mod 2N`. -/
def dOf (N W j neg : ℕ) : ℕ := (gGen N W % (2 * N)) ^ expOf W j neg % (2 * N)

theorem expOf_lt (W j neg : ℕ) : expOf W j neg < 2 ^ (Nat.size W + Nat.size j + 1) := by
  have h1 := lt_two_pow_size W
  have h2 := lt_two_pow_size j
  have h3 : 2 ^ Nat.size W ≤ 2 ^ (Nat.size W + Nat.size j + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 2 ^ Nat.size j ≤ 2 ^ (Nat.size W + Nat.size j + 1) :=
    Nat.pow_le_pow_right (by norm_num) (by omega)
  unfold expOf; split_ifs <;> omega

theorem bitsVal_eW (W j neg : ℕ) : bitsVal (eW W j neg) = expOf W j neg :=
  bitsVal_bw (expOf_lt W j neg)

theorem two_mul_lt_size3 (N : ℕ) : 2 * N < 2 ^ (Nat.size N + 3) :=
  lt_of_lt_of_le (two_mul_lt_size N) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem two_mul_lt_size2 (N : ℕ) : 2 * N < 2 ^ (Nat.size N + 2) :=
  lt_of_lt_of_le (two_mul_lt_size N) (Nat.pow_le_pow_right (by norm_num) (by omega))

/-- **The main branch with `K ≥ 1`.** -/
theorem run_pK1 {n N K W j neg : ℕ} {X : List Bool} (hN : 1 ≤ N)
    (hX : X.length = n * (N * K)) :
    run pK1 (stT n N K W j neg X) = fun i =>
      if i.val < 6 then store0 n N K W j neg X i
      else if i.val = 6 then resL N K (dOf N W j neg) X n else [] := by
  set T := stT n N K W j neg X with hT
  set G := gGen N W % (2 * N) with hG
  set d := dOf N W j neg with hd
  have hGl : G < 2 * N := Nat.mod_lt _ (by omega)
  have hdl : d < 2 * N := Nat.mod_lt _ (by omega)
  have hrun : run pK1 T = run fin (run (cloop 11 10 body) (run setK (run setM (run setZ
      (run setD (run expo (run setG (run setU T)))))))) := rfl
  rw [hrun]
  rw [run_setU T (N := N) (K := K) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT, store0])]
  rw [run_setG _ (N := N) (W := W) hN (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT]) (by simp [T, stT]) (by simp) (by simp [T, stT, store0])
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])]
  rw [← hG]
  rw [run_expo _ (w := Nat.size N + 2) (E := eW W j neg) (two_mul_lt_size2 N) (by omega) hGl (by simp [T, stT])
    (by simp [T, stT]) (by simp) (by simp [T, stT]) (by simp [T, stT, store0])
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])]
  rw [bitsVal_eW, show G ^ expOf W j neg % (2 * N) = d from rfl]
  rw [run_setD _ (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp [T, stT, store0])]
  rw [show (Function.update (Function.update (Function.update (Function.update (Function.update T
    30 (rep K)) 31 (rep N)) 32 (rep (2 * N))) 14 (bw (Nat.size N + 3) G)) 16
      (bw (Nat.size N + 3) d)) 16 = bw (Nat.size N + 3) d by simp,
    bitsVal_bw (by have := two_mul_lt_size3 N; omega)]
  rw [run_setZ _ (N := N) (K := K) (X := X) (by simp [T, stT, store0]) (by simp) (by simp)
    (by simp [T, stT, store0]) (by simp [T, stT, store0]) (by simp [T, stT, store0])]
  rw [run_setM _ (N := N) (K := K) hN (by simp) (by simp)]
  rw [run_setK _ (K := K) (by simp)]
  rw [hX]
  refine (congrArg (run fin) (run_nloop _ (n := n) (G := G) (d := d) (E := eW W j neg) ?_ hX
    (by simp [T, stT]) (by simp [T, stT, store0]) (by simp [T, stT, store0])
    (by simp))).trans ?_
  · constructor <;> first | omega | (simp [T, stT, store0]; done) | skip
    rw [bitsVal_eW]; rfl
  · rw [fin, run_seq, run_copy, run_clr7]
    funext i
    fin_cases i <;> simp [T, stT, store0]

/-! ### The three branches -/

theorem run_setUn (n N K W j neg : ℕ) (X : List Bool) :
    run setUn (store0 n N K W j neg X) = Function.update (store0 n N K W j neg X) 10 (rep n) := by
  rw [setUn, run_unaryB' _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by simp [store0]) (by simp [store0]) (by simp [store0]) (by simp [store0])]
  rw [show store0 n N K W j neg X 0 = pw n from rfl, bitsVal_pw]

theorem pw_ne_nil {v : ℕ} (h : 1 ≤ v) : pw v ≠ [] := by
  intro e
  have := congrArg List.length e
  rw [Component.length_bitsBE, List.length_nil, Nat.size_eq_zero] at this
  omega

theorem pw_zero : pw 0 = [] := by simp [Component.bitsBE]

theorem run_pre {n N K W j neg : ℕ} {X : List Bool} (hN : 1 ≤ N) :
    run (seq setQ setE) (Function.update (store0 n N K W j neg X) 10 (rep n)) =
      stT n N K W j neg X := by
  rw [run_seq, run_setQ _ (N := N) (by simp [store0])]
  rw [run_setE _ (W := W) (j := j) (neg := neg) (by simp [store0]) (by simp [store0])
    (by simp [store0]) (by simp [store0]) (by simp [store0]) (by simp [store0])
    (by simp [store0])]
  rfl

/-- **The run with `N, K ≥ 1`.** -/
theorem run_prog_main {n N K W j neg : ℕ} {X : List Bool} (hN : 1 ≤ N) (hK : 1 ≤ K)
    (hX : X.length = n * (N * K)) :
    run prog (store0 n N K W j neg X) = fun i =>
      if i.val < 6 then store0 n N K W j neg X i
      else if i.val = 6 then resL N K (dOf N W j neg) X n else [] := by
  have e : run prog (store0 n N K W j neg X) = run (.ifBlank 2 pK0 pK1)
      (run (seq setQ setE) (run setUn (store0 n N K W j neg X))) := by
    simp only [prog, pMain, seqs, run_seq, run_ifBlank, run_setUn]
    rw [if_neg (by simpa [store0] using pw_ne_nil hN)]
  rw [e, run_setUn, run_pre hN, run_ifBlank, if_neg (by simpa [stT, store0] using pw_ne_nil hK),
    run_pK1 hN hX]

/-- **The run with `N ≥ 1`, `K = 0`.** -/
theorem run_prog_K0 {n N W j neg : ℕ} {X : List Bool} (hN : 1 ≤ N) (hX : X = []) (i : Fin 59)
    (hi : 6 ≤ i.val) : run prog (store0 n N 0 W j neg X) i = [] := by
  have e : run prog (store0 n N 0 W j neg X) = run (.ifBlank 2 pK0 pK1)
      (run (seq setQ setE) (run setUn (store0 n N 0 W j neg X))) := by
    simp only [prog, pMain, seqs, run_seq, run_ifBlank, run_setUn]
    rw [if_neg (by simpa [store0] using pw_ne_nil hN)]
  rw [e, run_setUn, run_pre hN, run_ifBlank, if_pos (by simp [stT, store0, pw_zero])]
  have e2 : run pK0 (stT n N 0 W j neg X) = run clr7 (run (cloop 11 10 expo)
      (run (.prim (.copy 14 13)) (stT n N 0 W j neg X))) := rfl
  rw [e2, run_clr7]
  dsimp only
  split_ifs with h7
  · have hi6 : i = 6 := Fin.ext (by omega)
    subst hi6
    rw [run_eq_of_preserves (cloop 11 10 expo) rfl (preserves_of_preservesB (by decide)) _]
    simp [stT, store0, hX]
  · rfl

theorem run_cloop_skip (s : Tape.Store 59) (h11 : s 11 = []) (h26 : s 26 = []) :
    run (cloop 11 10 skip) s = s :=
  run_cloop 11 10 skip (fun _ => s) s rfl h11 fun _ _ w => by
    simp only [skip, run_prim, Prim.apply]
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

/-- **The run with `N = 0`.** -/
theorem run_prog_N0 {n K W j neg : ℕ} {X : List Bool} (hX : X = []) (i : Fin 59)
    (hi : 6 ≤ i.val) : run prog (store0 n 0 K W j neg X) i = [] := by
  have e : run prog (store0 n 0 K W j neg X) = run (.prim (.clear 10)) (run (cloop 11 10 skip)
      (run setUn (store0 n 0 K W j neg X))) := by
    simp only [prog, run_seq, run_ifBlank, run_setUn]
    rw [if_pos (by simp [store0, pw_zero])]
    rfl
  rw [e, run_setUn, run_cloop_skip _ (by simp [store0]) (by simp [store0])]
  simp only [run_prim, Prim.apply, Function.update_idem]
  rw [Function.update_eq_self_iff.mpr (by simp [store0])]
  simp only [store0]
  by_cases h6 : i.val = 6
  · rw [h6]; simp [hX]
  · rw [List.getD_eq_default _ _ (by simp; omega)]

end AutTM

end SigabaNeo.Circuit.RingOps
