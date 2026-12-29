import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Impl.RingAutBranch
import PE.ExpLUT.Impl.Arith.VecMat
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# `Aut` on column primitives

`y_r = σ_{g^e}(x_r)` for the `n` ring elements of `x` in `ℤ_{2^K − 1}[X]/(X^N + 1)`, with
`g = 1 + 2N/W` and `e = expOf W j neg`. The machine has 59 tapes (`0`–`5` the parameters
`n N K W j neg`, `6` `x`, then work tapes) and first reads tape `0`:

* `n = 0`: a single primitive clearing the blank tape `6` alone, `4` steps in all;
* otherwise the program `AutTM.prog`. With `N = 0` it runs `n` rounds of one primitive; with
  `K = 0` it runs `n` rounds of the square-and-multiply of `d = g^e mod 2N`; otherwise it computes
  `d` once and, per element, `X^{-d}`-twisted Horner rounds (`Θ(N² K)` primitives) after a fresh
  square-and-multiply round (`Θ((|W| + |j|) |N|)` primitives), and canonicalises. Every primitive
  sweeps all tapes, whose words have length `Θ(n N K + n + 4N + K + Σ |param|)`.

Cost, with `c(v) = ⌈log₂(v + 1)⌉` the bit length of `v`:
`n ((c W + c j + 1) c N + N² K + 1) (n N K + n + c n + c N + c K + c W + c j + c neg + 1)`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices.Algo.NegaG
open SigabaNeo.ComponentMachines.ExpLUTArith SigabaNeo.ComponentMachines.ExpLUTAut
open SigabaNeo.Lattices (gGen aut aut_mod_two_n)

namespace AutTM

/-! ### Ring words -/

theorem length_rlist' (N K n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).length = n * N := by
  simp [rlist, rcoefs, List.length_flatMap, List.sum_replicate]

theorem coeffs_relems' (N K : ℕ) (x : List ℕ) (r i : ℕ) (hi : i < N) :
    (relems N K x r).coeffs ⟨i, hi⟩ = ((x.getD (r * N + i) 0 : ℕ) : ZMod (modQ K)) := by
  simp [relems, relem, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem length_flatMap_bitsBE' (K : ℕ) (x : List ℕ) :
    (x.flatMap (Component.bitsBE K)).length = x.length * K := by
  simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]

theorem relems_eq' {N K : ℕ} {x : List ℕ} (hx : ∀ v ∈ x, v < 2 ^ K) {a : ℕ}
    (ha : (a + 1) * N ≤ x.length) :
    relems N K x a = decW N K (blkW (N * K) a (x.flatMap (Component.bitsBE K))) := by
  refine ext_coefG fun i hi => ?_
  have hlt : a * N + i < x.length := by rw [Nat.succ_mul] at ha; omega
  rw [coefG_of_lt _ hi, coeffs_relems', coefG_decW _ hi, ExpLUTArith.VecMat.blk_blkW _ hi,
    Pointwise.blk_flatMap hx hlt]

theorem rcoefs_decW {N K : ℕ} (hK : 0 < K) (v : List Bool) :
    rcoefs N K (decW N K v) = (List.range N).map fun i => canonV K (blk K i v) := by
  refine List.ext_getElem (by simp [rcoefs]) fun i h1 h2 => ?_
  have hi : i < N := by simpa [rcoefs] using h1
  simp only [rcoefs, List.getElem_ofFn, List.getElem_map, List.getElem_range]
  have hv := blk_lt K i v
  rw [← coefG_of_lt _ hi, coefG_decW _ hi]
  change ((blk K i v : ℕ) : ZMod (2 ^ K - 1)).val % 2 ^ K = _
  rw [← canonV_eq_val hK hv]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Pointwise.canonV_le _ _) hv)

/-- **The meaning** as the word of the main branch. -/
theorem meaning_eq {n N K W j neg : ℕ} (hN : 0 < N) (hK : 0 < K) {x : List ℕ}
    (hx : ∀ v ∈ x, v < 2 ^ K) (hxl : x.length = n * N) :
    (rlist N K n fun r => sigmaE N K W (expOf W j neg) (relems N K x r)).flatMap (Component.bitsBE K) =
      resL N K (dOf N W j neg) (x.flatMap (Component.bitsBE K)) n := by
  unfold rlist resL
  rw [List.flatMap_assoc]
  refine List.flatMap_congr fun r hr => ?_
  have hr' := List.mem_range.mp hr
  set X := x.flatMap (Component.bitsBE K) with hXd
  have hXl : X.length = n * (N * K) := by rw [hXd, length_flatMap_bitsBE', hxl, Nat.mul_assoc]
  have hle : r * (N * K) + N * K ≤ X.length := by
    rw [hXl, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hr'
  have hw : (rot (r * (N * K)) X).take (N * K) = blkW (N * K) r X := by
    rw [take_rot hle]; rfl
  have hwl : ((rot (r * (N * K)) X).take (N * K)).length = N * K := by
    rw [List.length_take, length_rot _ _ (by omega)]; omega
  have hf : sigmaE N K W (expOf W j neg) (relems N K x r) =
      decW N K (autW N K (dOf N W j neg) ((rot (r * (N * K)) X).take (N * K))) := by
    rw [decW_autW hN _ hwl, sigmaE, ← aut_mod_two_n (gGen N W ^ expOf W j neg), Nat.pow_mod, hw,
      relems_eq' hx (by rw [hxl]; exact Nat.mul_le_mul_right N hr')]
    rfl
  dsimp only
  rw [hf, rcoefs_decW hK, List.flatMap_map]
  rfl

/-! ### The shape of the Component -/

theorem env_eq (n N K W j neg : ℕ) :
    Aut.env [n, N, K, W, j, neg] "n" = n ∧ Aut.env [n, N, K, W, j, neg] "N" = N ∧
      Aut.env [n, N, K, W, j, neg] "K" = K ∧ Aut.env [n, N, K, W, j, neg] "W" = W ∧
      Aut.env [n, N, K, W, j, neg] "j" = j ∧ Aut.env [n, N, K, W, j, neg] "neg" = neg := by
  simp [Component.env, Aut, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Aut.Admissible ps xs) :
    ∃ n N K W j neg x, ps = [n, N, K, W, j, neg] ∧ xs = [x] ∧ x.length = n * N ∧
      ∀ v ∈ x, v < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [show Aut.params = ["n", "N", "K", "W", "j", "neg"] from rfl] at hps
  rw [show Aut.inputs = [pt "x" (.mul "n" "N") "K"] from rfl] at hxl hsh
  match ps, xs, hps, hxl with
  | [n, N, K, W, j, neg], [x], _, _ =>
    obtain ⟨e1, e2, e3, -⟩ := env_eq n N K W j neg
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval, e1, e2, e3] at hsh
    exact ⟨n, N, K, W, j, neg, x, rfl, rfl, hsh.1, hsh.2⟩

theorem inputStore_eq (n N K W j neg : ℕ) (x : List ℕ) :
    Aut.inputStore 59 [n, N, K, W, j, neg] [x] =
      store0 n N K W j neg (x.flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3, -⟩ := env_eq n N K W j neg
  funext i
  simp [Component.inputStore, Component.words, pt, Size.eval, e3, store0,
    show Aut.inputs = [pt "x" (.mul "n" "N") "K"] from rfl]

theorem outputStore_eq (n N K W j neg : ℕ) (l : List ℕ) (i : Fin 59) (hi : 6 ≤ i.val) :
    Aut.outputStore 59 [n, N, K, W, j, neg] [l] i =
      if i.val = 6 then l.flatMap (Component.bitsBE K) else [] := by
  obtain ⟨e1, e2, e3, -⟩ := env_eq n N K W j neg
  simp only [Component.outputStore, Component.words, show Aut.outputs = [pt "y" (.mul "n" "N") "K"] from rfl,
    pt, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Size.eval, e3,
    List.cons_append, List.nil_append]
  split_ifs with h6
  · rw [show i.val = 6 from h6]; rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem canon_eq (n N K W j neg : ℕ) :
    canon Aut 59 [n, N, K, W, j, neg] =
      store0 n N K W j neg ((List.replicate (n * N) 0).flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3, -⟩ := env_eq n N K W j neg
  rw [canon, show Aut.zeroInputs [n, N, K, W, j, neg] = [List.replicate (n * N) 0] by
      simp [Component.zeroInputs, pt, Size.eval, e1, e2, show Aut.inputs = [pt "x" (.mul "n" "N") "K"]
        from rfl], inputStore_eq]

/-! ### The machine -/

/-- One primitive on tape `x`. -/
def triv : Prog 1 := .prim (.clear 0)

/-- The tape `x`. -/
def e6 : Fin 1 ↪ Fin 59 := ⟨fun _ => 6, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Clear tape `x`. -/
noncomputable def clr := (Exact.detOf (compile triv)).extendTapes e6

/-- Read tape `n`: the program if it is not blank, the clearing of `x` otherwise. -/
noncomputable def tm := MultiTapeTM.branch 0 (Exact.detOf (compile prog)) clr

/-- The exact number of steps. -/
noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then 4 else exactTime prog (canon Aut 59 ps) + 1

theorem exactTime_triv (s : Tape.Store 59) (h : s 6 = []) :
    exactTime triv (fun j => s (e6 j)) = 3 := by
  have hm : maxLen (fun j => s (e6 j)) = 0 :=
    Nat.le_zero.mp ((maxLen_le_iff _ _).mpr fun j => by show (s 6).length ≤ 0; simp [h])
  simp [triv, exactTime, hm, Prim.pad]

theorem blank_store0 (n N K W j neg : ℕ) (X : List Bool) (i : Fin 59) (hi : 7 ≤ i.val) :
    store0 n N K W j neg X i = [] :=
  List.getD_eq_default _ _ (by simp; omega)

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 59 _)).Implements Aut steps := by
  have hr : ∀ ps, Aut.randAt ps = 0 := fun ps => by simp [Component.randAt, Aut, Size.eval]
  refine implements_det tm Aut steps hr fun ps xs hx => ?_
  obtain ⟨n, N, K, W, j, neg, x, rfl, rfl, hx1, hxv⟩ := admissible hx
  have hs := inputStore_eq n N K W j neg x
  set X := x.flatMap (Component.bitsBE K) with hX
  set S := store0 n N K W j neg X with hS
  have hXl : X.length = n * (N * K) := by rw [hX, length_flatMap_bitsBE', hx1, Nat.mul_assoc]
  set l := rlist N K n fun r => sigmaE N K W (expOf W j neg) (relems N K x r) with hl
  have hmean : Aut.meaning [n, N, K, W, j, neg] [x] [] = [l] := rfl
  have hll : (l.flatMap (Component.bitsBE K)).length = n * (N * K) := by
    rw [length_flatMap_bitsBE', hl, length_rlist', Nat.mul_assoc]
  rw [hs, hmean]
  have e0 : S 0 = pw n := rfl
  by_cases hn : n = 0
  · subst hn
    have h0 : S 0 = [] := by rw [e0]; simp [Component.bitsBE]
    have h6 : S 6 = [] := List.eq_nil_of_length_eq_zero (by show X.length = 0; rw [hXl]; simp)
    have hst : steps [0, N, K, W, j, neg] = exactTime triv (fun j => S (e6 j)) + 1 := by
      rw [exactTime_triv S h6]; simp [steps, par]
    refine ⟨_, hst ▸ detRun_branch_eq h0 (detRun_progE e6 triv trivial rfl S), ?_⟩
    intro i hi
    replace hi : 6 ≤ i.val := by simpa using hi
    have hz : l.flatMap (Component.bitsBE K) = [] :=
      List.eq_nil_of_length_eq_zero (by rw [hll]; simp)
    rw [outputStore_eq 0 N K W j neg l i hi, hz, ite_self]
    by_cases hi6 : i = 6
    · subst hi6
      rw [show (6 : Fin 59) = e6 0 from rfl, place_apply_embed]
      simp [triv, run_prim, Prim.apply]
    · have hn : i ∉ Set.range e6 := by
        rintro ⟨j, rfl⟩; exact hi6 rfl
      rw [place_apply_of_not_mem _ _ _ hn]
      exact blank_store0 0 N K W j neg X i
        (by have : i.val ≠ 6 := fun h => hi6 (Fin.ext h); omega)
  have h0 : S 0 ≠ [] := by rw [e0]; exact pw_ne_nil (by omega)
  have hst : steps [n, N, K, W, j, neg] = exactTime prog S + 1 := by
    have ha := (obp_prog.agree (agree_canon Aut paramOrBlank_pubP hx)).1
    rw [hs] at ha
    simp [steps, par, hn, ha]
  refine ⟨run prog S, hst ▸ detRun_branch_ne h0 (detRun_prog prog wf_prog coinFree_prog S), ?_⟩
  intro i hi
  replace hi : 6 ≤ i.val := by simpa using hi
  rw [outputStore_eq n N K W j neg l i hi]
  by_cases hN : N = 0
  · subst hN
    have hX0 : X = [] := List.eq_nil_of_length_eq_zero (by rw [hXl]; simp)
    have hz : l.flatMap (Component.bitsBE K) = [] := List.eq_nil_of_length_eq_zero (by rw [hll]; simp)
    rw [hz, ite_self]
    exact run_prog_N0 hX0 i hi
  by_cases hK : K = 0
  · subst hK
    have hX0 : X = [] := List.eq_nil_of_length_eq_zero (by rw [hXl]; simp)
    have hz : l.flatMap (Component.bitsBE 0) = [] := List.eq_nil_of_length_eq_zero (by rw [hll]; simp)
    rw [hz, ite_self]
    exact run_prog_K0 (by omega) hX0 i hi
  rw [run_prog_main (by omega) (by omega) hXl]
  dsimp only
  rw [if_neg (by omega)]
  split_ifs
  · rw [hl, meaning_eq (by omega) (by omega) hxv hx1]
  · rfl

/-! ### Running time -/

/-- `⌈log₂ (v + 1)⌉`, the bit length of `v`. -/
def bl (v : String) : Size := .clog2 (.add (.var v) (.const 1))

/-- The cost expression. -/
def costE : Size :=
  .mul (.mul (.var "n")
    (.add (.add (.mul (.add (.add (bl "W") (bl "j")) (.const 1)) (bl "N"))
      (.mul (.mul (.var "N") (.var "N")) (.var "K"))) (.const 1)))
    (.add (.add (.add (.add (.add (.add (.add (.add
      (.mul (.mul (.var "n") (.var "N")) (.var "K")) (.var "n")) (bl "n")) (bl "N")) (bl "K"))
      (bl "W")) (bl "j")) (bl "neg")) (.const 1))

theorem costE_eval (n N K W j neg : ℕ) :
    costE.eval 0 (Aut.env [n, N, K, W, j, neg]) =
      n * ((Nat.size W + Nat.size j + 1) * Nat.size N + N * N * K + 1) *
        (n * N * K + n + Nat.size n + Nat.size N + Nat.size K + Nat.size W + Nat.size j +
          Nat.size neg + 1) := by
  obtain ⟨e1, e2, e3, e4, e5, e6⟩ := env_eq n N K W j neg
  simp only [costE, bl, Size.eval, e1, e2, e3, e4, e5, e6, ← size_eq_clog]

theorem fin_up {c n A F1 L F2 T : ℕ} (hT : T ≤ c * (n * (A * (L + 1)))) (hA : A ≤ 4 * F1)
    (hL : L + 1 ≤ 9 * F2) : T ≤ (36 * c) * (n * F1 * F2) := by
  have h : n * (A * (L + 1)) ≤ n * ((4 * F1) * (9 * F2)) :=
    Nat.mul_le_mul_left n (Nat.mul_le_mul hA hL)
  have e : n * ((4 * F1) * (9 * F2)) = 36 * (n * F1 * F2) := by ring
  have e2 : 36 * c * (n * F1 * F2) = c * (36 * (n * F1 * F2)) := by ring
  rw [e2]
  exact hT.trans (Nat.mul_le_mul_left c (e ▸ h))

theorem fin_low {c n A F1 S T : ℕ} (h : n * (A * S) ≤ c * T) (hA : F1 ≤ A) (hS : 1 ≤ S) :
    n * F1 * (S + 1) ≤ (2 * c) * T := by
  have h1 : n * F1 * (S + 1) ≤ n * A * (2 * S) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left n hA) (by omega)
  have e : n * A * (2 * S) = 2 * (n * (A * S)) := by ring
  have e2 : 2 * c * T = 2 * (c * T) := by ring
  omega

theorem size_pos' {v : ℕ} (h : 1 ≤ v) : 1 ≤ Nat.size v := Nat.size_pos.mpr (by omega)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = Aut.params.length →
    steps ps ≤ C * (costE.eval 0 (Aut.env ps) + 1) ∧
      costE.eval 0 (Aut.env ps) ≤ C * steps ps := by
  refine ⟨1000000, by norm_num, fun ps hps => ?_⟩
  rw [show Aut.params = ["n", "N", "K", "W", "j", "neg"] from rfl] at hps
  match ps, hps with
  | [n, N, K, W, j, neg], _ =>
    rw [costE_eval]
    by_cases hn : n = 0
    · subst hn
      simp [steps, par]
    have hn1 : 1 ≤ n := by omega
    have hst : steps [n, N, K, W, j, neg] =
        exactTime prog (store0 n N K W j neg ((List.replicate (n * N) 0).flatMap
          (Component.bitsBE K))) + 1 := by
      simp [steps, par, hn, canon_eq]
    rw [hst]
    have hXl : ((List.replicate (n * N) 0).flatMap (Component.bitsBE K)).length = n * (N * K) := by
      rw [length_flatMap_bitsBE', List.length_replicate, Nat.mul_assoc]
    have hsn := size_le' n; have hsN := size_le' N; have hsK := size_le' K
    have hsn1 := size_pos' hn1
    by_cases hN : N = 0
    · subst hN
      have hX0 : (List.replicate (n * 0) 0).flatMap (Component.bitsBE K) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hXl]; simp)
      rw [hX0]
      have hu := exactTime_N0_le (K := K) (W := W) (j := j) (neg := neg) hn1
      have hl := le_exactTime_N0 (K := K) (W := W) (j := j) (neg := neg) hn1
      unfold L1 at hu
      simp only [Nat.size_zero, Nat.mul_zero, Nat.zero_mul, Nat.add_zero, Nat.zero_add,
        Nat.mul_one]
      generalize exactTime prog (store0 n 0 K W j neg []) = T at hu hl ⊢
      have e : n * (n + Nat.size n + Nat.size K + Nat.size W + Nat.size j + Nat.size neg + 1) =
          n * (n + Nat.size n + Nat.size K + Nat.size W + Nat.size j + Nat.size neg) + n := by ring
      have hnn : n ≤ n * (n + Nat.size n + Nat.size K + Nat.size W + Nat.size j + Nat.size neg) :=
        Nat.le_mul_of_pos_right n (by omega)
      constructor <;> omega
    have hN1 : 1 ≤ N := by omega
    have hsN1 := size_pos' hN1
    by_cases hK : K = 0
    · subst hK
      have hX0 : (List.replicate (n * N) 0).flatMap (Component.bitsBE 0) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [hXl]; simp)
      rw [hX0]
      have hu := exactTime_K0_le (W := W) (j := j) (neg := neg) hN1 hn1
      have hl := le_exactTime_K0 (W := W) (j := j) (neg := neg) hN1 hn1
      simp only [Nat.size_zero, Nat.mul_zero, Nat.add_zero, Nat.zero_add]
      generalize exactTime prog (store0 n N 0 W j neg []) = T at hu hl ⊢
      have hA : (Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) ≤
          4 * ((Nat.size W + Nat.size j + 1) * Nat.size N + 1) := by nlinarith
      have hA' : (Nat.size W + Nat.size j + 1) * Nat.size N + 1 ≤
          (Nat.size W + Nat.size j + 1) * (Nat.size N + 2 + 1) := by nlinarith
      have u := fin_up hu hA (F2 := n + Nat.size n + Nat.size N + Nat.size W + Nat.size j +
        Nat.size neg + 1) (by unfold L0; omega)
      have w := fin_low hl hA' (by omega)
      constructor <;> omega
    have hK1 : 1 ≤ K := by omega
    have hu := exactTime_main_le (W := W) (j := j) (neg := neg) hN1 hK1 hn1 hXl
    have hl := le_exactTime_main (W := W) (j := j) (neg := neg) hN1 hK1 hn1 hXl
    generalize exactTime prog (store0 n N K W j neg ((List.replicate (n * N) 0).flatMap
      (Component.bitsBE K))) = T at hu hl ⊢
    have hA : Af N K W j ≤ 4 * ((Nat.size W + Nat.size j + 1) * Nat.size N + N * N * K + 1) := by
      unfold Af; nlinarith
    have hA' : (Nat.size W + Nat.size j + 1) * Nat.size N + N * N * K + 1 ≤ Af N K W j := by
      unfold Af; nlinarith
    have hNK : N ≤ n * (N * K) :=
      le_trans (Nat.le_mul_of_pos_right N hK1) (Nat.le_mul_of_pos_left _ hn1)
    have hKK : K ≤ n * (N * K) :=
      le_trans (Nat.le_mul_of_pos_left K hN1) (Nat.le_mul_of_pos_left _ hn1)
    have e3 : n * N * K = n * (N * K) := by ring
    rw [e3]
    have u := fin_up hu hA (F2 := n * (N * K) + n + Nat.size n + Nat.size N + Nat.size K +
      Nat.size W + Nat.size j + Nat.size neg + 1) (by unfold Lb; omega)
    have w := fin_low hl hA' (by omega)
    constructor <;> omega

/-- The description length bound. -/
def sizeBound : ℕ :=
  6 * (prog.size + triv.size + 1) * 3 ^ 59 * ComponentMachine.entryBits 59 (prog.size + triv.size + 1)

theorem descLen_le : (toComponent (MultiTapePTM.ofDeterministic tm : PM 59 _)).descLen ≤ sizeBound := by
  rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, card_state, card_state]
  exact le_rfl

end AutTM

/-- **`Aut` on column primitives**: per element, a square-and-multiply for `d = g^e mod 2N` and
`N` twisted Horner rounds of `Θ(N K)` primitives, every primitive sweeping words of length
`Θ(n N K + n + Σ |param|)`; `4` steps when `n = 0`. -/
noncomputable def Aut.tm : Impl Aut where
  label := "tm"
  cost := AutTM.costE
  steps := AutTM.steps
  size := AutTM.sizeBound
  shaped := Aut.shaped
  machine := ⟨_, AutTM.implements, by decide, AutTM.descLen_le⟩
  tight := AutTM.tight

end AdvancedCryptography.ExpLUT.Arch
