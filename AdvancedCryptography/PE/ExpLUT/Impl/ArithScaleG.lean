import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Impl.ArithMatMulT
import PE.ExpLUT.Impl.Scale.Prog

/-!
# `ScaleG` on column primitives

`y_{k,(r,i)} = u_k x_r g_i` over `ℤ_{2^K − 1}[X]/(X^N + 1)`, `g_i = 2^i`. Multiplying a
coefficient by `2^i` modulo `2^K − 1` rotates its `K` bits left by `i`, so the machine first
expands `x` into the `2 K` ring elements `x_r 2^i` by rotations (`ExpLUTScale.expand`), then
multiplies with `ExpLUTArith.MatMul.prog` (`m × 1` times the transpose of `2K × 1`). It has 40
tapes (`0` `m`, `1` `N`, `2` `K`, `3` `u`, `4` `x`, then work tapes) and reads the parameter
tapes `0`, `1`, `2` first:

* `m = 0`, `N = 0` or `K = 0`: two primitives clearing the tapes `u` and `x` (the output is
  empty); `Θ((m + 2) N K)` steps;
* otherwise the program `ExpLUTScale.prog`. With `L = N K`, `W = 2 m K N L + 2 m K L` and
  `S = m L + 2 K L + 2 m K L` (the cells of `u`, of the expansion and of the result) its time is
  `Θ(W S)`: the product dominates; the expansion takes `O(N K²)` primitives on words of `O(S)`
  cells.

Cost: `(2 m K N L + 2 m K L) (m L + 2 K L + 2 m K L) + (m + 2) N K`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices.Algo.NegaG

namespace ArithScaleGTM

open ArithAddTM (length_rlist coeffs_relems length_flatMap_bitsBE length_getD_le)
open ArithVecMatTM (rlist_eq' relems_eq nil_iff bitsBE_size_zero)
open SigabaNeo.ComponentMachines.ExpLUTScale (zW rotB gexpE)

/-- The program of the main branch. -/
abbrev SP : Prog 40 := ExpLUTScale.prog

/-! ### Values -/

theorem coefG_mul_gad {N K : ℕ} (a : RR N K) (i : ℕ) {j : ℕ} (hj : j < N) :
    coefG (a * gad N K i) j = coefG a j * 2 ^ i := by
  rw [gad, mul_comm, ← Algebra.smul_def, coefG_of_lt _ hj, coefG_of_lt _ hj,
    Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul, mul_comm]

theorem decW_rotB {N K i : ℕ} {A : List Bool} (hA : A.length = N * K) (hi : i ≤ K) :
    ExpLUTArith.decW N K (rotB K N i A) = ExpLUTArith.decW N K A * gad N K i := by
  refine ext_coefG fun j hj => ?_
  rw [coefG_mul_gad _ _ hj, ExpLUTArith.coefG_decW _ hj, ExpLUTArith.coefG_decW _ hj]
  exact ExpLUTScale.cast_blk_rotB hA hi hj

/-- **The expansion**: ring element `b` of `zW K N X` is `x_{⌊b/K⌋} 2^{b mod K}`. -/
theorem decW_blkW_zW {N K b : ℕ} {X : List Bool} (hX : X.length = 2 * (N * K)) (hb : b < 2 * K) :
    ExpLUTArith.decW N K (ExpLUTArith.blkW (N * K) b (zW K N X)) =
      ExpLUTArith.decW N K (ExpLUTArith.blkW (N * K) (b / K) X) * gad N K (b % K) := by
  have hK : 0 < K := by omega
  have hA0 : (X.take (N * K)).length = N * K := by simp; omega
  have hA1 : ((X.drop (N * K)).take (N * K)).length = N * K := by simp; omega
  have hG0 := ExpLUTScale.length_gexpE (K := K) hA0
  rcases Nat.lt_or_ge b K with h | h
  · have e1 : ExpLUTArith.blkW (N * K) b (zW K N X) = rotB K N b (X.take (N * K)) := by
      rw [zW, ExpLUTArith.MatLoops.blkW_append (by rw [hG0]; exact Nat.mul_le_mul_right _ h),
        ExpLUTScale.blkW_gexpE hA0 h]
    have e2 : ExpLUTArith.blkW (N * K) (b / K) X = X.take (N * K) := by
      rw [Nat.div_eq_of_lt h]; simp [ExpLUTArith.blkW]
    rw [e1, e2, Nat.mod_eq_of_lt h, decW_rotB hA0 h.le]
  · have hb' : b - K < K := by omega
    have e1 : ExpLUTArith.blkW (N * K) b (zW K N X) =
        rotB K N (b - K) ((X.drop (N * K)).take (N * K)) := by
      have e : b * (N * K) = (gexpE K N (X.take (N * K))).length + (b - K) * (N * K) := by
        rw [hG0, ← Nat.add_mul, Nat.add_sub_cancel' h]
      rw [zW]
      show ((gexpE K N (X.take (N * K)) ++ gexpE K N ((X.drop (N * K)).take (N * K))).drop
        (b * (N * K))).take (N * K) = _
      rw [e, List.drop_append, List.drop_eq_nil_of_le (by omega), List.nil_append,
        Nat.add_sub_cancel_left]
      exact ExpLUTScale.blkW_gexpE hA1 hb'
    have e2 : ExpLUTArith.blkW (N * K) (b / K) X = (X.drop (N * K)).take (N * K) := by
      rw [show b / K = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]
      simp [ExpLUTArith.blkW]
    have e3 : b % K = b - K := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hb']
    rw [e1, e2, e3, decW_rotB hA1 hb'.le]

/-! ### The shape of the Component -/

theorem env_eq (m N K : ℕ) :
    ScaleG.env [m, N, K] "m" = m ∧ ScaleG.env [m, N, K] "N" = N ∧ ScaleG.env [m, N, K] "K" = K := by
  simp [Component.env, ScaleG, List.lookup]

theorem inputs_eq : ScaleG.inputs = [pt "u" (.mul "m" "N") "K", pt "x" (.mul 2 "N") "K"] := rfl

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : ScaleG.Admissible ps xs) :
    ∃ m N K u x, ps = [m, N, K] ∧ xs = [u, x] ∧ u.length = m * N ∧
      x.length = 2 * N ∧ (∀ v ∈ u, v < 2 ^ K) ∧ ∀ v ∈ x, v < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [show ScaleG.params = ["m", "N", "K"] from rfl] at hps
  rw [inputs_eq] at hxl hsh
  match ps, xs, hps, hxl with
  | [m, N, K], [u, x], _, _ =>
    obtain ⟨e1, e2, e3⟩ := env_eq m N K
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval, e1, e2, e3] at hsh
    exact ⟨m, N, K, u, x, rfl, rfl, hsh.1.1, hsh.2.1, hsh.1.2, hsh.2.2⟩

/-- The tapes at the start. -/
def store0 (m N K : ℕ) (U X : List Bool) : Tape.Store 40 := fun i =>
  [Component.bitsBE (Nat.size m) m, Component.bitsBE (Nat.size N) N, Component.bitsBE (Nat.size K) K, U, X].getD i.val []

theorem inputStore_eq (m N K : ℕ) (u x : List ℕ) :
    ScaleG.inputStore 40 [m, N, K] [u, x] =
      store0 m N K (u.flatMap (Component.bitsBE K)) (x.flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3⟩ := env_eq m N K
  funext i
  simp [Component.inputStore, Component.words, pt, Size.eval, e1, e2, e3, store0, inputs_eq]

theorem outputStore_eq (m N K : ℕ) (l : List ℕ) (i : Fin 40) (hi : 3 ≤ i.val) :
    ScaleG.outputStore 40 [m, N, K] [l] i =
      if i.val = 3 then l.flatMap (Component.bitsBE K) else [] := by
  obtain ⟨e1, e2, e3⟩ := env_eq m N K
  simp only [Component.outputStore, Component.words,
    show ScaleG.outputs = [pt "y" (.mul (.mul "m" (.mul 2 "K")) "N") "K"] from rfl,
    pt, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Size.eval, e3,
    List.cons_append, List.nil_append]
  split_ifs with h3
  · rw [show i.val = 3 from h3]; rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem blank_store0 (m N K : ℕ) (U X : List Bool) (i : Fin 40) (hi : 5 ≤ i.val) :
    store0 m N K U X i = [] :=
  List.getD_eq_default _ _ (by simp; omega)

/-! ### The machine -/

/-- Clear the two tapes (the program of `MatMulT`). -/
abbrev clr2 : Prog 2 := ArithMatMulTTM.clr2

/-- The tapes `u` and `x`. -/
def e34 : Fin 2 ↪ Fin 40 :=
  ⟨fun j => ⟨j.val + 3, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Clear the tapes `u` and `x`. -/
noncomputable def clr :=
  (Exact.detOf (compile clr2)).extendTapes e34

/-- Read tapes `m`, `N`, `K`: the program if none is blank, the clearing of `u` and `x`
otherwise. -/
noncomputable def tm :=
  MultiTapeTM.branch 0 (MultiTapeTM.branch 1 (MultiTapeTM.branch 2
    (Exact.detOf (compile SP)) clr) clr) clr

/-- The steps of the clearing on the canonical inputs. -/
noncomputable def tClr (ps : List ℕ) : ℕ := exactTime clr2 (fun j => canon ScaleG 40 ps (e34 j))

/-- The exact number of steps. -/
noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then tClr ps + 1
  else if par ps 1 = 0 then tClr ps + 2
  else if par ps 2 = 0 then tClr ps + 3
  else exactTime SP (canon ScaleG 40 ps) + 3

theorem wf_clr2 : clr2.WF := ArithMatMulTTM.wf_clr2

theorem obl_clr2 : clr2.Obl := ArithMatMulTTM.obl_clr2

theorem tClr_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : ScaleG.Admissible ps xs) :
    exactTime clr2 (fun j => ScaleG.inputStore 40 ps xs (e34 j)) = tClr ps :=
  obl_clr2.exactTime_eq fun j => sameLens_inputStore_canon (k := 40) ScaleG hx (e34 j)

/-- The final words of the clearing are the outputs when the outputs are empty. -/
theorem out_clr {m N K : ℕ} {U X : List Bool} {l : List ℕ}
    (hl : l.flatMap (Component.bitsBE K) = []) (i : Fin 40) (hi : 3 ≤ i.val) :
    place e34 (store0 m N K U X) (run clr2 (fun j => store0 m N K U X (e34 j))) i =
      ScaleG.outputStore 40 [m, N, K] [l] i := by
  rw [outputStore_eq m N K l i hi, hl, ite_self]
  by_cases h3 : i.val = 3
  · rw [show i = e34 0 from Fin.ext h3, place_apply_embed]
    simp [clr2, ArithMatMulTTM.clr2, run_prim, Prim.apply]
  by_cases h4 : i.val = 4
  · rw [show i = e34 1 from Fin.ext h4, place_apply_embed]
    simp [clr2, ArithMatMulTTM.clr2, run_prim, Prim.apply]
  have hn : i ∉ Set.range e34 := by
    rintro ⟨j, rfl⟩
    fin_cases j
    · exact h3 rfl
    · exact h4 rfl
  rw [place_apply_of_not_mem _ _ _ hn]
  exact blank_store0 m N K U X i (by omega)

/-- The main program takes the same time on every admissible input as on the zero inputs. -/
theorem exactTime_SP_eq {m N K : ℕ} (hK : 0 < K) {U X U' X' : List Bool}
    (hU : U.length = U'.length) (hX : X.length = 2 * (N * K)) (hX' : X'.length = 2 * (N * K)) :
    exactTime SP (store0 m N K U X) = exactTime SP (store0 m N K U' X') := by
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    ExpLUTArith.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  have bl := blank_store0 m N K U X
  have bl' := blank_store0 m N K U' X'
  rw [ExpLUTScale.exactTime_prog_eq _ bl (hb N) (hb K) hK hX,
    ExpLUTScale.exactTime_prog_eq _ bl' (hb N) (hb K) hK hX']
  have ag : Agree ExpLUTScale.pubPre (store0 m N K U X) (store0 m N K U' X') := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases h : 5 ≤ i.val
      · rw [bl i h, bl' i h]
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl <;> simp [store0, hU, hX, hX']
    · simp only [ExpLUTScale.pubPre, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl <;> rfl
  have e1 := (ExpLUTScale.obp_pre.agree ag).1
  have ag2 : Agree ExpLUTArith.MatMul.pubP (ExpLUTScale.storeP (store0 m N K U X) N K)
      (ExpLUTScale.storeP (store0 m N K U' X') N K) := by
    refine ⟨fun i => ?_, fun i hi => ?_⟩
    · by_cases h : 7 ≤ i.val
      · simp only [ExpLUTScale.storeP]
        rw [List.getD_eq_default _ _ (by simp; omega), List.getD_eq_default _ _ (by simp; omega)]
      · have : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by omega
        rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp [ExpLUTScale.storeP, store0, hU, ExpLUTScale.length_zW hX,
            ExpLUTScale.length_zW hX']
    · simp only [ExpLUTArith.MatMul.pubP, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  obtain ⟨e2, a2⟩ := ExpLUTArith.MatMul.obp_prog.agree ag2
  have e3 := (obl_of_noBitB (p := ExpLUTScale.post) rfl).exactTime_eq a2.1
  rw [e1, e2, e3]

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 40 _)).Implements ScaleG steps := by
  have hr : ∀ ps, ScaleG.randAt ps = 0 := fun ps => by simp [Component.randAt, ScaleG, Size.eval]
  refine implements_det tm ScaleG steps hr fun ps xs hx => ?_
  obtain ⟨m, N, K, u, x, rfl, rfl, hu1, hx1, huv, hxv⟩ := admissible hx
  have hs := inputStore_eq m N K u x
  have ht := tClr_eq hx
  rw [hs] at ht
  set U := u.flatMap (Component.bitsBE K) with hU
  set X := x.flatMap (Component.bitsBE K) with hX
  set S := store0 m N K U X with hS
  have hUl : U.length = m * (N * K) := by rw [hU, length_flatMap_bitsBE, hu1]; ring
  have hXl : X.length = 2 * (N * K) := by rw [hX, length_flatMap_bitsBE, hx1]; ring
  set f : ℕ → RR N K := fun q => relems N K u (q / (2 * K)) * relems N K x (q % (2 * K) / K) *
    gad N K (q % K) with hf
  have hmean : ScaleG.meaning [m, N, K] [u, x] [] = [rlist N K (m * (2 * K)) f] := rfl
  set l := rlist N K (m * (2 * K)) f with hl
  have hll : (l.flatMap (Component.bitsBE K)).length = m * (2 * K) * N * K := by
    rw [length_flatMap_bitsBE, hl, length_rlist]
  rw [hs, hmean]
  have e0 : S 0 = Component.bitsBE (Nat.size m) m := rfl
  have e1 : S 1 = Component.bitsBE (Nat.size N) N := rfl
  have e2 : S 2 = Component.bitsBE (Nat.size K) K := rfl
  have run_clr := detRun_progE e34 clr2 wf_clr2 rfl S
  rw [ht] at run_clr
  have hnil : ∀ (h : m * (2 * K) * N * K = 0), l.flatMap (Component.bitsBE K) = [] := fun h =>
    List.eq_nil_of_length_eq_zero (by rw [hll, h])
  by_cases hm : m = 0
  · subst hm
    have h0 : S 0 = [] := by rw [e0]; exact bitsBE_size_zero
    have hst : steps [0, N, K] = tClr [0, N, K] + 1 := by simp [steps, par]
    exact ⟨_, hst ▸ detRun_branch_eq h0 run_clr, out_clr (hnil (by simp))⟩
  have h0 : S 0 ≠ [] := by rw [e0]; exact fun h => hm ((nil_iff m).mp h)
  by_cases hN : N = 0
  · subst hN
    have h1 : S 1 = [] := by rw [e1]; exact bitsBE_size_zero
    have hst : steps [m, 0, K] = tClr [m, 0, K] + 1 + 1 := by simp [steps, par, hm]
    exact ⟨_, hst ▸ detRun_branch_ne h0 (detRun_branch_eq h1 run_clr), out_clr (hnil (by simp))⟩
  have h1 : S 1 ≠ [] := by rw [e1]; exact fun h => hN ((nil_iff N).mp h)
  by_cases hK : K = 0
  · subst hK
    have h2 : S 2 = [] := by rw [e2]; exact bitsBE_size_zero
    have hst : steps [m, N, 0] = tClr [m, N, 0] + 1 + 1 + 1 := by simp [steps, par, hm, hN]
    exact ⟨_, hst ▸ detRun_branch_ne h0 (detRun_branch_ne h1 (detRun_branch_eq h2 run_clr)),
      out_clr (hnil (by simp))⟩
  have h2 : S 2 ≠ [] := by rw [e2]; exact fun h => hK ((nil_iff K).mp h)
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  have hK' : 0 < K := Nat.pos_of_ne_zero hK
  have hcanon : canon ScaleG 40 [m, N, K] = store0 m N K
      ((List.replicate (m * N) 0).flatMap (Component.bitsBE K))
      ((List.replicate (2 * N) 0).flatMap (Component.bitsBE K)) := by
    obtain ⟨v1, v2, v3⟩ := env_eq m N K
    rw [canon, show ScaleG.zeroInputs [m, N, K] =
      [List.replicate (m * N) 0, List.replicate (2 * N) 0] by
        simp [Component.zeroInputs, pt, Size.eval, v1, v2, inputs_eq], inputStore_eq]
  have hst : steps [m, N, K] = exactTime SP S + 1 + 1 + 1 := by
    have ha : exactTime SP S = exactTime SP (canon ScaleG 40 [m, N, K]) := by
      rw [hcanon]
      exact exactTime_SP_eq hK' (by rw [hUl]; simp [length_flatMap_bitsBE]; ring) hXl
        (by simp [length_flatMap_bitsBE]; ring)
    simp [steps, par, hm, hN, hK, ha]
  refine ⟨run SP S, hst ▸ detRun_branch_ne h0 (detRun_branch_ne h1 (detRun_branch_ne h2
    (detRun_prog SP ExpLUTScale.wf_prog ExpLUTScale.coinFree_prog S))), ?_⟩
  intro i hi
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    ExpLUTArith.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  rw [ExpLUTScale.run_prog S (blank_store0 m N K U X) (hb m) (hb N) (hb K) hm' hN' hK' hUl hXl
    i hi, outputStore_eq m N K l i hi]
  split_ifs
  · have hlm : l = (List.range (m * (2 * K) * N)).map fun e => ExpLUTArith.canonV K
        (ExpLUTArith.blk K e (ExpLUTArith.MatMul.zF m 1 (2 * K) N K U (zW K N X))) := by
      refine rlist_eq' _ _ _ _ _ fun r hr i hi => ?_
      have h2K : 0 < 2 * K := by omega
      have hq : r / (2 * K) + 1 ≤ m := (Nat.div_lt_iff_lt_mul h2K).mpr hr
      have hmod : r % (2 * K) < 2 * K := Nat.mod_lt _ h2K
      have hb2 : r % (2 * K) / K < 2 := by
        rw [Nat.div_lt_iff_lt_mul hK']; omega
      have hsum : f r = ∑ c ∈ Finset.range 1,
          ExpLUTArith.decW N K (ExpLUTArith.blkW (N * K) (r / (2 * K) * 1 + c) U) *
            ExpLUTArith.decW N K (ExpLUTArith.blkW (N * K) (r % (2 * K) * 1 + c) (zW K N X)) := by
        rw [Finset.sum_range_one, Nat.mul_one, Nat.mul_one, Nat.add_zero, Nat.add_zero,
          decW_blkW_zW hXl hmod, Nat.mod_mod_of_dvd r (Dvd.intro_left 2 rfl)]
        simp only [hf]
        rw [relems_eq huv (by rw [hu1]; exact Nat.mul_le_mul_right N hq),
          relems_eq hxv (by rw [hx1]; exact Nat.mul_le_mul_right N hb2), mul_assoc]
      have hv := ExpLUTArith.blk_lt K (r * N + i)
        (ExpLUTArith.MatMul.zF m 1 (2 * K) N K U (zW K N X))
      have hUa : U.length = m * (1 * (N * K)) := by rw [hUl]; ring
      have hZa : (zW K N X).length = 2 * K * (1 * (N * K)) := by
        rw [ExpLUTScale.length_zW hXl]; ring
      rw [← coefG_of_lt _ hi, hsum,
        ← ExpLUTArith.MatMul.cast_blk_zF h2K hN' hK' hUa hZa hr hi,
        ← ExpLUTArith.canonV_eq_val hK' hv]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (ExpLUTArith.Pointwise.canonV_le _ _) hv)
    rw [hlm, List.flatMap_map]
    rfl
  · rfl

/-! ### Running time -/

/-- `N K`. -/
def sL : Size := .mul "N" "K"

/-- `2 K`. -/
def s2K : Size := .mul 2 "K"

/-- The cost expression `(2 m K N L + 2 m K L) (m L + 2 K L + 2 m K L) + (m + 2) N K`,
`L = N K`. -/
def costE : Size :=
  .add (.mul (.add (.mul (.mul "m" s2K) (.mul "N" sL)) (.mul (.mul "m" s2K) sL))
    (.add (.add (.mul "m" sL) (.mul s2K sL)) (.mul (.mul "m" s2K) sL)))
    (.mul (.add "m" 2) sL)

theorem canon_eq (m N K : ℕ) :
    canon ScaleG 40 [m, N, K] = store0 m N K
      ((List.replicate (m * N) 0).flatMap (Component.bitsBE K))
      ((List.replicate (2 * N) 0).flatMap (Component.bitsBE K)) := by
  obtain ⟨v1, v2, v3⟩ := env_eq m N K
  rw [canon, show ScaleG.zeroInputs [m, N, K] =
    [List.replicate (m * N) 0, List.replicate (2 * N) 0] by
      simp [Component.zeroInputs, pt, Size.eval, v1, v2, inputs_eq], inputStore_eq]

/-- **The time of the program** on the canonical inputs. -/
theorem steps_bounds {m N K : ℕ} (hm : 0 < m) (hN : 0 < N) (hK : 0 < K) :
    10 * (ExpLUTArith.MatMul.wM K N 1 m (2 * K) * ExpLUTScale.sS m N K) ≤
        3 * exactTime SP (canon ScaleG 40 [m, N, K]) ∧
      exactTime SP (canon ScaleG 40 [m, N, K]) ≤
        7200 * (ExpLUTScale.sS m N K + 3) * (ExpLUTScale.sS m N K + 3) +
        2100 * (ExpLUTArith.MatMul.wM K N 1 m (2 * K) * (ExpLUTScale.sS m N K + 3)) +
        120 * ((N + 1) * ((K + 1) * ((K + 1) * (ExpLUTScale.sS m N K + 3)))) +
        6 * ExpLUTScale.sS m N K + 21 := by
  rw [canon_eq]
  set U := (List.replicate (m * N) 0).flatMap (Component.bitsBE K)
  set X := (List.replicate (2 * N) 0).flatMap (Component.bitsBE K)
  have hU : U.length = m * (N * K) := by
    rw [length_flatMap_bitsBE, List.length_replicate]; ring
  have hX : X.length = 2 * (N * K) := by
    rw [length_flatMap_bitsBE, List.length_replicate]; ring
  have hblank := blank_store0 m N K U X
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    ExpLUTArith.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  refine ⟨ExpLUTScale.le_exactTime_prog _ hblank (hb m) (hb N) (hb K) hm hN hK hU hX,
    ExpLUTScale.exactTime_prog_le _ hblank (hb m) (hb N) (hb K) hm hN hK hU hX ?_ ?_ ?_⟩ <;>
    simp only [store0, List.getD_cons_zero, List.getD_cons_succ, Fin.isValue, Fin.val_zero,
      Fin.val_one, Fin.val_two, Component.length_bitsBE] <;> exact size_le_self _

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = ScaleG.params.length →
    steps ps ≤ C * (costE.eval 0 (ScaleG.env ps) + 1) ∧
      costE.eval 0 (ScaleG.env ps) ≤ C * steps ps := by
  refine ⟨1000000, by norm_num, fun ps hps => ?_⟩
  rw [show ScaleG.params = ["m", "N", "K"] from rfl] at hps
  match ps, hps with
  | [m, N, K], _ =>
    obtain ⟨v1, v2, v3⟩ := env_eq m N K
    have hc : costE.eval 0 (ScaleG.env [m, N, K]) =
        ExpLUTArith.MatMul.wM K N 1 m (2 * K) * ExpLUTScale.sS m N K + (m + 2) * (N * K) := by
      simp only [costE, sL, s2K, Size.eval, v1, v2, v3, ExpLUTArith.MatMul.wM, ExpLUTScale.sS]
      ring
    rw [hc]
    -- the clearing branches
    have hcl : (canon ScaleG 40 [m, N, K] 3).length + (canon ScaleG 40 [m, N, K] 4).length =
        (m + 2) * (N * K) := by
      rw [canon_eq]
      simp only [store0]
      simp [length_flatMap_bitsBE]
      ring
    obtain ⟨cl, cu⟩ := ArithMatMulTTM.exactTime_clr2
      (fun j => canon ScaleG 40 [m, N, K] (e34 j))
    have hv0 : canon ScaleG 40 [m, N, K] (e34 0) = canon ScaleG 40 [m, N, K] 3 := rfl
    have hv1 : canon ScaleG 40 [m, N, K] (e34 1) = canon ScaleG 40 [m, N, K] 4 := rfl
    rw [hv0, hv1, hcl] at cl cu
    have ht : tClr [m, N, K] = exactTime clr2
        (fun j => canon ScaleG 40 [m, N, K] (e34 j)) := rfl
    rw [← ht] at cl cu
    have hW0 : ∀ (h : m = 0 ∨ N = 0 ∨ K = 0), ExpLUTArith.MatMul.wM K N 1 m (2 * K) = 0 := by
      intro h
      rcases h with h | h | h <;> simp [ExpLUTArith.MatMul.wM, h]
    by_cases hm : m = 0
    · have hst : steps [m, N, K] = tClr [m, N, K] + 1 := by simp [steps, par, hm]
      rw [hst, hW0 (Or.inl hm)]
      constructor <;> omega
    by_cases hN : N = 0
    · have hst : steps [m, N, K] = tClr [m, N, K] + 2 := by simp [steps, par, hm, hN]
      rw [hst, hW0 (Or.inr (Or.inl hN))]
      constructor <;> omega
    by_cases hK : K = 0
    · have hst : steps [m, N, K] = tClr [m, N, K] + 3 := by simp [steps, par, hm, hN, hK]
      rw [hst, hW0 (Or.inr (Or.inr hK))]
      constructor <;> omega
    -- the main branch
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have hN' : 0 < N := Nat.pos_of_ne_zero hN
    have hK' : 0 < K := Nat.pos_of_ne_zero hK
    have hst : steps [m, N, K] = exactTime SP (canon ScaleG 40 [m, N, K]) + 3 := by
      simp [steps, par, hm, hN, hK]
    obtain ⟨hl, hu⟩ := steps_bounds hm' hN' hK'
    rw [hst]
    generalize exactTime SP (canon ScaleG 40 [m, N, K]) = e at hl hu ⊢
    have hW : ExpLUTArith.MatMul.wM K N 1 m (2 * K) =
        m * (2 * K) * (1 * (N * (N * K))) + m * (2 * K) * (N * K) := rfl
    have hSd : ExpLUTScale.sS m N K =
        m * (1 * (N * K)) + 2 * K * (1 * (N * K)) + m * (2 * K) * (N * K) := rfl
    -- `S ≤ 3 W`, `1 ≤ S`, `(m + 2) N K ≤ S` and `(N + 1) (K + 1)² ≤ 4 W`
    have hL1 : 1 ≤ N * K := Nat.mul_pos hN' hK'
    have b1 : m * (1 * (N * K)) ≤ m * (2 * K) * (1 * (N * (N * K))) := by
      rw [show m * (2 * K) * (1 * (N * (N * K))) = m * (1 * (N * K)) * (2 * K * N) by ring]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have b2 : 2 * K * (1 * (N * K)) ≤ m * (2 * K) * (1 * (N * (N * K))) := by
      rw [show m * (2 * K) * (1 * (N * (N * K))) = 2 * K * (1 * (N * K)) * (m * N) by ring]
      exact Nat.le_mul_of_pos_right _ (by positivity)
    have b3 : (N + 1) * ((K + 1) * (K + 1)) ≤ 4 * (m * (2 * K) * (1 * (N * (N * K)))) := by
      have c1 : (N + 1) * ((K + 1) * (K + 1)) ≤ (2 * N) * ((2 * K) * (2 * K)) :=
        Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) (by omega))
      have c2 : N * (K * K) ≤ m * (N * (N * (K * K))) := by
        rw [show m * (N * (N * (K * K))) = N * (K * K) * (m * N) by ring]
        exact Nat.le_mul_of_pos_right _ (by positivity)
      have e1 : (2 * N) * ((2 * K) * (2 * K)) = 8 * (N * (K * K)) := by ring
      have e2 : 4 * (m * (2 * K) * (1 * (N * (N * K)))) = 8 * (m * (N * (N * (K * K)))) := by
        ring
      omega
    have b4 : (m + 2) * (N * K) ≤ ExpLUTScale.sS m N K := by
      rw [hSd]
      have : 2 * (N * K) ≤ 2 * K * (1 * (N * K)) := by
        rw [show 2 * K * (1 * (N * K)) = 2 * (N * K) * K by ring]
        exact Nat.le_mul_of_pos_right _ hK'
      have e : (m + 2) * (N * K) = m * (1 * (N * K)) + 2 * (N * K) := by ring
      omega
    generalize hP : (N + 1) * ((K + 1) * (K + 1)) = P at b3
    have eP : (N + 1) * ((K + 1) * ((K + 1) * (ExpLUTScale.sS m N K + 3))) =
        P * (ExpLUTScale.sS m N K + 3) := by rw [← hP]; ring
    rw [eP] at hu
    generalize ExpLUTScale.sS m N K = S at hl hu b4 hSd ⊢
    generalize ExpLUTArith.MatMul.wM K N 1 m (2 * K) = W at hl hu hW ⊢
    generalize (m + 2) * (N * K) = c at b4 ⊢
    have hSW : S ≤ 3 * W := by omega
    have hS1 : 1 ≤ S := by
      have : 1 ≤ m * (2 * K) * (N * K) := Nat.mul_pos (Nat.mul_pos hm' (by omega)) hL1
      omega
    have hPW : P ≤ 4 * W := by omega
    have hW1 : 1 ≤ W := by omega
    have d1 : (S + 3) * (S + 3) ≤ 16 * (S * S) := by
      have : S ≤ S * S := Nat.le_mul_of_pos_left S hS1
      have e : (S + 3) * (S + 3) = S * S + 6 * S + 9 := by ring
      omega
    have d2 : S * S ≤ 3 * (W * S) := by
      have := Nat.mul_le_mul_right S hSW
      have e : 3 * W * S = 3 * (W * S) := by ring
      omega
    have d3 : W * (S + 3) ≤ 4 * (W * S) := by
      have : W ≤ W * S := Nat.le_mul_of_pos_right W hS1
      have e : W * (S + 3) = W * S + 3 * W := by ring
      omega
    have d4 : P * (S + 3) ≤ 16 * (W * S) := by
      have := Nat.mul_le_mul hPW (show S + 3 ≤ 4 * S by omega)
      have e : 4 * W * (4 * S) = 16 * (W * S) := by ring
      omega
    have d5 : S ≤ W * S := Nat.le_mul_of_pos_left S hW1
    have e1 : 7200 * (S + 3) * (S + 3) = 7200 * ((S + 3) * (S + 3)) := by ring
    rw [e1] at hu
    constructor <;> omega

/-- The description length bound. -/
def sizeBound : ℕ :=
  6 * (((SP.size + clr2.size + 1) + clr2.size + 1) + clr2.size + 1) * 3 ^ 40 *
    ComponentMachine.entryBits 40 (((SP.size + clr2.size + 1) + clr2.size + 1) + clr2.size + 1)

theorem descLen_le : (toComponent (MultiTapePTM.ofDeterministic tm : PM 40 _)).descLen ≤ sizeBound := by
  rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, Fintype.card_option, Fintype.card_sum,
    Fintype.card_option, Fintype.card_sum, card_state, card_state]
  exact le_rfl

end ArithScaleGTM

/-- **`ScaleG` on column primitives**: the expansion `x_r 2^i` by bit rotations, then one
negacyclic multiply-accumulate per product `u_k (x_r 2^i)`, `Θ(W S)` steps
(`W = 2 m K N L + 2 m K L`, `S = m L + 2 K L + 2 m K L`, `L = N K`) when `m N K > 0`; the
clearing of `u` and `x` (`Θ((m + 2) N K)` steps) otherwise. -/
noncomputable def ScaleG.tm : Impl ScaleG where
  label := "tm"
  cost := ArithScaleGTM.costE
  steps := ArithScaleGTM.steps
  size := ArithScaleGTM.sizeBound
  shaped := ScaleG.shaped
  machine := ⟨_, ArithScaleGTM.implements, by decide, ArithScaleGTM.descLen_le⟩
  tight := ArithScaleGTM.tight

end AdvancedCryptography.ExpLUT.Arch
