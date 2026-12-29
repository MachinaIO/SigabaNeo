import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Component
import PE.ExpLUT.Impl.Arith.Pointwise
import SigabaNeoStd.Machines.ComponentMachine.Branch

/-!
# `RAdd` and `RSub` on column primitives

Both Components work coefficient by coefficient: the `n N` elements of `x` and `y` (each `K` bits, read
modulo `2^K − 1`) give the canonical residues of `x_e + y_e` and `x_e − y_e`. The machine has 23
tapes (`0` `n`, `1` `N`, `2` `K`, `3` `x`, `4` `y`, then work tapes) and first reads tape `3`:

* `x` blank (`n N K = 0`): a single primitive on the blank tape `3` alone, `4` steps in all; the
  parameter tapes are never touched, so a call on zero elements is free of their lengths;
* otherwise the program `Pointwise.prog g` (`PE.ExpLUT.Impl.Arith.Pointwise`): an
  element loop of Mersenne additions with a final canonicalisation, with `g` the identity (`RAdd`)
  or the complement of `y` (`RSub`, since `2^K − 1 − b ≡ −b`). Its time is `Θ((n N K)²)`: each of
  the `n N` elements takes `Θ(K)` primitives sweeping words of length `Θ(n N K)`.

Cost: `(n N K)²`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTArith SigabaNeo.ComponentMachines.ExpLUTArith.Pointwise

namespace ArithAddTM

/-! ### Ring words -/

theorem length_rlist (N K n : ℕ) (f : ℕ → RR N K) : (rlist N K n f).length = n * N := by
  simp [rlist, rcoefs, List.length_flatMap, List.sum_replicate]

theorem rlist_eq (N K n : ℕ) (f : ℕ → RR N K) (h : ℕ → ℕ)
    (hf : ∀ r i (hi : i < N), ((f r).coeffs ⟨i, hi⟩).val % 2 ^ K = h (r * N + i)) :
    rlist N K n f = (List.range (n * N)).map h := by
  rw [← flatMap_range_ofFn N h n]
  unfold rlist rcoefs
  refine List.flatMap_congr fun r _ => ?_
  congr 1
  funext i
  exact hf r i.val i.isLt

theorem coeffs_relems (N K : ℕ) (x : List ℕ) (r i : ℕ) (hi : i < N) :
    (relems N K x r).coeffs ⟨i, hi⟩ = ((x.getD (r * N + i) 0 : ℕ) : ZMod (modQ K)) := by
  simp [relems, relem, List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem neZero_modQ {K : ℕ} (hK : 0 < K) : NeZero (modQ K) :=
  ⟨by have := Nat.one_lt_two_pow (n := K) (by omega); simp only [modQ]; omega⟩

theorem val_add {K a b : ℕ} (hK : 0 < K) (ha : a < 2 ^ K) (hb : b < 2 ^ K) :
    ((a : ZMod (modQ K)) + (b : ZMod (modQ K))).val % 2 ^ K = addF K a b := by
  have := neZero_modQ hK
  have hp := two_pow_succ_eq K
  rw [addF, canonV_eq_val hK (mfold_lt (by omega)), cast_mfold, Nat.cast_add]
  refine Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (by simp only [modQ]; omega))

theorem val_sub {K a b : ℕ} (hK : 0 < K) (ha : a < 2 ^ K) (hb : b < 2 ^ K) :
    ((a : ZMod (modQ K)) - (b : ZMod (modQ K))).val % 2 ^ K = addF K a (2 ^ K - 1 - b) := by
  have := neZero_modQ hK
  have hp := two_pow_succ_eq K
  rw [addF, canonV_eq_val hK (mfold_lt (by omega)), cast_mfold, Nat.cast_add,
    Nat.cast_sub (by omega : b ≤ 2 ^ K - 1)]
  have h0 : ((2 ^ K - 1 : ℕ) : ZMod (2 ^ K - 1)) = 0 := ZMod.natCast_self _
  rw [h0, zero_sub, ← sub_eq_add_neg]
  exact Nat.mod_eq_of_lt (lt_of_lt_of_le (ZMod.val_lt _) (by simp only [modQ]; omega))

/-! ### The shape of the Components -/

section Shape

variable (component : Component) (hpar : component.params = ["n", "N", "K"])
  (hin : component.inputs = [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"])
  (hout : component.outputs = [pt "z" (.mul "n" "N") "K"])

include hpar in
theorem env_eq (n N K : ℕ) :
    component.env [n, N, K] "n" = n ∧ component.env [n, N, K] "N" = N ∧ component.env [n, N, K] "K" = K := by
  simp [Component.env, hpar, List.lookup]

include hpar hin in
theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : component.Admissible ps xs) :
    ∃ n N K x y, ps = [n, N, K] ∧ xs = [x, y] ∧ x.length = n * N ∧ y.length = n * N ∧
      (∀ v ∈ x, v < 2 ^ K) ∧ ∀ v ∈ y, v < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [hpar] at hps
  rw [hin] at hxl hsh
  match ps, xs, hps, hxl with
  | [n, N, K], [x, y], _, _ =>
    obtain ⟨e1, e2, e3⟩ := env_eq component hpar n N K
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval, e1, e2, e3] at hsh
    exact ⟨n, N, K, x, y, rfl, rfl, hsh.1.1, hsh.2.1, hsh.1.2, hsh.2.2⟩

/-- The tapes at the start. -/
def store0 (n N K : ℕ) (X Y : List Bool) : Tape.Store 23 := fun i =>
  [Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size N) N, Component.bitsBE (Nat.size K) K, X, Y].getD i.val []

include hpar hin in
theorem inputStore_eq (n N K : ℕ) (x y : List ℕ) :
    component.inputStore 23 [n, N, K] [x, y] =
      store0 n N K (x.flatMap (Component.bitsBE K)) (y.flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3⟩ := env_eq component hpar n N K
  funext i
  simp [Component.inputStore, Component.words, hin, pt, Size.eval, e3, store0]

include hpar hout in
theorem outputStore_eq (n N K : ℕ) (l : List ℕ) (i : Fin 23) (hi : 3 ≤ i.val) :
    component.outputStore 23 [n, N, K] [l] i = if i.val = 3 then l.flatMap (Component.bitsBE K) else [] := by
  obtain ⟨e1, e2, e3⟩ := env_eq component hpar n N K
  simp only [Component.outputStore, Component.words, hout, pt, List.zip_cons_cons, List.zip_nil_right,
    List.map_cons, List.map_nil, Size.eval, e3, List.cons_append, List.nil_append]
  split_ifs with h3
  · rw [show i.val = 3 from h3]; rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem blank_store0 (n N K : ℕ) (X Y : List Bool) (i : Fin 23) (hi : 5 ≤ i.val) :
    store0 n N K X Y i = [] :=
  List.getD_eq_default _ _ (by simp; omega)

theorem length_flatMap_bitsBE (K : ℕ) (x : List ℕ) :
    (x.flatMap (Component.bitsBE K)).length = x.length * K := by
  simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]

end Shape

/-! ### The machine -/

/-- One primitive on the blank tape `x`. -/
def triv : Prog 1 := .prim (.clear 0)

/-- The tape `x`. -/
def e3 : Fin 1 ↪ Fin 23 := ⟨fun _ => 3, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Read tape `3`: the program if it is not blank, the trivial primitive otherwise. -/
noncomputable def tm (g : DigitOp) : MultiTapeTM 23 Bool (Option ((prog g).State ⊕ triv.State)) :=
  MultiTapeTM.branch 3 (Exact.detOf (compile (prog g))) ((Exact.detOf (compile triv)).extendTapes e3)

/-- The exact number of steps. -/
noncomputable def steps (component : Component) (g : DigitOp) (ps : List ℕ) : ℕ :=
  if par ps 0 * par ps 1 * par ps 2 = 0 then 4 else exactTime (prog g) (canon component 23 ps) + 1

theorem exactTime_triv (s : Tape.Store 23) (h : s 3 = []) :
    exactTime triv (fun j => s (e3 j)) = 3 := by
  have hm : maxLen (fun j => s (e3 j)) = 0 :=
    Nat.le_zero.mp ((maxLen_le_iff _ _).mpr fun j => by show (s 3).length ≤ 0; simp [h])
  simp [triv, exactTime, hm, Prim.pad]

section Impl

variable (component : Component) (hpar : component.params = ["n", "N", "K"])
  (hin : component.inputs = [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"])
  (hout : component.outputs = [pt "z" (.mul "n" "N") "K"]) (hrand : component.rand = 0)

include hpar hin hout hrand in
/-- **The machine implements a pointwise Component** whose meaning is `addF` of the elements of `x` and
`Gv` of the elements of `y`, where `g` maps the word of `y` to the word of the `Gv` values. -/
theorem implements (g : DigitOp) (Gv : ℕ → ℕ → ℕ)
    (hlen : ∀ n N K x y, ∃ l, component.meaning [n, N, K] [x, y] [] = [l] ∧ l.length = n * N)
    (hmean : ∀ n N K x y, 0 < K → x.length = n * N → y.length = n * N →
      (∀ v ∈ x, v < 2 ^ K) → (∀ v ∈ y, v < 2 ^ K) →
      component.meaning [n, N, K] [x, y] [] =
        [(List.range (n * N)).map fun e => addF K (x.getD e 0) (Gv K (y.getD e 0))])
    (hg : ∀ K (y : List ℕ), (∀ v ∈ y, v < 2 ^ K) → ∀ e < y.length,
      blk K e (carryOp g (y.flatMap (Component.bitsBE K)) (y.flatMap (Component.bitsBE K))).2 =
        Gv K (y.getD e 0)) :
    (toComponent (MultiTapePTM.ofDeterministic (tm g) : PM 23 _)).Implements component (steps component g) := by
  have hr : ∀ ps, component.randAt ps = 0 := fun ps => by simp [Component.randAt, hrand, Size.eval]
  refine implements_det (tm g) component (steps component g) hr fun ps xs hx => ?_
  obtain ⟨n, N, K, x, y, rfl, rfl, hx1, hy1, hxv, hyv⟩ := admissible component hpar hin hx
  have hs := inputStore_eq component hpar hin n N K x y
  set X := x.flatMap (Component.bitsBE K) with hX
  set Y := y.flatMap (Component.bitsBE K) with hY
  have hXl : X.length = n * N * K := by rw [hX, length_flatMap_bitsBE, hx1]
  have hYl : Y.length = n * N * K := by rw [hY, length_flatMap_bitsBE, hy1]
  obtain ⟨l, hl, hll⟩ := hlen n N K x y
  rw [hs, hl]
  by_cases h0 : n * N * K = 0
  · have hst : steps component g [n, N, K] = 3 + 1 := by simp [steps, par, h0]
    have h3 : store0 n N K X Y 3 = [] := by
      simp only [store0]; exact List.eq_nil_of_length_eq_zero (by simpa [hXl] using h0)
    refine ⟨place e3 (store0 n N K X Y) (run triv (fun j => store0 n N K X Y (e3 j))), ?_, ?_⟩
    · rw [hst, ← exactTime_triv _ h3]
      exact detRun_branch_eq h3 (detRun_progE e3 triv trivial rfl _)
    · intro i hi
      rw [outputStore_eq component hpar hout n N K l i hi]
      have hz : l.flatMap (Component.bitsBE K) = [] :=
        List.eq_nil_of_length_eq_zero (by rw [length_flatMap_bitsBE, hll, h0])
      by_cases hi3 : i = 3
      · subst hi3
        simp only [hz, ite_self]
        rw [show (3 : Fin 23) = e3 0 from rfl, place_apply_embed]
        simp [triv, run_prim, Prim.apply]
      · have hn : i ∉ Set.range e3 := by
          rintro ⟨j, rfl⟩; exact hi3 rfl
        rw [place_apply_of_not_mem _ _ _ hn]
        simp only [show ¬ (i.val = 3) from fun h => hi3 (Fin.ext h), ↓reduceIte]
        by_cases hi4 : i.val = 4
        · have : i = 4 := Fin.ext hi4
          subst this
          simp only [store0]
          exact List.eq_nil_of_length_eq_zero (by simpa [hYl] using h0)
        · exact blank_store0 n N K X Y i (by simp at hi; omega)
  · have hK : 0 < K := by
      rcases Nat.eq_zero_or_pos K with h | h
      · simp [h] at h0
      · exact h
    have hE : 0 < n * N := by
      rcases Nat.eq_zero_or_pos (n * N) with h | h
      · simp [h] at h0
      · exact h
    have hst : steps component g [n, N, K] = exactTime (prog g) (store0 n N K X Y) + 1 := by
      have hP : ∀ i ∈ pubP, ParamOrBlank component i.val := by
        intro i hi
        simp only [pubP, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl
        · left; simp [hpar]
        · right; simp [hpar, hin]
      have ha := ((obp_prog g).agree (agree_canon component hP hx)).1
      rw [hs] at ha
      simp [steps, par, h0, ha]
    have h3 : store0 n N K X Y 3 ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [store0] at this
      simp [hXl] at this
      exact h0 (by simpa using this)
    refine ⟨run (prog g) (store0 n N K X Y), ?_, ?_⟩
    · rw [hst]
      exact detRun_branch_ne h3 (detRun_prog (prog g) (wf_prog g) (coinFree_prog g) _)
    · intro i hi
      have hblank := blank_store0 n N K X Y
      have h2 : bitsVal (store0 n N K X Y 2) = K := by
        simp only [store0]
        exact bitsVal_bitsBE_of_lt (Nat.lt_size_self K)
      have hs3 : (store0 n N K X Y 3).length = n * N * K := hXl
      have hs4 : store0 n N K X Y 4 = Y := rfl
      have hgl : (carryOp g (store0 n N K X Y 4) (store0 n N K X Y 4)).2.length = n * N * K := by
        rw [hs4]; simpa using hYl
      have hlm : l = (List.range (n * N)).map fun e => addF K (x.getD e 0) (Gv K (y.getD e 0)) := by
        have := hmean n N K x y hK hx1 hy1 hxv hyv
        rw [hl] at this
        exact (List.cons.inj this).1
      rw [run_prog g hK hE _ hblank h2 hs3 hgl i hi, outputStore_eq component hpar hout n N K l i hi, hlm]
      split_ifs
      · rw [List.flatMap_map]
        refine List.flatMap_congr fun e he => ?_
        have he' := List.mem_range.mp he
        rw [hs4, show store0 n N K X Y 3 = X from rfl, hX, blk_flatMap hxv (by omega),
          hg K y hyv e (by omega)]
      · rfl

end Impl

/-! ### Running time -/

theorem length_getD_le {l : List (List Bool)} {B : ℕ} (h : ∀ w ∈ l, w.length ≤ B) (i : ℕ) :
    (l.getD i []).length ≤ B := by
  rcases Nat.lt_or_ge i l.length with hi | hi
  · rw [List.getD_eq_getElem _ _ hi]; exact h _ (List.getElem_mem hi)
  · rw [List.getD_eq_default _ _ hi]; simp

theorem size_le_self (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

section Time

variable (component : Component) (hpar : component.params = ["n", "N", "K"])
  (hin : component.inputs = [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"])

include hpar hin in
theorem canon_eq (n N K : ℕ) :
    canon component 23 [n, N, K] = store0 n N K ((List.replicate (n * N) 0).flatMap (Component.bitsBE K))
      ((List.replicate (n * N) 0).flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3⟩ := env_eq component hpar n N K
  rw [canon, show component.zeroInputs [n, N, K] = [List.replicate (n * N) 0, List.replicate (n * N) 0] by
    simp [Component.zeroInputs, hin, pt, Size.eval, e1, e2], inputStore_eq component hpar hin]

include hpar hin in
/-- **The time of the program** on the canonical inputs is `Θ((n N K)²)`. -/
theorem steps_bounds (g : DigitOp) {n N K : ℕ} (h0 : n * N * K ≠ 0) :
    n * N * K * (n * N * K) ≤ exactTime (prog g) (canon component 23 [n, N, K]) ∧
      exactTime (prog g) (canon component 23 [n, N, K]) ≤ 400 * (n * N * K + 1) * (n * N * K + 1) := by
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
  have hN : 0 < N := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
  have hK : 0 < K := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
  rw [canon_eq component hpar hin]
  set Z := (List.replicate (n * N) 0).flatMap (Component.bitsBE K)
  have hZ : Z.length = n * N * K := by rw [length_flatMap_bitsBE, List.length_replicate]
  have hblank := blank_store0 n N K Z Z
  have h2 : bitsVal (store0 n N K Z Z 2) = K := bitsVal_bitsBE_of_lt (Nat.lt_size_self K)
  have hgl : (carryOp g (store0 n N K Z Z 4) (store0 n N K Z Z 4)).2.length = n * N * K := by
    show (carryOp g Z Z).2.length = _; simpa using hZ
  have hE : 0 < n * N := Nat.mul_pos hn hN
  have hm : maxLen (store0 n N K Z Z) ≤ n * N * K := by
    have h1 : n ≤ n * N * K := by
      rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right n (Nat.mul_pos hN hK)
    have h2 : N ≤ n * N * K := by
      rw [Nat.mul_comm n N, Nat.mul_assoc]; exact Nat.le_mul_of_pos_right N (Nat.mul_pos hn hK)
    have h3 : K ≤ n * N * K := Nat.le_mul_of_pos_left K (Nat.mul_pos hn hN)
    refine (maxLen_le_iff _ _).mpr fun i => length_getD_le (fun w hw => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have := size_le_self n; have := size_le_self N; have := size_le_self K
    rcases hw with rfl | rfl | rfl | rfl | rfl <;> simp [Component.length_bitsBE, hZ] <;> omega
  refine ⟨le_exactTime_prog g hK hE _ hblank h2 hZ, ?_⟩
  refine (exactTime_prog_le g hK hE _ hblank h2 hZ hgl).trans ?_
  exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (by omega)) (by omega)

end Time

theorem tight_of (component : Component) (hpar : component.params = ["n", "N", "K"])
    (hin : component.inputs = [pt "x" (.mul "n" "N") "K", pt "y" (.mul "n" "N") "K"]) (g : DigitOp) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      steps component g ps ≤ C * ((Size.mul (.mul (.mul "n" "N") "K") (.mul (.mul "n" "N") "K")).eval 0
        (component.env ps) + 1) ∧
      (Size.mul (.mul (.mul "n" "N") "K") (.mul (.mul "n" "N") "K")).eval 0 (component.env ps) ≤
        C * steps component g ps := by
  refine ⟨1601, by norm_num, fun ps hps => ?_⟩
  rw [hpar] at hps
  match ps, hps with
  | [n, N, K], _ =>
    obtain ⟨e1, e2, e3⟩ := env_eq component hpar n N K
    simp only [Size.eval, e1, e2, e3]
    by_cases h0 : n * N * K = 0
    · simp [steps, par, h0]
    · have hst : steps component g [n, N, K] = exactTime (prog g) (canon component 23 [n, N, K]) + 1 := by
        simp [steps, par, h0]
      obtain ⟨hl, hu⟩ := steps_bounds component hpar hin g h0
      rw [hst]
      set c := n * N * K
      have hc : 1 ≤ c := Nat.pos_of_ne_zero h0
      constructor <;> nlinarith

/-! ### `RAdd` and `RSub` -/

theorem getD_lt {K : ℕ} {x : List ℕ} (hx : ∀ v ∈ x, v < 2 ^ K) (j : ℕ) : x.getD j 0 < 2 ^ K := by
  rcases Nat.lt_or_ge j x.length with hj | hj
  · rw [List.getD_eq_getElem _ _ hj]; exact hx _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ hj]; exact Nat.two_pow_pos K

theorem implements_add :
    (toComponent (MultiTapePTM.ofDeterministic (tm keepOp) : PM 23 _)).Implements RAdd
      (steps RAdd keepOp) :=
  implements RAdd rfl rfl rfl rfl keepOp (fun _ b => b)
    (fun n N K x y => ⟨_, rfl, length_rlist _ _ _ _⟩)
    (fun n N K x y hK hx hy hxv hyv => by
      show [rlist N K n fun r => relems N K x r + relems N K y r] = _
      congr 1
      refine rlist_eq _ _ _ _ _ fun r i hi => ?_
      rw [Negacyclic.coeffs_add, Pi.add_apply, coeffs_relems, coeffs_relems]
      exact val_add hK (getD_lt hxv _) (getD_lt hyv _))
    (fun K y hy e he => by rw [carryOp_keepOp, blk_flatMap hy he])

theorem implements_sub :
    (toComponent (MultiTapePTM.ofDeterministic (tm notOp) : PM 23 _)).Implements RSub
      (steps RSub notOp) :=
  implements RSub rfl rfl rfl rfl notOp (fun K b => 2 ^ K - 1 - b)
    (fun n N K x y => ⟨_, rfl, length_rlist _ _ _ _⟩)
    (fun n N K x y hK hx hy hxv hyv => by
      show [rlist N K n fun r => relems N K x r - relems N K y r] = _
      congr 1
      refine rlist_eq _ _ _ _ _ fun r i hi => ?_
      rw [Negacyclic.coeffs_sub, Pi.sub_apply, coeffs_relems, coeffs_relems]
      exact val_sub hK (getD_lt hxv _) (getD_lt hyv _))
    (fun K y hy e he => by
      rw [carryOp_notOp, blk_not (by rw [length_flatMap_bitsBE]; exact Nat.mul_le_mul_right _ he),
        blk_flatMap hy he])

/-- The description length bound. -/
def sizeBound (g : DigitOp) : ℕ :=
  6 * ((prog g).size + triv.size + 1) * 3 ^ 23 *
    ComponentMachine.entryBits 23 ((prog g).size + triv.size + 1)

theorem descLen_le (g : DigitOp) :
    (toComponent (MultiTapePTM.ofDeterministic (tm g) : PM 23 _)).descLen ≤ sizeBound g := by
  rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, card_state, card_state, sizeBound]

end ArithAddTM

/-- **`RAdd` on column primitives**: an element loop of Mersenne additions, `Θ((n N K)²)` steps;
`4` steps when `n N K = 0`. -/
noncomputable def RAdd.tm : Impl RAdd where
  label := "tm"
  cost := .mul (.mul (.mul "n" "N") "K") (.mul (.mul "n" "N") "K")
  steps := ArithAddTM.steps RAdd keepOp
  size := ArithAddTM.sizeBound keepOp
  shaped := RAdd.shaped
  machine := ⟨_, ArithAddTM.implements_add, by decide, ArithAddTM.descLen_le keepOp⟩
  tight := ArithAddTM.tight_of RAdd rfl rfl keepOp

/-- **`RSub` on column primitives**: `RAdd` on the complement of `y`, `Θ((n N K)²)` steps;
`4` steps when `n N K = 0`. -/
noncomputable def RSub.tm : Impl RSub where
  label := "tm"
  cost := .mul (.mul (.mul "n" "N") "K") (.mul (.mul "n" "N") "K")
  steps := ArithAddTM.steps RSub notOp
  size := ArithAddTM.sizeBound notOp
  shaped := RSub.shaped
  machine := ⟨_, ArithAddTM.implements_sub, by decide, ArithAddTM.descLen_le notOp⟩
  tight := ArithAddTM.tight_of RSub rfl rfl notOp

end AdvancedCryptography.ExpLUT.Arch
