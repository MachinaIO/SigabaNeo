import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.ArithAdd
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.VecMat

/-!
# `VecMat` on column primitives

`y_c = Σ_{a<m} x_a M_{a c}` over `ℤ_{2^K − 1}[X]/(X^N + 1)`. The machine has 40 tapes (`0` `m`,
`1` `n`, `2` `N`, `3` `K`, `4` `x`, `5` `M`, then work tapes) and reads the parameter tapes
`1`, `2`, `3` first:

* `n = 0`, `N = 0` or `K = 0`: a single primitive clearing tape `4` alone (the output is empty, and
  so is `M`); `O(1)` steps unless `n = 0`, when it sweeps the word of `x` (`m N K` cells);
* otherwise the program `RingArithmetic.VecMat.prog`: Horner-style negacyclic multiply-accumulates
  over the `m n` products, then a canonicalisation pass. Its time is
  `Θ((m n N K)² N + (n N K)²)`: each of the `m n` ring products takes `N` rounds of `Θ(N K)`
  primitives sweeping the word of `M` (`m n N K` cells), and the setup and the final pass take
  `Θ(n N K)` primitives on words of `n N K` cells.

Cost: `(m n N K)² N + (n N K)² + m N K`.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices.Algo.NegaG

namespace ArithVecMatTM

open ArithAddTM (coeffs_relems length_flatMap_bitsBE length_getD_le)

/-- The program of the main branch. -/
abbrev VP : Prog 40 := RingArithmetic.VecMat.prog

/-! ### Ring words -/

theorem rlist_eq' (N K n : ℕ) (f : ℕ → RR N K) (h : ℕ → ℕ)
    (hf : ∀ r < n, ∀ i (hi : i < N), ((f r).coeffs ⟨i, hi⟩).val % 2 ^ K = h (r * N + i)) :
    rlist N K n f = (List.range (n * N)).map h := by
  rw [← RingArithmetic.Pointwise.flatMap_range_ofFn N h n]
  unfold rlist rcoefs
  refine List.flatMap_congr fun r hr => ?_
  congr 1
  funext i
  exact hf r (List.mem_range.mp hr) i.val i.isLt

theorem relems_eq {N K : ℕ} {x : List ℕ} (hx : ∀ v ∈ x, v < 2 ^ K) {a : ℕ}
    (ha : (a + 1) * N ≤ x.length) :
    relems N K x a = RingArithmetic.decW N K (RingArithmetic.blkW (N * K) a (x.flatMap (Component.bitsBE K))) := by
  refine ext_coefG fun i hi => ?_
  have hlt : a * N + i < x.length := by rw [Nat.succ_mul] at ha; omega
  rw [coefG_of_lt _ hi, coeffs_relems, RingArithmetic.coefG_decW _ hi,
    RingArithmetic.VecMat.blk_blkW _ hi, RingArithmetic.Pointwise.blk_flatMap hx hlt]

/-! ### The shape of the Component -/

theorem env_eq (m n N K : ℕ) :
    VecMat.env [m, n, N, K] "m" = m ∧ VecMat.env [m, n, N, K] "n" = n ∧
      VecMat.env [m, n, N, K] "N" = N ∧ VecMat.env [m, n, N, K] "K" = K := by
  simp [Component.env, VecMat, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : VecMat.Admissible ps xs) :
    ∃ m n N K x y, ps = [m, n, N, K] ∧ xs = [x, y] ∧ x.length = m * N ∧
      y.length = m * n * N ∧ (∀ v ∈ x, v < 2 ^ K) ∧ ∀ v ∈ y, v < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [show VecMat.params = ["m", "n", "N", "K"] from rfl] at hps
  rw [show VecMat.inputs = [pt "x" (.mul "m" "N") "K", pt "M" (.mul (.mul "m" "n") "N") "K"]
    from rfl] at hxl hsh
  match ps, xs, hps, hxl with
  | [m, n, N, K], [x, y], _, _ =>
    obtain ⟨e1, e2, e3, e4⟩ := env_eq m n N K
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval, e1, e2, e3, e4] at hsh
    exact ⟨m, n, N, K, x, y, rfl, rfl, hsh.1.1, hsh.2.1, hsh.1.2, hsh.2.2⟩

/-- The tapes at the start. -/
def store0 (m n N K : ℕ) (X Y : List Bool) : Tape.Store 40 := fun i =>
  [Component.bitsBE (Nat.size m) m, Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size N) N,
    Component.bitsBE (Nat.size K) K, X, Y].getD i.val []

theorem inputStore_eq (m n N K : ℕ) (x y : List ℕ) :
    VecMat.inputStore 40 [m, n, N, K] [x, y] =
      store0 m n N K (x.flatMap (Component.bitsBE K)) (y.flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3, e4⟩ := env_eq m n N K
  funext i
  simp [Component.inputStore, Component.words, pt, Size.eval, e1, e2, e3, e4, store0,
    show VecMat.inputs = [pt "x" (.mul "m" "N") "K", pt "M" (.mul (.mul "m" "n") "N") "K"]
      from rfl]

theorem outputStore_eq (m n N K : ℕ) (l : List ℕ) (i : Fin 40) (hi : 4 ≤ i.val) :
    VecMat.outputStore 40 [m, n, N, K] [l] i = if i.val = 4 then l.flatMap (Component.bitsBE K) else [] := by
  obtain ⟨e1, e2, e3, e4⟩ := env_eq m n N K
  simp only [Component.outputStore, Component.words, show VecMat.outputs = [pt "y" (.mul "n" "N") "K"] from rfl,
    pt, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Size.eval, e4,
    List.cons_append, List.nil_append]
  split_ifs with h4
  · rw [show i.val = 4 from h4]; rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem blank_store0 (m n N K : ℕ) (X Y : List Bool) (i : Fin 40) (hi : 6 ≤ i.val) :
    store0 m n N K X Y i = [] :=
  List.getD_eq_default _ _ (by simp; omega)

/-! ### The machine -/

/-- One primitive on tape `x`. -/
def triv : Prog 1 := .prim (.clear 0)

/-- The tape `x`. -/
def e4 : Fin 1 ↪ Fin 40 := ⟨fun _ => 4, fun _ _ _ => Subsingleton.elim _ _⟩

/-- Clear tape `x`. -/
noncomputable def clr :=
  (Exact.detOf (compile triv)).extendTapes e4

/-- Read tapes `n`, `N`, `K`: the program if none is blank, the clearing of `x` otherwise. -/
noncomputable def tm :=
  MultiTapeTM.branch 1 (MultiTapeTM.branch 2 (MultiTapeTM.branch 3 (Exact.detOf (compile VP)) clr)
    clr) clr

/-- The exact number of steps. -/
noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 1 = 0 then exactTime triv (fun j => canon VecMat 40 ps (e4 j)) + 1
  else if par ps 2 = 0 then 5
  else if par ps 3 = 0 then 6
  else exactTime VP (canon VecMat 40 ps) + 3

theorem exactTime_triv_nil (s : Tape.Store 40) (h : s 4 = []) :
    exactTime triv (fun j => s (e4 j)) = 3 := by
  have hm : maxLen (fun j => s (e4 j)) = 0 :=
    Nat.le_zero.mp ((maxLen_le_iff _ _).mpr fun j => by show (s 4).length ≤ 0; simp [h])
  simp [triv, exactTime, hm, Prim.pad]

theorem bitsBE_size_zero : Component.bitsBE (Nat.size 0) 0 = [] := by simp [Component.bitsBE]

/-- The final words of the clearing of `x` are the outputs when the outputs and `M` are empty. -/
theorem out_clr {m n N K : ℕ} {X Y : List Bool} (hY : Y = []) {l : List ℕ}
    (hl : l.flatMap (Component.bitsBE K) = []) (i : Fin 40) (hi : 4 ≤ i.val) :
    place e4 (store0 m n N K X Y) (run triv (fun j => store0 m n N K X Y (e4 j))) i =
      VecMat.outputStore 40 [m, n, N, K] [l] i := by
  rw [outputStore_eq m n N K l i hi, hl]
  by_cases hi4 : i = 4
  · subst hi4
    simp only [ite_self]
    rw [show (4 : Fin 40) = e4 0 from rfl, place_apply_embed]
    simp [triv, run_prim, Prim.apply]
  · have hn : i ∉ Set.range e4 := by
      rintro ⟨j, rfl⟩; exact hi4 rfl
    rw [place_apply_of_not_mem _ _ _ hn, ite_self]
    by_cases hi5 : i.val = 5
    · have : i = 5 := Fin.ext hi5
      subst this
      simp [store0, hY]
    · exact blank_store0 m n N K X Y i (by have : i.val ≠ 4 := fun h => hi4 (Fin.ext h); omega)

theorem nil_iff (v : ℕ) : Component.bitsBE (Nat.size v) v = [] ↔ v = 0 := by
  constructor
  · intro h
    have := congrArg List.length h
    rw [Component.length_bitsBE, List.length_nil, Nat.size_eq_zero] at this
    exact this
  · rintro rfl; exact bitsBE_size_zero

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 40 _)).Implements VecMat steps := by
  have hr : ∀ ps, VecMat.randAt ps = 0 := fun ps => by simp [Component.randAt, VecMat, Size.eval]
  refine implements_det tm VecMat steps hr fun ps xs hx => ?_
  obtain ⟨m, n, N, K, x, y, rfl, rfl, hx1, hy1, hxv, hyv⟩ := admissible hx
  have hs := inputStore_eq m n N K x y
  set X := x.flatMap (Component.bitsBE K) with hX
  set Y := y.flatMap (Component.bitsBE K) with hY
  set S := store0 m n N K X Y with hS
  have hXl : X.length = m * N * K := by rw [hX, length_flatMap_bitsBE, hx1]
  have hYl : Y.length = m * n * N * K := by rw [hY, length_flatMap_bitsBE, hy1]
  set f : ℕ → RR N K := fun c => ∑ a ∈ Finset.range m,
    relems N K x a * relems N K y (a * n + c) with hf
  have hmean : VecMat.meaning [m, n, N, K] [x, y] [] = [rlist N K n f] := rfl
  set l := rlist N K n f with hl
  have hll : (l.flatMap (Component.bitsBE K)).length = n * N * K := by
    rw [length_flatMap_bitsBE, hl, length_rlist]
  rw [hs, hmean]
  have e1 : S 1 = Component.bitsBE (Nat.size n) n := rfl
  have e2 : S 2 = Component.bitsBE (Nat.size N) N := rfl
  have e3 : S 3 = Component.bitsBE (Nat.size K) K := rfl
  by_cases hn : n = 0
  · subst hn
    have h1 : S 1 = [] := by rw [e1]; exact bitsBE_size_zero
    have hst : steps [m, 0, N, K] = exactTime triv (fun j => S (e4 j)) + 1 := by
      have := (Obl.prim (Prim.clear (0 : Fin 1))).exactTime_eq
        (fun j => sameLens_inputStore_canon (k := 40) VecMat hx (e4 j))
      rw [hs] at this
      simp only [steps, par, List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte]
      rw [show triv = .prim (.clear 0) from rfl, this]
    refine ⟨_, hst ▸ detRun_branch_eq h1 (detRun_progE e4 triv trivial rfl S), ?_⟩
    exact out_clr (List.eq_nil_of_length_eq_zero (by rw [hYl]; simp))
      (List.eq_nil_of_length_eq_zero (by rw [hll]; simp))
  have h1 : S 1 ≠ [] := by rw [e1]; exact fun h => hn ((nil_iff n).mp h)
  by_cases hN : N = 0
  · subst hN
    have h2 : S 2 = [] := by rw [e2]; exact bitsBE_size_zero
    have h4 : S 4 = [] := List.eq_nil_of_length_eq_zero (by show X.length = 0; rw [hXl]; simp)
    have hst : steps [m, n, 0, K] = exactTime triv (fun j => S (e4 j)) + 1 + 1 := by
      rw [exactTime_triv_nil S h4]
      simp [steps, par, hn]
    refine ⟨_, hst ▸ detRun_branch_ne h1 (detRun_branch_eq h2
      (detRun_progE e4 triv trivial rfl S)), ?_⟩
    exact out_clr (List.eq_nil_of_length_eq_zero (by rw [hYl]; simp))
      (List.eq_nil_of_length_eq_zero (by rw [hll]; simp))
  have h2 : S 2 ≠ [] := by rw [e2]; exact fun h => hN ((nil_iff N).mp h)
  by_cases hK : K = 0
  · subst hK
    have h3 : S 3 = [] := by rw [e3]; exact bitsBE_size_zero
    have h4 : S 4 = [] := List.eq_nil_of_length_eq_zero (by show X.length = 0; rw [hXl]; simp)
    have hst : steps [m, n, N, 0] = exactTime triv (fun j => S (e4 j)) + 1 + 1 + 1 := by
      rw [exactTime_triv_nil S h4]
      simp [steps, par, hn, hN]
    refine ⟨_, hst ▸ detRun_branch_ne h1 (detRun_branch_ne h2 (detRun_branch_eq h3
      (detRun_progE e4 triv trivial rfl S))), ?_⟩
    exact out_clr (List.eq_nil_of_length_eq_zero (by rw [hYl]; simp))
      (List.eq_nil_of_length_eq_zero (by rw [hll]; simp))
  have h3 : S 3 ≠ [] := by rw [e3]; exact fun h => hK ((nil_iff K).mp h)
  have hn' : 0 < n := Nat.pos_of_ne_zero hn
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  have hK' : 0 < K := Nat.pos_of_ne_zero hK
  have hst : steps [m, n, N, K] = exactTime VP S + 1 + 1 + 1 := by
    have hP : ∀ i ∈ RingArithmetic.VecMat.pubP, ParamOrBlank VecMat i.val := by
      intro i hi
      simp only [RingArithmetic.VecMat.pubP, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl
      · left; simp [VecMat]
      · left; simp [VecMat]
      · left; simp [VecMat]
      · left; simp [VecMat]
      · right; simp [VecMat]
    have ha := (RingArithmetic.VecMat.obp_prog.agree (agree_canon VecMat hP hx)).1
    rw [hs] at ha
    simp [steps, par, hn, hN, hK, ha]
  refine ⟨run VP S, hst ▸ detRun_branch_ne h1 (detRun_branch_ne h2 (detRun_branch_ne h3
    (detRun_prog VP RingArithmetic.VecMat.wf_prog RingArithmetic.VecMat.coinFree_prog S))), ?_⟩
  intro i hi
  have hblank := blank_store0 m n N K X Y
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    RingArithmetic.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  have hX4 : (S 4).length = m * (N * K) := by show X.length = _; rw [hXl]; ring
  have hY5 : (S 5).length = m * (n * (N * K)) := by show Y.length = _; rw [hYl]; ring
  rw [RingArithmetic.VecMat.run_prog S hblank (hb m) (hb n) (hb N) (hb K) hn' hN' hK' hX4 hY5 i hi,
    outputStore_eq m n N K l i hi]
  split_ifs
  · have hlm : l = (List.range (n * N)).map fun e =>
        RingArithmetic.canonV K (RingArithmetic.blk K e (RingArithmetic.VecMat.yF m n N K X Y)) := by
      refine rlist_eq' _ _ _ _ _ fun r hr i hi => ?_
      have hsum : f r = ∑ a ∈ Finset.range m,
          RingArithmetic.decW N K (RingArithmetic.blkW (N * K) a X) *
            RingArithmetic.decW N K (RingArithmetic.blkW (N * K) (a * n + r) Y) := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have ha' := Finset.mem_range.mp ha
        rw [relems_eq hxv (by rw [hx1]; exact Nat.mul_le_mul_right N ha'),
          relems_eq hyv (by
            rw [hy1]
            have : a * n + r + 1 ≤ m * n := by nlinarith
            exact Nat.mul_le_mul_right N this)]
      have hv := RingArithmetic.blk_lt K (r * N + i) (RingArithmetic.VecMat.yF m n N K X Y)
      have hXa : X.length = m * (N * K) := hX4
      have hYa : Y.length = m * (n * (N * K)) := hY5
      rw [← coefG_of_lt _ hi, hsum, ← RingArithmetic.VecMat.cast_blk_yF hn' hN' hK' hXa hYa hr hi,
        ← RingArithmetic.canonV_eq_val hK' hv]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (RingArithmetic.Pointwise.canonV_le _ _) hv)
    rw [hlm, List.flatMap_map]
    rfl
  · rfl

/-! ### Running time -/

/-- The cost expression. -/
def costE : Size :=
  .add (.add (.mul (.mul (.mul (.mul (.mul "m" "n") "N") "K") (.mul (.mul (.mul "m" "n") "N") "K"))
    "N") (.mul (.mul (.mul "n" "N") "K") (.mul (.mul "n" "N") "K"))) (.mul (.mul "m" "N") "K")

theorem canon_eq (m n N K : ℕ) :
    canon VecMat 40 [m, n, N, K] = store0 m n N K
      ((List.replicate (m * N) 0).flatMap (Component.bitsBE K))
      ((List.replicate (m * n * N) 0).flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3, e4⟩ := env_eq m n N K
  rw [canon, show VecMat.zeroInputs [m, n, N, K] =
    [List.replicate (m * N) 0, List.replicate (m * n * N) 0] by
      simp [Component.zeroInputs, pt, Size.eval, e1, e2, e3,
        show VecMat.inputs = [pt "x" (.mul "m" "N") "K", pt "M" (.mul (.mul "m" "n") "N") "K"]
          from rfl], inputStore_eq]

/-- **The time of the program** on the canonical inputs. -/
theorem steps_bounds {m n N K : ℕ} (hn : 0 < n) (hN : 0 < N) (hK : 0 < K) :
    18 * (m * (n * (N * (N * K)))) * (m * (n * (N * K))) + 18 * (n * N * K) * (n * (N * K)) ≤
        exactTime VP (canon VecMat 40 [m, n, N, K]) ∧
      exactTime VP (canon VecMat 40 [m, n, N, K]) ≤
        1000 * (m * (n * (N * K)) + n * (N * K) + 1 + 1) * (m * (n * (N * K)) + n * (N * K) + 1 + 1) +
          300 * (m * (n * (N * (N * K)))) * (m * (n * (N * K)) + n * (N * K) + 1 + 1) := by
  rw [canon_eq]
  set X := (List.replicate (m * N) 0).flatMap (Component.bitsBE K)
  set Y := (List.replicate (m * n * N) 0).flatMap (Component.bitsBE K)
  have hX : X.length = m * (N * K) := by rw [length_flatMap_bitsBE, List.length_replicate]; ring
  have hY : Y.length = m * (n * (N * K)) := by
    rw [length_flatMap_bitsBE, List.length_replicate]; ring
  have hblank := blank_store0 m n N K X Y
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    RingArithmetic.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  refine ⟨RingArithmetic.VecMat.le_exactTime_prog _ hblank (hb m) (hb n) (hb N) (hb K) hn hN hK hX hY,
    ?_⟩
  have hZ1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have hmT : m ≤ m * (n * (N * K)) := Nat.le_mul_of_pos_right m (Nat.mul_pos hn hZ1)
  have hnZ : n ≤ n * (N * K) := Nat.le_mul_of_pos_right n hZ1
  have hNZ : N ≤ n * (N * K) :=
    le_trans (Nat.le_mul_of_pos_right N hK) (Nat.le_mul_of_pos_left _ hn)
  have hKZ : K ≤ n * (N * K) :=
    le_trans (Nat.le_mul_of_pos_left K hN) (Nat.le_mul_of_pos_left _ hn)
  have hXT : m * (N * K) ≤ m * (n * (N * K)) :=
    Nat.mul_le_mul_left m (Nat.le_mul_of_pos_left _ hn)
  have hm : maxLen (store0 m n N K X Y) ≤ m * (n * (N * K)) + n * (N * K) + 1 := by
    refine (maxLen_le_iff _ _).mpr fun i => length_getD_le (fun w hw => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have := size_le_self m; have := size_le_self n; have := size_le_self N
    have := size_le_self K
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Component.length_bitsBE, hX, hY] <;>
      omega
  exact RingArithmetic.VecMat.exactTime_prog_le _ hblank (hb m) (hb n) (hb N) (hb K) hn hN hK hX hY
    hm (by omega) (by omega)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = VecMat.params.length →
    steps ps ≤ C * (costE.eval 0 (VecMat.env ps) + 1) ∧
      costE.eval 0 (VecMat.env ps) ≤ C * steps ps := by
  refine ⟨20000, by norm_num, fun ps hps => ?_⟩
  rw [show VecMat.params = ["m", "n", "N", "K"] from rfl] at hps
  match ps, hps with
  | [m, n, N, K], _ =>
    obtain ⟨v1, v2, v3, v4⟩ := env_eq m n N K
    simp only [costE, Size.eval, v1, v2, v3, v4]
    by_cases hn : n = 0
    · subst hn
      have hc : (canon VecMat 40 [m, 0, N, K] 4).length = m * N * K := by
        rw [canon_eq]; simp [store0, length_flatMap_bitsBE]
      have hm : maxLen (fun j => canon VecMat 40 [m, 0, N, K] (e4 j)) = m * N * K := by
        refine le_antisymm ((maxLen_le_iff _ _).mpr fun j => ?_) ?_
        · exact le_of_eq hc
        · exact le_trans (le_of_eq hc.symm)
            (length_le_maxLen (fun j => canon VecMat 40 [m, 0, N, K] (e4 j)) 0)
      have ht : exactTime triv (fun j => canon VecMat 40 [m, 0, N, K] (e4 j)) =
          2 * (m * N * K) + 3 := by
        simp [triv, exactTime, hm, Prim.pad]
      have hst : steps [m, 0, N, K] = 2 * (m * N * K) + 4 := by
        simp only [steps, par, List.getD_cons_succ, List.getD_cons_zero, ↓reduceIte, ht]
      rw [hst]
      simp only [Nat.mul_zero, Nat.zero_mul, Nat.zero_add, Nat.add_zero]
      constructor <;> omega
    by_cases hN : N = 0
    · subst hN
      simp [steps, par, hn]
    by_cases hK : K = 0
    · subst hK
      simp [steps, par, hn, hN]
    have hn' : 0 < n := Nat.pos_of_ne_zero hn
    have hN' : 0 < N := Nat.pos_of_ne_zero hN
    have hK' : 0 < K := Nat.pos_of_ne_zero hK
    have hst : steps [m, n, N, K] = exactTime VP (canon VecMat 40 [m, n, N, K]) + 3 := by
      simp [steps, par, hn, hN, hK]
    obtain ⟨hl, hu⟩ := steps_bounds (m := m) hn' hN' hK'
    rw [hst]
    generalize exactTime VP (canon VecMat 40 [m, n, N, K]) = e at hl hu ⊢
    have c1 : m * n * N * K = m * (n * (N * K)) := by ring
    have c2 : n * N * K = n * (N * K) := by ring
    have c3 : m * (n * (N * (N * K))) = m * (n * (N * K)) * N := by ring
    have c4 : m * N * K ≤ m * (n * (N * K)) := by
      rw [show m * (n * (N * K)) = n * (m * N * K) by ring]
      exact Nat.le_mul_of_pos_left _ hn'
    rw [c1, c2]
    rw [c3, c2] at hl
    rw [c3] at hu
    generalize hT : m * (n * (N * K)) = T at hl hu c4 ⊢
    generalize hZ : n * (N * K) = Z at hl hu hT ⊢
    have hTZ : T * Z ≤ T * T := by
      rcases Nat.eq_zero_or_pos m with h | h
      · rw [← hT, h]; simp
      · exact Nat.mul_le_mul_left T (by rw [← hT]; exact Nat.le_mul_of_pos_left _ h)
    have hTT : T ≤ T * T := by
      rcases Nat.eq_zero_or_pos T with h | h
      · rw [h]
      · exact Nat.le_mul_of_pos_left T h
    have hTN : T * T ≤ T * T * N := Nat.le_mul_of_pos_right _ hN'
    have q1 : (T + Z + 1 + 1) * (T + Z + 1 + 1) ≤ 12 * (T * T * N + Z * Z + 1) := by nlinarith
    have q2 : T * N * (T + Z + 1 + 1) ≤ 4 * (T * T * N) := by
      have e : T * N * (T + Z + 1 + 1) = (T * T + T * Z + 2 * T) * N := by ring
      rw [e]
      have : T * T + T * Z + 2 * T ≤ 4 * (T * T) := by omega
      calc (T * T + T * Z + 2 * T) * N ≤ 4 * (T * T) * N := Nat.mul_le_mul_right N this
        _ = 4 * (T * T * N) := by ring
    have e5 : 1000 * (T + Z + 1 + 1) * (T + Z + 1 + 1) =
        1000 * ((T + Z + 1 + 1) * (T + Z + 1 + 1)) := by ring
    have e6 : 300 * (T * N) * (T + Z + 1 + 1) = 300 * (T * N * (T + Z + 1 + 1)) := by ring
    have e7 : 18 * (T * N) * T = 18 * (T * T * N) := by ring
    have e8 : 18 * Z * Z = 18 * (Z * Z) := by ring
    rw [e5, e6] at hu
    rw [e7, e8] at hl
    constructor <;> omega

/-- The description length bound. -/
def sizeBound : ℕ :=
  6 * (((VP.size + triv.size + 1) + triv.size + 1) + triv.size + 1) * 3 ^ 40 *
    ComponentMachine.entryBits 40 (((VP.size + triv.size + 1) + triv.size + 1) + triv.size + 1)

theorem descLen_le : (toComponent (MultiTapePTM.ofDeterministic tm : PM 40 _)).descLen ≤ sizeBound := by
  rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, Fintype.card_option, Fintype.card_sum,
    Fintype.card_option, Fintype.card_sum, card_state, card_state]
  exact le_rfl

end ArithVecMatTM

/-- **`VecMat` on column primitives**: Horner-style negacyclic multiply-accumulates,
`Θ((m n N K)² N + (n N K)²)` steps when `n N K > 0`; the clearing of `x` (`Θ(m N K)` steps)
otherwise. -/
noncomputable def VecMat.tm : Impl VecMat where
  label := "tm"
  cost := ArithVecMatTM.costE
  steps := ArithVecMatTM.steps
  size := ArithVecMatTM.sizeBound
  shaped := VecMat.shaped
  machine := ⟨_, ArithVecMatTM.implements, by decide, ArithVecMatTM.descLen_le⟩
  tight := ArithVecMatTM.tight

end SigabaNeo.Circuit.RingOps
