import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.ArithVecMat
import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.MatMul

/-!
# `MatMulT` on column primitives

`Z_{a b} = Σ_{c<n} X_{a c} Y_{b c}` over `ℤ_{2^K − 1}[X]/(X^N + 1)`. The machine has 40 tapes
(`0` `m`, `1` `n`, `2` `p`, `3` `N`, `4` `K`, `5` `X`, `6` `Y`, then work tapes) and reads the
parameter tapes `0`, `2`, `3`, `4` first:

* `m = 0`, `p = 0`, `N = 0` or `K = 0`: two primitives clearing the tapes `X` and `Y` (the output
  is empty); `Θ(m n N K + p n N K)` steps;
* otherwise the program `RingArithmetic.MatMul.prog`: one negacyclic multiply-accumulate per term
  `X_{a c} Y_{b c}`, then a canonicalisation pass. With `L = N K`, `W = m p n N L + m p L` and
  `S = m n L + p n L + m p L` (the cells of `X`, `Y` and `Z`), its time is `Θ(W S)`: each of the
  `m p n` ring products takes `N` rounds of `Θ(L)` primitives, the `m p` swaps of the queue
  `Θ(L)` primitives, and every primitive sweeps words of `Θ(S)` cells.

Cost: `(m p n N L + m p L) (m n L + p n L + m p L) + (m + p) n N K`.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices.Algo.NegaG

namespace ArithMatMulTTM

open ArithAddTM (coeffs_relems length_flatMap_bitsBE length_getD_le)
open ArithVecMatTM (rlist_eq' relems_eq nil_iff bitsBE_size_zero)

/-- The program of the main branch. -/
abbrev MP : Prog 40 := RingArithmetic.MatMul.prog

/-! ### The shape of the Component -/

theorem env_eq (m n p N K : ℕ) :
    MatMulT.env [m, n, p, N, K] "m" = m ∧ MatMulT.env [m, n, p, N, K] "n" = n ∧
      MatMulT.env [m, n, p, N, K] "p" = p ∧ MatMulT.env [m, n, p, N, K] "N" = N ∧
        MatMulT.env [m, n, p, N, K] "K" = K := by
  simp [Component.env, MatMulT, List.lookup]

theorem inputs_eq : MatMulT.inputs =
    [pt "X" (.mul (.mul "m" "n") "N") "K", pt "Y" (.mul (.mul "p" "n") "N") "K"] := rfl

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : MatMulT.Admissible ps xs) :
    ∃ m n p N K x y, ps = [m, n, p, N, K] ∧ xs = [x, y] ∧ x.length = m * n * N ∧
      y.length = p * n * N ∧ (∀ v ∈ x, v < 2 ^ K) ∧ ∀ v ∈ y, v < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [show MatMulT.params = ["m", "n", "p", "N", "K"] from rfl] at hps
  rw [inputs_eq] at hxl hsh
  match ps, xs, hps, hxl with
  | [m, n, p, N, K], [x, y], _, _ =>
    obtain ⟨e1, e2, e3, e4, e5⟩ := env_eq m n p N K
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval, e1, e2, e3, e4, e5] at hsh
    exact ⟨m, n, p, N, K, x, y, rfl, rfl, hsh.1.1, hsh.2.1, hsh.1.2, hsh.2.2⟩

/-- The tapes at the start. -/
def store0 (m n p N K : ℕ) (X Y : List Bool) : Tape.Store 40 := fun i =>
  [Component.bitsBE (Nat.size m) m, Component.bitsBE (Nat.size n) n, Component.bitsBE (Nat.size p) p,
    Component.bitsBE (Nat.size N) N, Component.bitsBE (Nat.size K) K, X, Y].getD i.val []

theorem inputStore_eq (m n p N K : ℕ) (x y : List ℕ) :
    MatMulT.inputStore 40 [m, n, p, N, K] [x, y] =
      store0 m n p N K (x.flatMap (Component.bitsBE K)) (y.flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := env_eq m n p N K
  funext i
  simp [Component.inputStore, Component.words, pt, Size.eval, e1, e2, e3, e4, e5, store0, inputs_eq]

theorem outputStore_eq (m n p N K : ℕ) (l : List ℕ) (i : Fin 40) (hi : 5 ≤ i.val) :
    MatMulT.outputStore 40 [m, n, p, N, K] [l] i =
      if i.val = 5 then l.flatMap (Component.bitsBE K) else [] := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := env_eq m n p N K
  simp only [Component.outputStore, Component.words,
    show MatMulT.outputs = [pt "Z" (.mul (.mul "m" "p") "N") "K"] from rfl,
    pt, List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, Size.eval, e5,
    List.cons_append, List.nil_append]
  split_ifs with h5
  · rw [show i.val = 5 from h5]; rfl
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem blank_store0 (m n p N K : ℕ) (X Y : List Bool) (i : Fin 40) (hi : 7 ≤ i.val) :
    store0 m n p N K X Y i = [] :=
  List.getD_eq_default _ _ (by simp; omega)

/-! ### The machine -/

/-- Clear the two tapes. -/
def clr2 : Prog 2 := .seq (.prim (.clear 0)) (.prim (.clear 1))

/-- The tapes `X` and `Y`. -/
def e56 : Fin 2 ↪ Fin 40 :=
  ⟨fun j => ⟨j.val + 5, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

/-- Clear the tapes `X` and `Y`. -/
noncomputable def clr :=
  (Exact.detOf (compile clr2)).extendTapes e56

/-- Read tapes `m`, `p`, `N`, `K`: the program if none is blank, the clearing of `X` and `Y`
otherwise. -/
noncomputable def tm :=
  MultiTapeTM.branch 0 (MultiTapeTM.branch 2 (MultiTapeTM.branch 3 (MultiTapeTM.branch 4
    (Exact.detOf (compile MP)) clr) clr) clr) clr

/-- The steps of the clearing on the canonical inputs. -/
noncomputable def tClr (ps : List ℕ) : ℕ := exactTime clr2 (fun j => canon MatMulT 40 ps (e56 j))

/-- The exact number of steps. -/
noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then tClr ps + 1
  else if par ps 2 = 0 then tClr ps + 2
  else if par ps 3 = 0 then tClr ps + 3
  else if par ps 4 = 0 then tClr ps + 4
  else exactTime MP (canon MatMulT 40 ps) + 4

theorem wf_clr2 : clr2.WF := wf_of_wfB rfl

theorem obl_clr2 : clr2.Obl := Obl.seq (Obl.prim _) (Obl.prim _)

theorem tClr_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : MatMulT.Admissible ps xs) :
    exactTime clr2 (fun j => MatMulT.inputStore 40 ps xs (e56 j)) = tClr ps :=
  obl_clr2.exactTime_eq fun j => sameLens_inputStore_canon (k := 40) MatMulT hx (e56 j)

/-- The final words of the clearing are the outputs when the outputs are empty. -/
theorem out_clr {m n p N K : ℕ} {X Y : List Bool} {l : List ℕ}
    (hl : l.flatMap (Component.bitsBE K) = []) (i : Fin 40) (hi : 5 ≤ i.val) :
    place e56 (store0 m n p N K X Y) (run clr2 (fun j => store0 m n p N K X Y (e56 j))) i =
      MatMulT.outputStore 40 [m, n, p, N, K] [l] i := by
  rw [outputStore_eq m n p N K l i hi, hl, ite_self]
  by_cases h5 : i.val = 5
  · rw [show i = e56 0 from Fin.ext h5, place_apply_embed]
    simp [clr2, run_prim, Prim.apply]
  by_cases h6 : i.val = 6
  · rw [show i = e56 1 from Fin.ext h6, place_apply_embed]
    simp [clr2, run_prim, Prim.apply]
  have hn : i ∉ Set.range e56 := by
    rintro ⟨j, rfl⟩
    fin_cases j
    · exact h5 rfl
    · exact h6 rfl
  rw [place_apply_of_not_mem _ _ _ hn]
  exact blank_store0 m n p N K X Y i (by omega)

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 40 _)).Implements MatMulT steps := by
  have hr : ∀ ps, MatMulT.randAt ps = 0 := fun ps => by simp [Component.randAt, MatMulT, Size.eval]
  refine implements_det tm MatMulT steps hr fun ps xs hx => ?_
  obtain ⟨m, n, p, N, K, x, y, rfl, rfl, hx1, hy1, hxv, hyv⟩ := admissible hx
  have hs := inputStore_eq m n p N K x y
  have ht := tClr_eq hx
  rw [hs] at ht
  set X := x.flatMap (Component.bitsBE K) with hX
  set Y := y.flatMap (Component.bitsBE K) with hY
  set S := store0 m n p N K X Y with hS
  have hXl : X.length = m * n * N * K := by rw [hX, length_flatMap_bitsBE, hx1]
  have hYl : Y.length = p * n * N * K := by rw [hY, length_flatMap_bitsBE, hy1]
  set f : ℕ → RR N K := fun r => ∑ c ∈ Finset.range n,
    relems N K x (r / p * n + c) * relems N K y (r % p * n + c) with hf
  have hmean : MatMulT.meaning [m, n, p, N, K] [x, y] [] = [rlist N K (m * p) f] := rfl
  set l := rlist N K (m * p) f with hl
  have hll : (l.flatMap (Component.bitsBE K)).length = m * p * N * K := by
    rw [length_flatMap_bitsBE, hl, length_rlist]
  rw [hs, hmean]
  have e0 : S 0 = Component.bitsBE (Nat.size m) m := rfl
  have e2 : S 2 = Component.bitsBE (Nat.size p) p := rfl
  have e3 : S 3 = Component.bitsBE (Nat.size N) N := rfl
  have e4 : S 4 = Component.bitsBE (Nat.size K) K := rfl
  have run_clr := detRun_progE e56 clr2 wf_clr2 rfl S
  rw [ht] at run_clr
  have hnil : ∀ (h : m * p * N * K = 0), l.flatMap (Component.bitsBE K) = [] := fun h =>
    List.eq_nil_of_length_eq_zero (by rw [hll, h])
  by_cases hm : m = 0
  · subst hm
    have h0 : S 0 = [] := by rw [e0]; exact bitsBE_size_zero
    have hst : steps [0, n, p, N, K] = tClr [0, n, p, N, K] + 1 := by simp [steps, par]
    exact ⟨_, hst ▸ detRun_branch_eq h0 run_clr, out_clr (hnil (by simp))⟩
  have h0 : S 0 ≠ [] := by rw [e0]; exact fun h => hm ((nil_iff m).mp h)
  by_cases hp : p = 0
  · subst hp
    have h2 : S 2 = [] := by rw [e2]; exact bitsBE_size_zero
    have hst : steps [m, n, 0, N, K] = tClr [m, n, 0, N, K] + 1 + 1 := by simp [steps, par, hm]
    exact ⟨_, hst ▸ detRun_branch_ne h0 (detRun_branch_eq h2 run_clr), out_clr (hnil (by simp))⟩
  have h2 : S 2 ≠ [] := by rw [e2]; exact fun h => hp ((nil_iff p).mp h)
  by_cases hN : N = 0
  · subst hN
    have h3 : S 3 = [] := by rw [e3]; exact bitsBE_size_zero
    have hst : steps [m, n, p, 0, K] = tClr [m, n, p, 0, K] + 1 + 1 + 1 := by
      simp [steps, par, hm, hp]
    exact ⟨_, hst ▸ detRun_branch_ne h0 (detRun_branch_ne h2 (detRun_branch_eq h3 run_clr)),
      out_clr (hnil (by simp))⟩
  have h3 : S 3 ≠ [] := by rw [e3]; exact fun h => hN ((nil_iff N).mp h)
  by_cases hK : K = 0
  · subst hK
    have h4 : S 4 = [] := by rw [e4]; exact bitsBE_size_zero
    have hst : steps [m, n, p, N, 0] = tClr [m, n, p, N, 0] + 1 + 1 + 1 + 1 := by
      simp [steps, par, hm, hp, hN]
    exact ⟨_, hst ▸ detRun_branch_ne h0 (detRun_branch_ne h2 (detRun_branch_ne h3
      (detRun_branch_eq h4 run_clr))), out_clr (hnil (by simp))⟩
  have h4 : S 4 ≠ [] := by rw [e4]; exact fun h => hK ((nil_iff K).mp h)
  have hm' : 0 < m := Nat.pos_of_ne_zero hm
  have hp' : 0 < p := Nat.pos_of_ne_zero hp
  have hN' : 0 < N := Nat.pos_of_ne_zero hN
  have hK' : 0 < K := Nat.pos_of_ne_zero hK
  have hst : steps [m, n, p, N, K] = exactTime MP S + 1 + 1 + 1 + 1 := by
    have hP : ∀ i ∈ RingArithmetic.MatMul.pubP, ParamOrBlank MatMulT i.val := by
      intro i hi
      simp only [RingArithmetic.MatMul.pubP, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl | rfl | rfl | rfl
      · left; simp [MatMulT]
      · left; simp [MatMulT]
      · left; simp [MatMulT]
      · left; simp [MatMulT]
      · left; simp [MatMulT]
      · right; simp [MatMulT]
    have ha := (RingArithmetic.MatMul.obp_prog.agree (agree_canon MatMulT hP hx)).1
    rw [hs] at ha
    simp [steps, par, hm, hp, hN, hK, ha]
  refine ⟨run MP S, hst ▸ detRun_branch_ne h0 (detRun_branch_ne h2 (detRun_branch_ne h3
    (detRun_branch_ne h4 (detRun_prog MP RingArithmetic.MatMul.wf_prog
      RingArithmetic.MatMul.coinFree_prog S)))), ?_⟩
  intro i hi
  have hblank := blank_store0 m n p N K X Y
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    RingArithmetic.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  have hX5 : (S 5).length = m * (n * (N * K)) := by show X.length = _; rw [hXl]; ring
  have hY6 : (S 6).length = p * (n * (N * K)) := by show Y.length = _; rw [hYl]; ring
  rw [RingArithmetic.MatMul.run_prog S hblank (hb m) (hb n) (hb p) (hb N) (hb K) hm' hp' hN' hK'
    hX5 hY6 i hi, outputStore_eq m n p N K l i hi]
  split_ifs
  · have hlm : l = (List.range (m * p * N)).map fun e =>
        RingArithmetic.canonV K (RingArithmetic.blk K e (RingArithmetic.MatMul.zF m n p N K X Y)) := by
      refine rlist_eq' _ _ _ _ _ fun r hr i hi => ?_
      have hq : r / p + 1 ≤ m := (Nat.div_lt_iff_lt_mul hp').mpr hr
      have hmod : r % p + 1 ≤ p := Nat.mod_lt _ hp'
      have hsum : f r = ∑ c ∈ Finset.range n,
          RingArithmetic.decW N K (RingArithmetic.blkW (N * K) (r / p * n + c) X) *
            RingArithmetic.decW N K (RingArithmetic.blkW (N * K) (r % p * n + c) Y) := by
        refine Finset.sum_congr rfl fun c hc => ?_
        have hc' := Finset.mem_range.mp hc
        have a1 : r / p * n + c + 1 ≤ m * n :=
          le_trans (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right n hq)
        have a2 : r % p * n + c + 1 ≤ p * n :=
          le_trans (by rw [Nat.succ_mul]; omega) (Nat.mul_le_mul_right n hmod)
        rw [relems_eq hxv (by rw [hx1]; exact Nat.mul_le_mul_right N a1),
          relems_eq hyv (by rw [hy1]; exact Nat.mul_le_mul_right N a2)]
      have hv := RingArithmetic.blk_lt K (r * N + i) (RingArithmetic.MatMul.zF m n p N K X Y)
      have hXa : X.length = m * (n * (N * K)) := hX5
      have hYa : Y.length = p * (n * (N * K)) := hY6
      rw [← coefG_of_lt _ hi, hsum, ← RingArithmetic.MatMul.cast_blk_zF hp' hN' hK' hXa hYa hr hi,
        ← RingArithmetic.canonV_eq_val hK' hv]
      exact Nat.mod_eq_of_lt (lt_of_le_of_lt (RingArithmetic.Pointwise.canonV_le _ _) hv)
    rw [hlm, List.flatMap_map]
    rfl
  · rfl

/-! ### Running time -/

/-- `N K`. -/
def sL : Size := .mul "N" "K"

/-- The cost expression `(m p n N L + m p L) (m n L + p n L + m p L) + (m + p) n N K`. -/
def costE : Size :=
  .add (.mul (.add (.mul (.mul (.mul "m" "p") "n") (.mul "N" sL)) (.mul (.mul "m" "p") sL))
    (.add (.add (.mul (.mul "m" "n") sL) (.mul (.mul "p" "n") sL)) (.mul (.mul "m" "p") sL)))
    (.mul (.mul (.add "m" "p") "n") sL)

theorem canon_eq (m n p N K : ℕ) :
    canon MatMulT 40 [m, n, p, N, K] = store0 m n p N K
      ((List.replicate (m * n * N) 0).flatMap (Component.bitsBE K))
      ((List.replicate (p * n * N) 0).flatMap (Component.bitsBE K)) := by
  obtain ⟨e1, e2, e3, e4, e5⟩ := env_eq m n p N K
  rw [canon, show MatMulT.zeroInputs [m, n, p, N, K] =
    [List.replicate (m * n * N) 0, List.replicate (p * n * N) 0] by
      simp [Component.zeroInputs, pt, Size.eval, e1, e2, e3, e4, inputs_eq], inputStore_eq]

/-- The steps of the clearing. -/
theorem exactTime_clr2 (v : Tape.Store 2) :
    (v 0).length + (v 1).length ≤ exactTime clr2 v ∧
      exactTime clr2 v ≤ 4 * ((v 0).length + (v 1).length) + 6 := by
  have h0 := length_le_maxLen v 0
  have h1 := length_le_maxLen v 1
  have hm : maxLen v ≤ (v 0).length + (v 1).length := (maxLen_le_iff _ _).mpr fun j => by
    fin_cases j <;> simp
  set w := run (.prim (.clear 0) : Prog 2) v
  have hw : maxLen w ≤ (v 1).length := (maxLen_le_iff _ _).mpr fun j => by
    fin_cases j <;> simp [w, run_prim, Prim.apply]
  have e : exactTime clr2 v = 2 * maxLen v + 3 + (2 * maxLen w + 3) := by
    simp [clr2, exactTime_seq, exactTime, Prim.pad, w]
  rw [e]
  constructor <;> omega

/-- **The time of the program** on the canonical inputs. -/
theorem steps_bounds {m n p N K : ℕ} (hm : 0 < m) (hp : 0 < p) (hN : 0 < N) (hK : 0 < K) :
    10 * (RingArithmetic.MatMul.wM K N n m p *
        (m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K))) ≤
        3 * exactTime MP (canon MatMulT 40 [m, n, p, N, K]) ∧
      exactTime MP (canon MatMulT 40 [m, n, p, N, K]) ≤
        1000 * ((m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K)) + 1 + 1) *
          ((m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K)) + 1 + 1) +
        300 * (RingArithmetic.MatMul.wM K N n m p *
          ((m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K)) + 1 + 1)) := by
  rw [canon_eq]
  set X := (List.replicate (m * n * N) 0).flatMap (Component.bitsBE K)
  set Y := (List.replicate (p * n * N) 0).flatMap (Component.bitsBE K)
  have hX : X.length = m * (n * (N * K)) := by
    rw [length_flatMap_bitsBE, List.length_replicate]; ring
  have hY : Y.length = p * (n * (N * K)) := by
    rw [length_flatMap_bitsBE, List.length_replicate]; ring
  have hblank := blank_store0 m n p N K X Y
  have hb : ∀ v : ℕ, bitsVal (Component.bitsBE (Nat.size v) v) = v := fun v =>
    RingArithmetic.bitsVal_bitsBE_of_lt (Nat.lt_size_self v)
  have hl := RingArithmetic.MatMul.le_exactTime_prog _ hblank (hb m) (hb n) (hb p) (hb N) (hb K)
    hm hp hN hK hX hY
  have e5 : store0 m n p N K X Y 5 = X := rfl
  have e6 : store0 m n p N K X Y 6 = Y := rfl
  rw [e5, e6, hX, hY] at hl
  refine ⟨hl, ?_⟩
  have hL1 : 1 ≤ N * K := Nat.mul_pos hN hK
  have hmL : m ≤ m * p * (N * K) := by
    rw [Nat.mul_assoc]; exact Nat.le_mul_of_pos_right m (Nat.mul_pos hp hL1)
  have hpL : p ≤ m * p * (N * K) :=
    le_trans (Nat.le_mul_of_pos_left p hm) (Nat.le_mul_of_pos_right _ hL1)
  have hNK : N * K ≤ m * p * (N * K) := Nat.le_mul_of_pos_left _ (Nat.mul_pos hm hp)
  have hnL : n * (N * K) ≤ m * (n * (N * K)) := Nat.le_mul_of_pos_left _ hm
  have hn : n ≤ n * (N * K) := Nat.le_mul_of_pos_right n hL1
  have hK' : K ≤ N * K := Nat.le_mul_of_pos_left K hN
  have hN' : N ≤ N * K := Nat.le_mul_of_pos_right N hK
  have hmp : m * p * (N * K) = m * (p * (N * K)) := by ring
  have hmx : maxLen (store0 m n p N K X Y) ≤
      m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K) + 1 := by
    refine (maxLen_le_iff _ _).mpr fun i => length_getD_le (fun w hw => ?_) _
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
    have := Nat.size_le_self m; have := Nat.size_le_self n; have := Nat.size_le_self p
    have := Nat.size_le_self N; have := Nat.size_le_self K
    rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [Component.length_bitsBE, hX, hY] <;> omega
  exact RingArithmetic.MatMul.exactTime_prog_le _ hblank (hb m) (hb n) (hb p) (hb N) (hb K) hm hp
    hN hK hX hY hmx (by omega) (by omega) (by omega) (by omega)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = MatMulT.params.length →
    steps ps ≤ C * (costE.eval 0 (MatMulT.env ps) + 1) ∧
      costE.eval 0 (MatMulT.env ps) ≤ C * steps ps := by
  refine ⟨30000, by norm_num, fun ps hps => ?_⟩
  rw [show MatMulT.params = ["m", "n", "p", "N", "K"] from rfl] at hps
  match ps, hps with
  | [m, n, p, N, K], _ =>
    obtain ⟨v1, v2, v3, v4, v5⟩ := env_eq m n p N K
    have hc : costE.eval 0 (MatMulT.env [m, n, p, N, K]) =
        RingArithmetic.MatMul.wM K N n m p *
          (m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K)) +
          (m * (n * (N * K)) + p * (n * (N * K))) := by
      simp only [costE, sL, Size.eval, v1, v2, v3, v4, v5, RingArithmetic.MatMul.wM]; ring
    rw [hc]
    -- the clearing branches
    have hcl : (canon MatMulT 40 [m, n, p, N, K] 5).length +
        (canon MatMulT 40 [m, n, p, N, K] 6).length = m * (n * (N * K)) + p * (n * (N * K)) := by
      rw [canon_eq]
      simp only [store0]
      simp [length_flatMap_bitsBE]
      ring
    obtain ⟨cl, cu⟩ := exactTime_clr2 (fun j => canon MatMulT 40 [m, n, p, N, K] (e56 j))
    have hv0 : canon MatMulT 40 [m, n, p, N, K] (e56 0) =
        canon MatMulT 40 [m, n, p, N, K] 5 := rfl
    have hv1 : canon MatMulT 40 [m, n, p, N, K] (e56 1) =
        canon MatMulT 40 [m, n, p, N, K] 6 := rfl
    rw [hv0, hv1, hcl] at cl cu
    have ht : tClr [m, n, p, N, K] = exactTime clr2
        (fun j => canon MatMulT 40 [m, n, p, N, K] (e56 j)) := rfl
    rw [← ht] at cl cu
    have hW0 : ∀ (h : m = 0 ∨ p = 0 ∨ N = 0 ∨ K = 0), RingArithmetic.MatMul.wM K N n m p = 0 := by
      intro h
      rcases h with h | h | h | h <;> simp [RingArithmetic.MatMul.wM, h]
    by_cases hm : m = 0
    · have hst : steps [m, n, p, N, K] = tClr [m, n, p, N, K] + 1 := by simp [steps, par, hm]
      rw [hst, hW0 (Or.inl hm)]
      constructor <;> omega
    by_cases hp : p = 0
    · have hst : steps [m, n, p, N, K] = tClr [m, n, p, N, K] + 2 := by
        simp [steps, par, hm, hp]
      rw [hst, hW0 (Or.inr (Or.inl hp))]
      constructor <;> omega
    by_cases hN : N = 0
    · have hst : steps [m, n, p, N, K] = tClr [m, n, p, N, K] + 3 := by
        simp [steps, par, hm, hp, hN]
      rw [hst, hW0 (Or.inr (Or.inr (Or.inl hN)))]
      constructor <;> omega
    by_cases hK : K = 0
    · have hst : steps [m, n, p, N, K] = tClr [m, n, p, N, K] + 4 := by
        simp [steps, par, hm, hp, hN, hK]
      rw [hst, hW0 (Or.inr (Or.inr (Or.inr hK)))]
      constructor <;> omega
    -- the main branch
    have hm' : 0 < m := Nat.pos_of_ne_zero hm
    have hp' : 0 < p := Nat.pos_of_ne_zero hp
    have hN' : 0 < N := Nat.pos_of_ne_zero hN
    have hK' : 0 < K := Nat.pos_of_ne_zero hK
    have hst : steps [m, n, p, N, K] = exactTime MP (canon MatMulT 40 [m, n, p, N, K]) + 4 := by
      simp [steps, par, hm, hp, hN, hK]
    obtain ⟨hl, hu⟩ := steps_bounds (n := n) hm' hp' hN' hK'
    rw [hst]
    generalize exactTime MP (canon MatMulT 40 [m, n, p, N, K]) = e at hl hu ⊢
    -- `S ≤ 3 W` and `1 ≤ S`
    have hL1 : 1 ≤ N * K := Nat.mul_pos hN' hK'
    have a1 : m * (n * (N * K)) ≤ m * p * (n * (N * (N * K))) := by
      rw [show m * p * (n * (N * (N * K))) = m * (n * (N * K)) * (p * N) by ring]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hp' hN')
    have a2 : p * (n * (N * K)) ≤ m * p * (n * (N * (N * K))) := by
      rw [show m * p * (n * (N * (N * K))) = p * (n * (N * K)) * (m * N) by ring]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos hm' hN')
    have a3 : 1 ≤ m * p * (N * K) := Nat.mul_pos (Nat.mul_pos hm' hp') hL1
    have hW : RingArithmetic.MatMul.wM K N n m p =
        m * p * (n * (N * (N * K))) + m * p * (N * K) := rfl
    generalize hSd : m * (n * (N * K)) + p * (n * (N * K)) + m * p * (N * K) = S at hl hu ⊢
    generalize RingArithmetic.MatMul.wM K N n m p = W at hl hu hW ⊢
    have hSW : S ≤ 3 * W := by omega
    have hS1 : 1 ≤ S := by omega
    have hab : m * (n * (N * K)) + p * (n * (N * K)) ≤ S := by omega
    generalize m * (n * (N * K)) + p * (n * (N * K)) = ab at hab ⊢
    have hW1 : 1 ≤ W := by omega
    have b1 : S ≤ W * S := Nat.le_mul_of_pos_left S hW1
    have b2 : (S + 1 + 1) * (S + 1 + 1) ≤ 9 * (S * S) := by
      have : S ≤ S * S := Nat.le_mul_of_pos_left S hS1
      have e : (S + 1 + 1) * (S + 1 + 1) = S * S + 4 * S + 4 := by ring
      omega
    have b3 : S * S ≤ 3 * (W * S) := by
      have := Nat.mul_le_mul_right S hSW
      have e : 3 * W * S = 3 * (W * S) := by ring
      omega
    have b4 : W * (S + 1 + 1) ≤ 3 * (W * S) := by
      have : W * (S + 1 + 1) = W * S + 2 * W := by ring
      have : W ≤ W * S := Nat.le_mul_of_pos_right W hS1
      omega
    have e1 : 1000 * (S + 1 + 1) * (S + 1 + 1) = 1000 * ((S + 1 + 1) * (S + 1 + 1)) := by ring
    rw [e1] at hu
    constructor <;> omega

/-- The description length bound. -/
def sizeBound : ℕ :=
  6 * ((((MP.size + clr2.size + 1) + clr2.size + 1) + clr2.size + 1) + clr2.size + 1) * 3 ^ 40 *
    ComponentMachine.entryBits 40
      ((((MP.size + clr2.size + 1) + clr2.size + 1) + clr2.size + 1) + clr2.size + 1)

theorem descLen_le : (toComponent (MultiTapePTM.ofDeterministic tm : PM 40 _)).descLen ≤ sizeBound := by
  rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, Fintype.card_option, Fintype.card_sum,
    Fintype.card_option, Fintype.card_sum, Fintype.card_option, Fintype.card_sum, card_state,
    card_state]
  exact le_rfl

end ArithMatMulTTM

/-- **`MatMulT` on column primitives**: one negacyclic multiply-accumulate per term,
`Θ((m p n N L + m p L) (m n L + p n L + m p L))` steps (`L = N K`) when `m p N K > 0`; the
clearing of `X` and `Y` (`Θ((m + p) n N K)` steps) otherwise. -/
noncomputable def MatMulT.tm : Impl MatMulT where
  label := "tm"
  cost := ArithMatMulTTM.costE
  steps := ArithMatMulTTM.steps
  size := ArithMatMulTTM.sizeBound
  shaped := MatMulT.shaped
  machine := ⟨_, ArithMatMulTTM.implements, by decide, ArithMatMulTTM.descLen_le⟩
  tight := ArithMatMulTTM.tight

end SigabaNeo.Circuit.RingOps
