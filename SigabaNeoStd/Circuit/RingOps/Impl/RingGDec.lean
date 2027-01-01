import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.RingGDecTime

/-!
# `GDec` on column primitives

The program of `SigabaNeoStd.Circuit.RingOps.Impl.RingGDecRun` on the input word of `n N` coefficients of `K` bits:
`mask`, then `n` rounds of `elem` and `dropRow`, then `|O|` idle rounds over the output. The machine
first reads the input tape: when it is blank (`n N K = 0`) a primitive on that tape alone halts in
a constant number of steps. The output has `n N K²` bits; every primitive appends at most one bit
and sweeps every tape, so the time is `Θ((n N K²)²)`.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing
open SigabaNeo.Lattices

namespace GDecTM

open RotBlocksTM (rep)

/-! ### The meaning -/

theorem range_mul_flatMap (K : ℕ) (g : ℕ → List Bool) : ∀ n,
    (List.range (n * K)).flatMap g = (List.range n).flatMap fun e => (List.range K).flatMap
      fun i => g (e * K + i)
  | 0 => by simp
  | n + 1 => by
    rw [Nat.succ_mul, List.range_add, List.flatMap_append, range_mul_flatMap K g n,
      List.range_succ, List.flatMap_append, List.flatMap_singleton, List.flatMap_map]

theorem ofFn_eq_map {N : ℕ} (f : Fin N → ℕ) (g : ℕ → ℕ) (h : ∀ j (hj : j < N), f ⟨j, hj⟩ = g j) :
    List.ofFn f = (List.range N).map g :=
  List.ext_getElem (by simp) fun j h1 h2 => by simp [h]

theorem digit_val (K x i : ℕ) (hK : 1 ≤ K) :
    (if ((x : ZMod (modQ K)).val).testBit i then (1 : ZMod (modQ K)) else 0).val % 2 ^ K =
      if (x % (2 ^ K - 1)).testBit i then 1 else 0 := by
  rw [ZMod.val_natCast]
  split_ifs with h
  · rcases Nat.lt_or_ge K 2 with hK2 | hK2
    · have : K = 1 := by omega
      subst this
      rw [show modQ 1 = 1 from rfl, Nat.mod_one, Nat.zero_testBit] at h
      exact absurd h (by simp)
    · have h4 : 4 ≤ 2 ^ K := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK2
      have : Fact (1 < modQ K) := ⟨by simp only [modQ]; omega⟩
      rw [ZMod.val_one, Nat.mod_eq_of_lt (by omega)]
  · simp

theorem bitsBE_digit (K : ℕ) (hK : 1 ≤ K) (b : Bool) :
    Component.bitsBE K (if b then 1 else 0) = List.replicate (K - 1) false ++ [b] := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  unfold Component.bitsBE
  rw [List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
  congr 1
  · rw [List.map_congr_left (g := fun _ => false) fun i _ => by
      cases b <;> simp [Nat.testBit_succ]]
    simp
  · cases b <;> simp

theorem meaning_bits (n N K : ℕ) (x : List ℕ) (hK : 1 ≤ K) :
    ((GDec.meaning [n, N, K] [x] []).headD []).flatMap (Component.bitsBE K) = digitsW n N K x := by
  simp only [GDec, par, port, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons, rlist,
    rcoefs, List.flatMap_assoc]
  rw [range_mul_flatMap K _ n]
  unfold digitsW
  refine List.flatMap_congr fun e he => List.flatMap_congr fun i hi => ?_
  rw [List.mem_range] at hi
  have hq : (e * K + i) / K = e := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hi, Nat.zero_add]
  have hr : (e * K + i) % K = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [hq, hr, ofFn_eq_map _ (fun j => if ((x.getD (e * N + j) 0) % (2 ^ K - 1)).testBit i then 1
      else 0) fun j hj => ?_, List.flatMap_map]
  · refine List.flatMap_congr fun j _ => ?_
    exact bitsBE_digit K hK _ ▸ (by split_ifs <;> simp)
  · simp only [coeffs_binaryDigit, relems, relem, List.getD_cons_succ,
      List.getD_cons_zero, Fin.val_cast]
    refine (digit_val K _ i hK).trans ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

/-! ### Inputs and outputs -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : GDec.Admissible ps xs) :
    ∃ n N K x, ps = [n, N, K] ∧ xs = [x] ∧ x.length = n * N ∧ ∀ v ∈ x, v < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, N, K], [x], _, _ =>
    simp only [GDec, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, Size.eval] at hsh
    obtain ⟨ha, ha'⟩ := hsh
    exact ⟨n, N, K, x, rfl, rfl, by simpa [Component.env, List.lookup] using ha,
      by simpa [Component.env, List.lookup] using ha'⟩

theorem inputStore_eq (n N K : ℕ) (x : List ℕ) :
    GDec.inputStore 23 [n, N, K] [x] =
      st (r0 (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size K) K)
        (x.flatMap (Component.bitsBE K))) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, GDec, pt, Size.eval, Component.env, List.lookup, st, r0]

theorem outputStore0_eq (n N K : ℕ) (y : List ℕ) :
    GDec.outputStore0 23 [n, N, K] [y] = ofList [y.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, GDec, pt, Size.eval, Component.env, List.lookup]

theorem outputStore_eq (n N K : ℕ) (y : List ℕ) :
    GDec.outputStore 23 [n, N, K] [y] = ofList [[], [], [], y.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore, Component.words, GDec, pt, Size.eval, Component.env, List.lookup]

theorem run_prog_out (n N K : ℕ) (x : List ℕ) (hx : x.length = n * N) (hx' : ∀ v ∈ x, v < 2 ^ K)
    (hK : 1 ≤ K) :
    run prog (GDec.inputStore 23 [n, N, K] [x]) =
      GDec.outputStore0 23 [n, N, K] (GDec.meaning [n, N, K] [x] []) := by
  have hm : GDec.meaning [n, N, K] [x] [] = [(GDec.meaning [n, N, K] [x] []).headD []] := rfl
  have h := run_prog (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size N) N)
    (Component.bitsBE (Nat.size K) K) x (by simp only [RotBlocksTM.bitsVal_param]; exact hx)
    (by simp only [RotBlocksTM.bitsVal_param]; exact hx')
  simp only [RotBlocksTM.bitsVal_param] at h
  rw [inputStore_eq, h, hm, outputStore0_eq, meaning_bits n N K x hK, allPlanes_eq n N K x hx]

/-! ### The gated machine -/

/-- Clear the word tape (blank when the call has no elements). -/
def triv : Prog 1 := line (.clear 0) []

def eT : Fin 1 ↪ Fin 23 := ⟨fun _ => 3, fun a b _ => Subsingleton.elim a b⟩

theorem eT0 : eT 0 = 3 := rfl

noncomputable def tm : MultiTapeTM 23 Bool (Option ((relay GDec prog).State ⊕ triv.State)) :=
  MultiTapeTM.branch 3 (detP (relay GDec prog)) ((detP triv).extendTapes eT)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 * par ps 1 * par ps 2 = 0 then
    exactTime triv (fun j => canon GDec 23 ps (eT j)) + 1
  else exactTime (relay GDec prog) (canon GDec 23 ps) + 1

theorem hP : ∀ i ∈ P, ParamOrBlank GDec i.val := by
  intro i hi
  simp only [P, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and] at hi
  have : i.val ≠ 3 := fun h => hi (Or.inl (Fin.ext h))
  simp only [ParamOrBlank, GDec, List.length_cons, List.length_nil]
  omega

theorem length_bits (n N K : ℕ) (x : List ℕ) (hx : x.length = n * N) :
    (x.flatMap (Component.bitsBE K)).length = n * N * K := by
  simp [List.length_flatMap, Component.length_bitsBE, hx, List.sum_replicate]

theorem meaning_nil (n N K : ℕ) (x : List ℕ) (hx : x.length = n * N) (h0 : n * N * K = 0) :
    ((GDec.meaning [n, N, K] [x] []).headD []).flatMap (Component.bitsBE K) = [] := by
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    simp [Component.bitsBE]
  · rw [meaning_bits n N K x hK]
    apply List.eq_nil_of_length_eq_zero
    rw [length_digitsW n N K x hK]
    have : n * N = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · exact h
      · omega
    rcases Nat.mul_eq_zero.mp this with h | h <;> simp [h]

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 23 _)).Implements GDec steps := by
  refine implements_det tm GDec steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨n, N, K, x, rfl, rfl, hx1, hx2⟩ := admissible hx
  have hl := length_bits n N K x hx1
  have h3 : GDec.inputStore 23 [n, N, K] [x] 3 = x.flatMap (Component.bitsBE K) := by
    rw [inputStore_eq]; rfl
  have hm : GDec.meaning [n, N, K] [x] [] = [(GDec.meaning [n, N, K] [x] []).headD []] := rfl
  by_cases h0 : n * N * K = 0
  · have hb : GDec.inputStore 23 [n, N, K] [x] 3 = [] := by
      rw [h3]; exact List.eq_nil_of_length_eq_zero (by rw [hl, h0])
    refine ⟨place eT (GDec.inputStore 23 [n, N, K] [x])
      (run triv (fun j => GDec.inputStore 23 [n, N, K] [x] (eT j))), ?_, ?_⟩
    · rw [show steps [n, N, K] =
          exactTime triv (fun j => canon GDec 23 [n, N, K] (eT j)) + 1 by
        simp [steps, par, h0]]
      exact detRun_branch_eq (tm₁ := detP (relay GDec prog)) hb
        (detRun_obl eT triv (wf_line _ _) (coinFree_line _ _) (obl_line _ _)
          (sameLens_inputStore_canon GDec hx))
    · intro i hi
      rw [hm, outputStore_eq, meaning_nil n N K x hx1 h0]
      by_cases hi3 : i = 3
      · subst hi3
        rw [← eT0, place_apply_embed]
        simp [triv, line, run_prim, Prim.apply, ofList]
        rfl
      · have hn : i ∉ Set.range eT := by
          rintro ⟨j, rfl⟩; exact hi3 rfl
        rw [place_apply_of_not_mem _ _ _ hn, inputStore_eq]
        have h4 : 4 ≤ i.val := by
          have : i.val ≠ 3 := fun h => hi3 (Fin.ext h)
          simp only [List.length_cons, List.length_nil] at hi
          omega
        fin_cases i <;> first | rfl | (simp at h4)
  · have hK : 1 ≤ K := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
    have hb : GDec.inputStore 23 [n, N, K] [x] 3 ≠ [] := by
      rw [h3]; intro h; have := congrArg List.length h
      simp only [hl, List.length_nil] at this; exact h0 this
    refine ⟨run (relay GDec prog) (GDec.inputStore 23 [n, N, K] [x]), ?_, fun i hi => ?_⟩
    · rw [show steps [n, N, K] =
          exactTime (relay GDec prog) (canon GDec 23 [n, N, K]) + 1 by
        simp [steps, par, h0]]
      have hA := ObP.agree_seq obp_partA obp_finB (Finset.empty_subset _)
        (agree_canon GDec hP hx)
      exact detRun_branch_ne (tm₂ := (detP triv).extendTapes eT) hb
        (detRun_relay' GDec prog wf coinFree hA.1 hA.2)
    · exact run_relay_agree GDec (by decide) prog rfl _ _
        (run_prog_out n N K x hx1 hx2 hK) i hi

/-! ### Running time -/

theorem canon_eq (n N K : ℕ) :
    canon GDec 23 [n, N, K] =
      st (r0 (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size K) K)
        ((List.replicate (n * N) 0).flatMap (Component.bitsBE K))) := by
  rw [canon, show GDec.zeroInputs [n, N, K] = [List.replicate (n * N) 0] by
    simp [Component.zeroInputs, GDec, pt, Component.env, Size.eval, List.lookup], inputStore_eq]

theorem steps_bounds (n N K : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) (hK : 1 ≤ K) :
    n * (K * (N * K)) * (2 * (n * (K * (N * K))) + 4) ≤
      exactTime prog (canon GDec 23 [n, N, K]) ∧
    exactTime prog (canon GDec 23 [n, N, K]) ≤
      200 * (Nat.size n + Nat.size N + Nat.size K + 20 * (n * (K * (N * K))) + 3) *
        (Nat.size n + Nat.size N + Nat.size K + 20 * (n * (K * (N * K))) + 3) := by
  rw [canon_eq]
  have h := prog_bounds (Component.bitsBE (Nat.size n) n) (Component.bitsBE (Nat.size N) N)
    (Component.bitsBE (Nat.size K) K) (List.replicate (n * N) 0)
    (by rw [List.length_replicate, RotBlocksTM.bitsVal_param, RotBlocksTM.bitsVal_param])
    (by intro v hv; rw [List.eq_of_mem_replicate hv]; exact Nat.two_pow_pos _)
    (by rw [RotBlocksTM.bitsVal_param]; exact hn) (by rw [RotBlocksTM.bitsVal_param]; exact hN)
    (by rw [RotBlocksTM.bitsVal_param]; exact hK)
  simp only [RotBlocksTM.bitsVal_param, Component.length_bitsBE] at h
  exact h

/-- The cost `(n K · N K)²`: the output has `n N K²` bits and every primitive sweeps it. -/
def cost : Size :=
  .mul (.mul (.mul "n" "K") (.mul "N" "K")) (.mul (.mul "n" "K") (.mul "N" "K"))

theorem triv_le (s : Tape.Store 1) (hs : maxLen s ≤ 0) : exactTime triv s ≤ 5 :=
  (exactTime_line_le _ _ s hs).trans (by norm_num)

theorem maxLen_view (n N K : ℕ) (h0 : n * N * K = 0) :
    maxLen (fun j => canon GDec 23 [n, N, K] (eT j)) ≤ 0 := by
  refine (maxLen_le_iff _ _).mpr fun j => ?_
  rw [canon_eq, Subsingleton.elim j 0, eT0]
  show ((List.replicate (n * N) 0).flatMap (Component.bitsBE K)).length ≤ 0
  rw [length_bits n N K _ (List.length_replicate ..), h0]

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = GDec.params.length →
    steps ps ≤ C * (cost.eval 0 (GDec.env ps) + 1) ∧
      cost.eval 0 (GDec.env ps) ≤ C * steps ps := by
  refine tight_split GDec _ steps (fun ps => par ps 0 * par ps 1 * par ps 2 = 0) 6
    (fun ps hps h0 => ?_) ⟨1000000, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [n, N, K], _ =>
      have e1 : GDec.env [n, N, K] "n" = n := rfl
      have e2 : GDec.env [n, N, K] "N" = N := rfl
      have e3 : GDec.env [n, N, K] "K" = K := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, cost,
        Size.eval, e1, e2, e3]
      have := triv_le _ (maxLen_view n N K h0)
      refine ⟨by omega, ?_⟩
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · rcases Nat.mul_eq_zero.mp h with h | h <;> simp [h]
      · simp [h]
  · match ps, hps with
    | [n, N, K], _ =>
      have e1 : GDec.env [n, N, K] "n" = n := rfl
      have e2 : GDec.env [n, N, K] "N" = N := rfl
      have e3 : GDec.env [n, N, K] "K" = K := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, cost,
        Size.eval, e1, e2, e3]
      have hn : 1 ≤ n := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hN : 1 ≤ N := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hK : 1 ≤ K := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hr := relay_bounds GDec (p := prog) rfl (canon GDec 23 [n, N, K])
      rw [show GDec.outputs.length = 1 from rfl] at hr
      obtain ⟨hlo, hup⟩ := steps_bounds n N K hn hN hK
      rw [show n * K * (N * K) = n * (K * (N * K)) by ring]
      obtain ⟨Q, hQ⟩ : ∃ Q, Q = n * (K * (N * K)) := ⟨_, rfl⟩
      rw [← hQ] at hlo hup ⊢
      have hNK : 1 ≤ N * K := Nat.mul_le_mul hN hK
      have hKNK : 1 ≤ K * (N * K) := Nat.mul_le_mul hK hNK
      have qn : n ≤ Q := hQ ▸ Nat.le_mul_of_pos_right n hKNK
      have qKNK : K * (N * K) ≤ Q := hQ ▸ Nat.le_mul_of_pos_left _ hn
      have qNK : N * K ≤ Q := (Nat.le_mul_of_pos_left _ hK).trans qKNK
      have qN : N ≤ Q := (Nat.le_mul_of_pos_right N hK).trans qNK
      have qK : K ≤ Q := (Nat.le_mul_of_pos_left K hN).trans qNK
      have s1 := size_le_self n
      have s2 := size_le_self N
      have s3 := size_le_self K
      have hA : Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3 ≤ 26 * Q := by omega
      have pu := Nat.mul_le_mul hA hA
      have e4 : 26 * Q * (26 * Q) = 676 * (Q * Q) := by ring
      have e5 : Q * (2 * Q + 4) = 2 * (Q * Q) + 4 * Q := by ring
      have e6 : 200 * (Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3) *
          (Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3) =
          200 * ((Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3) *
            (Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3)) := by ring
      rw [e5] at hlo
      rw [e6] at hup
      rw [e4] at pu
      generalize (Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3) *
        (Nat.size n + Nat.size N + Nat.size K + 20 * Q + 3) = X at *
      generalize Q * Q = Y at *
      generalize exactTime prog (canon GDec 23 [n, N, K]) = T at *
      generalize exactTime (relay GDec prog) (canon GDec 23 [n, N, K]) = R at *
      constructor <;> omega

end GDecTM

/-- **`GDec` on column primitives**: `Θ((n K · N K)²)` steps for `n N K ≥ 1` (the output has
`n N K²` bits and every primitive sweeps every tape), a constant number when `n N K = 0`. -/
noncomputable def GDec.tm : Impl GDec where
  label := "tm"
  cost := GDecTM.cost
  steps := GDecTM.steps
  size := 6 * Fintype.card (Option ((relay GDec GDecTM.prog).State ⊕ GDecTM.triv.State)) * 3 ^ 23 *
    ComponentMachine.entryBits 23 (Fintype.card (Option ((relay GDec GDecTM.prog).State ⊕
      GDecTM.triv.State)))
  shaped := GDec.shaped
  machine := ⟨_, GDecTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := GDecTM.tight

end SigabaNeo.Circuit.RingOps
