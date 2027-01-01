import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.RingMonoMulTime
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `MonoMul` on column primitives

`MonoMul⟨N, K, E, m⟩` writes the `N` coefficient words (`K` bits each) of the monomial `X^{m x}`
for the `E`-bit input `x`. The machine first reads the parameter tape `N`: if it is blank
(`N = 0`) the output is empty and it clears the input word `x`, in `2 E + 4` steps. Otherwise it
runs the program `prog` (`SigabaNeoStd.Circuit.RingOps.Impl.RingMonoMulProg`) and `relay` moves the output word.

Each of the `N` rounds recomputes `t = (m mod 2N) x mod 2N` by schoolbook multiplication
(`Θ(|m| + E)` primitives) and appends one coefficient word (`Θ(K)` primitives), every primitive
sweeping words of total length `Θ(N K + N + K + E + |m|)`. With `|m| = Θ(log m)` the program takes
`Θ(N (log m + E + K + 1)(N K + N + K + E + log m))` steps.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate
open SigabaNeo.ComponentMachines.Monomial SigabaNeo.ComponentMachines.Words Cslib Turing
open SigabaNeo.Lattices

namespace MonoMulTM

/-! ### Inputs and outputs -/

/-- The binary word of a parameter. -/
abbrev Wb (x : ℕ) : List Bool := Component.bitsBE (Nat.size x) x

/-- The words of a call. -/
def bsOf (N K E m x : ℕ) : Bs := ⟨Wb N, Wb K, Wb E, Wb m, Component.bitsBE E x⟩

section
variable (N K E m x : ℕ)
theorem bsOf_N : (bsOf N K E m x).N = N := bitsVal_bitsBE_size N
theorem bsOf_K : (bsOf N K E m x).K = K := bitsVal_bitsBE_size K
theorem bsOf_m : (bsOf N K E m x).mv = m := bitsVal_bitsBE_size m
theorem bsOf_x (hx : x < 2 ^ E) : (bsOf N K E m x).xv = x := by
  show bitsVal (Component.bitsBE E x) = x
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hx]
theorem bsOf_len : (bsOf N K E m x).a0.length = Nat.size N ∧
    (bsOf N K E m x).a1.length = Nat.size K ∧ (bsOf N K E m x).a2.length = Nat.size E ∧
    (bsOf N K E m x).a3.length = Nat.size m ∧ (bsOf N K E m x).a4.length = E := by
  simp [bsOf, Component.length_bitsBE]
end

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : MonoMul.Admissible ps xs) :
    ∃ N K E m x, ps = [N, K, E, m] ∧ xs = [[x]] ∧ x < 2 ^ E := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [N, K, E, m], [v], _, _ =>
    simp only [MonoMul, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, Size.eval] at hsh
    obtain ⟨hv, hv'⟩ := hsh
    have hv1 : v.length = 1 := by simpa [Component.env, List.lookup] using hv
    match v, hv1 with
    | [x], _ => exact ⟨N, K, E, m, x, rfl, rfl, by simpa [Component.env, List.lookup] using hv'⟩

theorem inputStore_eq (N K E m x : ℕ) :
    MonoMul.inputStore 28 [N, K, E, m] [[x]] = S0 (bsOf N K E m x) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, MonoMul, pt, Size.eval, Component.env, List.lookup, bsOf]

theorem meaning_eq (N K E m x : ℕ) :
    MonoMul.meaning [N, K, E, m] [[x]] [] = [rcoefs N K (monoX N ^ (m * x))] := rfl

theorem outputStore0_eq (N K E m : ℕ) (W : List ℕ) :
    MonoMul.outputStore0 28 [N, K, E, m] [W] = ofList [W.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, MonoMul, pt, Size.eval, Component.env, List.lookup]

theorem outputStore_eq (N K E m : ℕ) (W : List ℕ) :
    MonoMul.outputStore 28 [N, K, E, m] [W] = ofList [[], [], [], [], W.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore, Component.words, MonoMul, pt, Size.eval, Component.env, List.lookup]

theorem Y_eq (N K E m x : ℕ) (hx : x < 2 ^ E) :
    Y (bsOf N K E m x) (bsOf N K E m x).N =
      (List.range N).flatMap fun i =>
        cw K (decide (m * x % (2 * N) = i)) (decide (m * x % (2 * N) = i + N)) := by
  unfold Y Bs.t
  rw [bsOf_N, bsOf_K, bsOf_m, bsOf_x N K E m x hx]

theorem run_out (N K E m x : ℕ) (hN : 1 ≤ N) (hx : x < 2 ^ E) :
    run prog (MonoMul.inputStore 28 [N, K, E, m] [[x]]) =
      MonoMul.outputStore0 28 [N, K, E, m] (MonoMul.meaning [N, K, E, m] [[x]] []) := by
  rw [inputStore_eq, meaning_eq, outputStore0_eq, run_prog _ (by rw [bsOf_N]; exact hN),
    rcoefs_monoX, Y_eq N K E m x hx]

/-! ### Running time -/

theorem canon_eq (N K E m : ℕ) :
    canon MonoMul 28 [N, K, E, m] = S0 (bsOf N K E m 0) := by
  rw [canon, show MonoMul.zeroInputs [N, K, E, m] = [[0]] by
    simp [Component.zeroInputs, MonoMul, pt, Size.eval], inputStore_eq]

theorem Rr_le (M sa sx K : ℕ) : Rr M sa sx K ≤ 50 * (sa + sx + K + 1) * (M + 2) := by
  obtain _ | k := K
  · simp only [Rr, Nat.zero_sub]
    split_ifs <;> nlinarith
  · simp only [Rr, Nat.add_sub_cancel]
    split_ifs <;> nlinarith

theorem Rr_ge (M sa sx K : ℕ) : M * (sa + sx + K + 1) ≤ Rr M sa sx K := by
  obtain _ | k := K
  · simp only [Rr, Nat.zero_sub]
    split_ifs <;> nlinarith
  · simp only [Rr, Nat.add_sub_cancel]
    split_ifs with h1 h2 h3 h4 h5 h6 h7 <;> subst_vars <;> nlinarith

theorem preserves_rounds (c : Fin 28) (hc : c ∈ ({3, 4, 9, 10, 27} : Finset (Fin 28))) :
    rounds.Preserves c := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB (by decide)

theorem upper_arith (N Q R Mu sa E K T Rv : ℕ) (hN : 1 ≤ N) (hQ : 1 ≤ Q) (hR1 : N ≤ R)
    (hMu : Mu + 1 ≤ 8 * R) (hRN : R ≤ 2 * (N * Q)) (hs : sa + E + K + 1 ≤ 2 * Q)
    (hRv : Rv ≤ 50 * (sa + E + K + 1) * (2 * Mu + 10 + 2))
    (hT : T ≤ 300 * (Mu + 1) * (Mu + 1) + (1 + N * (2 * (2 * Mu + 10) + 4 + Rv)) +
      28 * (2 * (Mu + 28) + 3)) :
    T ≤ 100000 * (N * Q * R + 1) := by
  have hR : 1 ≤ R := le_trans hN hR1
  have hNQ : 1 ≤ N * Q := Nat.mul_pos hN hQ
  have h1 := Nat.mul_le_mul hMu hMu
  have h2 := Nat.mul_le_mul_right R hRN
  have h3 := Nat.mul_le_mul_right (2 * Mu + 10 + 2) (Nat.mul_le_mul_left 50 hs)
  have h4 := Nat.mul_le_mul_left N (le_trans hRv h3)
  have h6 := Nat.mul_le_mul_left (N * Q) (show 2 * Mu + 10 + 2 ≤ 26 * R by omega)
  have h8 := Nat.mul_le_mul_right (2 * (2 * Mu + 10) + 4) (Nat.le_mul_of_pos_right N hQ)
  have h9 := Nat.mul_le_mul_left R hNQ
  have e : N * (2 * (2 * Mu + 10) + 4 + Rv) = N * (2 * (2 * Mu + 10) + 4) + N * Rv := by ring
  rw [e] at hT
  nlinarith

theorem prog_bounds (N K E m : ℕ) (hN : 1 ≤ N) :
    let T := exactTime prog (canon MonoMul 28 [N, K, E, m])
    let cost := N * (Nat.clog 2 m + E + K + 1) * (N * K + N + K + E + Nat.clog 2 m)
    T ≤ 100000 * (cost + 1) ∧ cost ≤ 5 * T := by
  intro T cost
  have hT : T = exactTime prog (S0 (bsOf N K E m 0)) := by simp only [T, canon_eq]
  have eN := bsOf_N N K E m 0
  have eK := bsOf_K N K E m 0
  obtain ⟨l0, l1, l2, l3, l4⟩ := bsOf_len N K E m 0
  have hc1 := clog_le_size m
  have hc2 := size_le_clog m
  have sN := size_le_self N
  have sK := size_le_self K
  have sE := size_le_self E
  have hG : ∀ c : Fin 28, c ∈ ({3, 4, 9, 10, 27} : Finset (Fin 28)) →
      N * Rr (G (bsOf N K E m 0) 0 c).length (Nat.size m) E K ≤ T := by
    intro c hc
    have := time_prog_ge (bsOf N K E m 0) (by rw [eN]; exact hN) c (preserves_rounds c hc)
    rw [l3, l4, eK, eN] at this
    rw [hT]; exact this
  have g3 := hG 3 (by decide)
  have g4 := hG 4 (by decide)
  have g9 := hG 9 (by decide)
  have g10 := hG 10 (by decide)
  have g27 := hG 27 (by decide)
  rw [show G (bsOf N K E m 0) 0 3 = (bsOf N K E m 0).a3 from rfl, l3] at g3
  rw [show G (bsOf N K E m 0) 0 4 = (bsOf N K E m 0).a4 from rfl, l4] at g4
  rw [show G (bsOf N K E m 0) 0 9 = ones (bsOf N K E m 0).K from rfl, eK,
    List.length_replicate] at g9
  rw [show G (bsOf N K E m 0) 0 10 = ones ((bsOf N K E m 0).N * (bsOf N K E m 0).K) from rfl,
    eK, eN, List.length_replicate] at g10
  rw [show G (bsOf N K E m 0) 0 27 = ones (bsOf N K E m 0).N from rfl, eN,
    List.length_replicate] at g27
  generalize bsOf N K E m 0 = Bb at *
  constructor
  · have hu := time_prog_le Bb (by rw [eN]; exact hN)
    rw [l3, l4, eK, eN] at hu
    have hMu : Mu Bb + 1 ≤ 8 * (N * K + N + K + E + Nat.clog 2 m) := by
      simp only [Mu, l0, l1, l2, l3, l4, eN, eK]
      omega
    have hRN : N * K + N + K + E + Nat.clog 2 m ≤ 2 * (N * (Nat.clog 2 m + E + K + 1)) := by
      have e : N * (Nat.clog 2 m + E + K + 1) = N * K + N + N * (Nat.clog 2 m + E) := by ring
      have : Nat.clog 2 m + E ≤ N * (Nat.clog 2 m + E) := Nat.le_mul_of_pos_left _ hN
      have : K ≤ N * K := Nat.le_mul_of_pos_left _ hN
      omega
    have := upper_arith N (Nat.clog 2 m + E + K + 1) (N * K + N + K + E + Nat.clog 2 m) (Mu Bb)
      (Nat.size m) E K T _ hN (by omega) (by omega) hMu hRN (by omega) (Rr_le _ _ _ _)
      (by rw [hT]; exact hu)
    exact this
  · have r3 := le_trans (Nat.mul_le_mul_left N (Rr_ge (Nat.size m) (Nat.size m) E K)) g3
    have r4 := le_trans (Nat.mul_le_mul_left N (Rr_ge E (Nat.size m) E K)) g4
    have r9 := le_trans (Nat.mul_le_mul_left N (Rr_ge K (Nat.size m) E K)) g9
    have r10 := le_trans (Nat.mul_le_mul_left N (Rr_ge (N * K) (Nat.size m) E K)) g10
    have r27 := le_trans (Nat.mul_le_mul_left N (Rr_ge N (Nat.size m) E K)) g27
    have hQ : Nat.clog 2 m + E + K + 1 ≤ Nat.size m + E + K + 1 := by omega
    have hsum : N * (Nat.clog 2 m + E + K + 1) * (N * K + N + K + E + Nat.clog 2 m) ≤
        N * (Nat.size m + E + K + 1) * (N * K + N + K + E + Nat.size m) :=
      Nat.mul_le_mul (Nat.mul_le_mul_left N hQ) (by omega)
    have e : N * (Nat.size m + E + K + 1) * (N * K + N + K + E + Nat.size m) =
        N * (Nat.size m * (Nat.size m + E + K + 1)) + N * (E * (Nat.size m + E + K + 1)) +
        N * (K * (Nat.size m + E + K + 1)) + N * (N * K * (Nat.size m + E + K + 1)) +
        N * (N * (Nat.size m + E + K + 1)) := by ring
    simp only [cost]
    omega

/-! ### The gated machine -/

/-- Clearing the input word. -/
def clrP : Prog 1 := .prim (.clear 0)

def e4 : Fin 1 ↪ Fin 28 := ⟨fun _ => 4, fun _ _ _ => Subsingleton.elim _ _⟩

theorem e4_0 : e4 0 = 4 := rfl

noncomputable def tm : MultiTapeTM 28 Bool (Option ((relay MonoMul prog).State ⊕ clrP.State)) :=
  MultiTapeTM.branch 0 (detP (relay MonoMul prog)) ((detP clrP).extendTapes e4)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then 2 * par ps 2 + 3 + 1
  else exactTime (relay MonoMul prog) (canon MonoMul 28 ps) + 1

theorem exactTime_clrP (s : Tape.Store 28) :
    exactTime clrP (fun j => s (e4 j)) = 2 * (s 4).length + 3 := by
  have hm : maxLen (fun j => s (e4 j)) = (s 4).length :=
    le_antisymm ((maxLen_le_iff _ _).mpr fun j => by fin_cases j; exact le_rfl)
      (length_le_maxLen (fun j => s (e4 j)) 0)
  simp [clrP, exactTime, hm, Prim.pad]

theorem exists_cons {n : ℕ} (hn : 0 < n) : ∃ u us, Component.bitsBE (Nat.size n) n = u :: us := by
  have h : 1 ≤ (Component.bitsBE (Nat.size n) n).length := by
    rw [Component.length_bitsBE]; exact Nat.size_pos.mpr hn
  match Component.bitsBE (Nat.size n) n, h with
  | u :: us, _ => exact ⟨u, us, rfl⟩

theorem hP : ∀ i ∈ P, ParamOrBlank MonoMul i.val := by
  intro i hi
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, MonoMul]

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 28 _)).Implements MonoMul steps := by
  refine implements_det tm MonoMul steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨N, K, E, m, x, rfl, rfl, hx'⟩ := admissible hx
  have hs := inputStore_eq N K E m x
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    have h0 : MonoMul.inputStore 28 [0, K, E, m] [[x]] 0 = [] := by rw [hs]; rfl
    have h4 : (MonoMul.inputStore 28 [0, K, E, m] [[x]] 4).length = E := by
      rw [hs]; simp [bsOf, Component.length_bitsBE]
    have hb : ∀ i : Fin 28, 5 ≤ i.val → MonoMul.inputStore 28 [0, K, E, m] [[x]] i = [] := by
      intro i hi
      rw [hs]
      exact List.getD_eq_default _ _ (by simp; omega)
    have hst : steps [0, K, E, m] = 2 * E + 3 + 1 := by simp [steps, par]
    rw [hst, meaning_eq, outputStore_eq]
    simp only [rcoefs, List.ofFn_zero, List.flatMap_nil]
    generalize MonoMul.inputStore 28 [0, K, E, m] [[x]] = s at h0 h4 hb
    refine ⟨place e4 s (run clrP (fun j => s (e4 j))), ?_, fun i hi => ?_⟩
    · rw [← h4, ← exactTime_clrP]
      exact detRun_branch_eq h0 (detRun_progE e4 clrP trivial rfl s)
    · by_cases hi4 : i = 4
      · subst hi4
        rw [← e4_0, place_apply_embed]
        simp [clrP, run_prim, Prim.apply, ofList, e4_0]
      · have hn : i ∉ Set.range e4 := by rintro ⟨j, rfl⟩; exact hi4 rfl
        rw [place_apply_of_not_mem _ _ _ hn]
        rcases i with ⟨i, hi28⟩
        simp only [List.length_cons, List.length_nil] at hi
        have : i ≠ 4 := fun h => hi4 (Fin.ext h)
        rw [hb ⟨i, hi28⟩ (by simp; omega)]
        exact (List.getD_eq_default _ _ (by simp; omega)).symm
  have h0 : MonoMul.inputStore 28 [N, K, E, m] [[x]] 0 ≠ [] := by
    rw [hs]; obtain ⟨u, us, hu⟩ := exists_cons hN; simp [ofList, bsOf, hu]
  refine ⟨run (relay MonoMul prog) (MonoMul.inputStore 28 [N, K, E, m] [[x]]), ?_,
    fun i hi => ?_⟩
  · rw [show steps [N, K, E, m] = exactTime (relay MonoMul prog) (canon MonoMul 28 [N, K, E, m]) + 1
      by simp [steps, par, show N ≠ 0 by omega]]
    obtain ⟨ht, hl⟩ := ObP.agree_seq obp_pAB obp_fin (Finset.empty_subset _)
      (agree_canon MonoMul hP hx)
    exact detRun_branch_ne h0 (detRun_relay' MonoMul prog wf coinFree ht hl)
  · exact run_relay_agree MonoMul (by decide) prog rfl _ _ (run_out N K E m x hN hx') i hi

/-- The cost `E + N (log m + E + K + 1)(N K + N + K + E + log m)`. -/
def cost : Size :=
  .add "E" (.mul (.mul "N" (.add (.add (.add (.clog2 "m") "E") "K") (.const 1)))
    (.add (.add (.add (.add (.mul "N" "K") "N") "K") "E") (.clog2 "m")))

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = MonoMul.params.length →
    steps ps ≤ C * (cost.eval 0 (MonoMul.env ps) + 1) ∧
      cost.eval 0 (MonoMul.env ps) ≤ C * steps ps := by
  refine ⟨1000000, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [N, K, E, m], _ =>
    have e1 : MonoMul.env [N, K, E, m] "N" = N := rfl
    have e2 : MonoMul.env [N, K, E, m] "K" = K := rfl
    have e3 : MonoMul.env [N, K, E, m] "E" = E := rfl
    have e4 : MonoMul.env [N, K, E, m] "m" = m := rfl
    simp only [cost, Size.eval, e1, e2, e3, e4]
    rcases Nat.eq_zero_or_pos N with hN | hN
    · subst hN
      have hst : steps [0, K, E, m] = 2 * E + 3 + 1 := by simp [steps, par]
      rw [hst]; simp only [Nat.zero_mul, Nat.add_zero]; constructor <;> omega
    · have hst : steps [N, K, E, m] =
          exactTime (relay MonoMul prog) (canon MonoMul 28 [N, K, E, m]) + 1 := by
        simp [steps, par, show N ≠ 0 by omega]
      rw [hst]
      have hr := relay_bounds MonoMul (p := prog) rfl (canon MonoMul 28 [N, K, E, m])
      rw [show MonoMul.outputs.length = 1 from rfl] at hr
      obtain ⟨hu, hl⟩ := prog_bounds N K E m hN
      have hE : E ≤ N * (Nat.clog 2 m + E + K + 1) * (N * K + N + K + E + Nat.clog 2 m) := by
        have h1 : E ≤ N * (Nat.clog 2 m + E + K + 1) :=
          le_trans (by omega) (Nat.le_mul_of_pos_left _ hN)
        exact le_trans h1 (Nat.le_mul_of_pos_right _ (by omega))
      constructor <;> omega

end MonoMulTM

/-- **`MonoMul` on column primitives**: `Θ(E + N (log m + E + K + 1)(N K + N + K + E + log m))`
steps. -/
noncomputable def MonoMul.tm : Impl MonoMul where
  label := "tm"
  cost := MonoMulTM.cost
  steps := MonoMulTM.steps
  size := 6 * Fintype.card (Option ((relay MonoMul MonoMulTM.prog).State ⊕
      MonoMulTM.clrP.State)) * 3 ^ 28 *
    ComponentMachine.entryBits 28 (Fintype.card (Option ((relay MonoMul MonoMulTM.prog).State ⊕
      MonoMulTM.clrP.State)))
  shaped := MonoMul.shaped
  machine := ⟨_, MonoMulTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := MonoMulTM.tight

end SigabaNeo.Circuit.RingOps
