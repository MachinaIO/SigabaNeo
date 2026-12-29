import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Impl.RingInBoxTime
import PE.ExpLUT.Impl.Ring.Gate

/-!
# `InBox` on column primitives

`InBox⟨n, N, K, B, C⟩` tests every one of the `n N` coefficients of `K` bits against the small key
box `|c| ≤ 2^{B−1} − 1 − 2^C` (`inBoxCoef`). The machine first reads the parameter tapes `n` and
`N`: if one of them is blank (`n N = 0`) it writes the bit `1` on the blank output tape alone, a
constant number of steps. Otherwise it runs the program `prog` (`PE.ExpLUT.Impl.RingInBoxProg`)
and `relay` moves the bit to the output tape.

The program sweeps its words, of total length `Θ(n N K + n N + B + C)` (plus the parameter words),
in each of the `Θ(K + B + C + 1)` primitives of each of the `n N` rounds, so it takes
`Θ(n N (K + B + C + 1)(n N K + n N + B + C))` steps.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.ExpLUTRing
open SigabaNeo.ComponentMachines.ExpLUTBox SigabaNeo.ComponentMachines.ExpLUTWords Cslib Turing

namespace InBoxTM

/-! ### Inputs and outputs -/

/-- The binary word of a parameter. -/
abbrev Wb (x : ℕ) : List Bool := Component.bitsBE (Nat.size x) x

/-- The words of a call. -/
def bsOf (n N K B C : ℕ) (v : List ℕ) : Bs :=
  ⟨Wb n, Wb N, Wb K, Wb B, Wb C, v.flatMap (Component.bitsBE K)⟩

section
variable (n N K B C : ℕ) (v : List ℕ)
theorem bsOf_n : (bsOf n N K B C v).n = n := bitsVal_bitsBE_size n
theorem bsOf_N : (bsOf n N K B C v).N = N := bitsVal_bitsBE_size N
theorem bsOf_K : (bsOf n N K B C v).K = K := bitsVal_bitsBE_size K
theorem bsOf_B : (bsOf n N K B C v).bB = B := bitsVal_bitsBE_size B
theorem bsOf_C : (bsOf n N K B C v).bC = C := bitsVal_bitsBE_size C
theorem bsOf_a5 : (bsOf n N K B C v).a5 = v.flatMap (Component.bitsBE K) := rfl
theorem bsOf_len : (bsOf n N K B C v).a0.length = Nat.size n ∧
    (bsOf n N K B C v).a1.length = Nat.size N ∧ (bsOf n N K B C v).a2.length = Nat.size K ∧
    (bsOf n N K B C v).a3.length = Nat.size B ∧ (bsOf n N K B C v).a4.length = Nat.size C := by
  simp [bsOf, Component.length_bitsBE]
end

theorem sz_le (n : ℕ) : Nat.size n ≤ n := Nat.size_le.mpr Nat.lt_two_pow_self

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : InBox.Admissible ps xs) :
    ∃ n N K B C v, ps = [n, N, K, B, C] ∧ xs = [v] ∧ v.length = n * N ∧ ∀ x ∈ v, x < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [n, N, K, B, C], [v], _, _ =>
    simp only [InBox, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, Size.eval] at hsh
    obtain ⟨hv, hv'⟩ := hsh
    exact ⟨n, N, K, B, C, v, rfl, rfl, by simpa [Component.env, List.lookup] using hv,
      by simpa [Component.env, List.lookup] using hv'⟩

theorem inputStore_eq (n N K B C : ℕ) (v : List ℕ) :
    InBox.inputStore 22 [n, N, K, B, C] [v] = S0 (bsOf n N K B C v) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, InBox, pt, Size.eval, Component.env, List.lookup, bsOf]

theorem meaning_eq (n N K B C : ℕ) (v : List ℕ) (hv : v.length = n * N) :
    InBox.meaning [n, N, K, B, C] [v] [] =
      [[(v.all fun c => inBoxCoef K B C (c : ZMod (modQ K))).toNat]] := by
  have e : fit (n * N) v = v := by simp [fit, ← hv]
  show [[(((fit (n * N) v).all fun c => inBoxCoef K B C (c : ZMod (modQ K)))).toNat]] = _
  rw [e]

theorem outputStore0_eq (n N K B C : ℕ) (b : Bool) :
    InBox.outputStore0 22 [n, N, K, B, C] [[b.toNat]] = ofList [[b]] := by
  funext i
  cases b <;> fin_cases i <;> simp [Component.outputStore0, Component.words, InBox, pt, Size.eval, Component.bitsBE]

theorem outputStore_eq (n N K B C : ℕ) (b : Bool) :
    InBox.outputStore 22 [n, N, K, B, C] [[b.toNat]] = ofList [[], [], [], [], [], [b]] := by
  funext i
  cases b <;> fin_cases i <;> simp [Component.outputStore, Component.words, InBox, pt, Size.eval, Component.bitsBE]

theorem run_out (n N K B C : ℕ) (v : List ℕ) (hv : v.length = n * N)
    (hv' : ∀ x ∈ v, x < 2 ^ K) :
    run prog (InBox.inputStore 22 [n, N, K, B, C] [v]) =
      InBox.outputStore0 22 [n, N, K, B, C] (InBox.meaning [n, N, K, B, C] [v] []) := by
  rw [inputStore_eq, meaning_eq n N K B C v hv, outputStore0_eq,
    run_prog (bsOf n N K B C v) v (by rw [bsOf_a5, bsOf_K])
      (by rw [bsOf_n, bsOf_N, hv])]
  have key : v.all (okF (bsOf n N K B C v)) = v.all fun c => inBoxCoef K B C (c : ZMod (modQ K)) := by
    rw [Bool.eq_iff_iff]
    simp only [List.all_eq_true]
    refine forall₂_congr fun x hx => ?_
    rw [okF, bsOf_K, bsOf_B, bsOf_C, inBoxCoef_eq' K B C x (hv' x hx)]
  rw [key]

/-! ### Running time -/

theorem canon_eq (n N K B C : ℕ) :
    canon InBox 22 [n, N, K, B, C] = S0 (bsOf n N K B C (List.replicate (n * N) 0)) := by
  rw [canon, show InBox.zeroInputs [n, N, K, B, C] = [List.replicate (n * N) 0] by
    simp [Component.zeroInputs, InBox, pt, Component.env, Size.eval, List.lookup], inputStore_eq]

theorem Rb_le (M K B C : ℕ) : Rb M K B C ≤ 40 * (K + B + C + 1) * (M + 2) := by
  simp only [Rb, loopC]
  split_ifs <;> nlinarith

theorem upper_arith (P Q R M T Rv : ℕ) (hP : 1 ≤ P) (hR1 : 1 ≤ R) (hM : M + 2 ≤ 9 * R)
    (hR : R ≤ P * Q) (hRv : Rv ≤ 40 * Q * (M + 2))
    (hT : T ≤ 220 * (M + 1) * (M + 1) + 100 * (M + 2) * (M + 2) + 12 * M + 30 +
      ((2 * M + 3) + (1 + P * (2 * M + 4 + Rv))) + 22 * (2 * (M + 22) + 3)) :
    T ≤ 100000 * (P * Q * R + 1) := by
  have h1 : (M + 2) * (M + 2) ≤ 81 * (R * R) := by nlinarith
  have h2 : R * R ≤ P * Q * R := by nlinarith
  have h3 : P * Rv ≤ 40 * (P * Q) * (M + 2) := by
    have := Nat.mul_le_mul_left P hRv; nlinarith
  have h4 : P * Q * (M + 2) ≤ 9 * (P * Q * R) := by nlinarith
  have h5 : P * (2 * M + 4) ≤ 2 * (P * Q * (M + 2)) := by
    have hQ : 1 ≤ Q := by
      rcases Nat.eq_zero_or_pos Q with h | h
      · subst h; simp at hR; omega
      · exact h
    have e : P * (2 * M + 4) = 2 * (P * (M + 2)) := by ring
    have : P * (M + 2) ≤ P * Q * (M + 2) :=
      Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_right P hQ)
    omega
  have h6 : R ≤ P * Q * R := by nlinarith
  nlinarith

theorem prog_bounds (n N K B C : ℕ) (hn : 1 ≤ n) (hN : 1 ≤ N) :
    let T := exactTime prog (canon InBox 22 [n, N, K, B, C])
    let cost := n * N * (K + (B + C) + 1) * (n * N * K + n * N + (B + C))
    T ≤ 100000 * (cost + 1) ∧ cost ≤ 4 * T := by
  intro T cost
  have hnN : 1 ≤ n * N := Nat.mul_pos hn hN
  have hl : ((List.replicate (n * N) 0).flatMap (Component.bitsBE K)).length = n * N * K := by
    simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  have hT : T = exactTime prog (S0 (bsOf n N K B C (List.replicate (n * N) 0))) := by
    simp only [T, canon_eq]
  have en := bsOf_n n N K B C (List.replicate (n * N) 0)
  have eN := bsOf_N n N K B C (List.replicate (n * N) 0)
  have eK := bsOf_K n N K B C (List.replicate (n * N) 0)
  have eB := bsOf_B n N K B C (List.replicate (n * N) 0)
  have eC := bsOf_C n N K B C (List.replicate (n * N) 0)
  have ha5 : (bsOf n N K B C (List.replicate (n * N) 0)).a5.length = n * N * K := by
    rw [bsOf_a5]; exact hl
  obtain ⟨l0, l1, l2, l3, l4⟩ := bsOf_len n N K B C (List.replicate (n * N) 0)
  generalize bsOf n N K B C (List.replicate (n * N) 0) = Bb at *
  constructor
  · have hu := time_prog_le Bb
    rw [en, eN, eK, eB, eC, if_neg (by omega)] at hu
    have hMu : Mu Bb ≤ (n + N + K + B + C) + n * N * K + n + N + n * N + K + B + C + 2 := by
      have h0 := sz_le n; have h1 := sz_le N; have h2 := sz_le K; have h3 := sz_le B
      have h4 := sz_le C
      simp only [Mu, en, eN, eK, eB, eC, ha5, l0, l1, l2, l3, l4]
      omega
    have hnle : n ≤ n * N := Nat.le_mul_of_pos_right n hN
    have hNle : N ≤ n * N := Nat.le_mul_of_pos_left N hn
    have hKle : K ≤ n * N * K := Nat.le_mul_of_pos_left K hnN
    have hR : n * N * K + n * N + (B + C) ≤ n * N * (K + (B + C) + 1) := by
      have : n * N * (K + (B + C) + 1) = n * N * K + n * N * (B + C) + n * N := by ring
      have : B + C ≤ n * N * (B + C) := Nat.le_mul_of_pos_left _ hnN
      omega
    have := upper_arith (n * N) (K + (B + C) + 1) (n * N * K + n * N + (B + C)) (Mu Bb) T
      (Rb (Mu Bb) K B C) hnN (by omega) (by omega) hR
      ((Rb_le _ K B C).trans (by rw [show K + B + C + 1 = K + (B + C) + 1 by ring]))
      (by rw [hT]; exact hu)
    exact this
  · have hl := time_prog_ge Bb (by rw [en, eN, eK]; exact ha5)
    rw [en, eN, eK, eB, eC] at hl
    rw [hT]
    have e : n * N * (K + (B + C) + 1) * (n * N * K + n * N + (B + C)) =
      n * N * (K + B + C + 1) * (n * N * K + n * N + B + C) := by ring
    simp only [cost, e]
    exact hl

/-! ### The gated machine -/

/-- The bit `b` on the blank tape. -/
def bitP (b : Bool) : Prog 1 := .prim (.cons 0 b)

def e5 : Fin 1 ↪ Fin 22 := ⟨fun _ => 5, fun _ _ _ => Subsingleton.elim _ _⟩

theorem e5_0 : e5 0 = 5 := rfl

noncomputable def tm1 : MultiTapeTM 22 Bool (Option ((relay InBox prog).State ⊕ (bitP true).State)) :=
  MultiTapeTM.branch 1 (detP (relay InBox prog)) ((detP (bitP true)).extendTapes e5)

noncomputable def tm : MultiTapeTM 22 Bool
    (Option (Option ((relay InBox prog).State ⊕ (bitP true).State) ⊕ (bitP true).State)) :=
  MultiTapeTM.branch 0 tm1 ((detP (bitP true)).extendTapes e5)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then 5 + 1 else if par ps 1 = 0 then 5 + 1 + 1
  else exactTime (relay InBox prog) (canon InBox 22 ps) + 1 + 1

theorem exactTime_bitP (b : Bool) (s : Tape.Store 22) (h : s 5 = []) :
    exactTime (bitP b) (fun j => s (e5 j)) = 5 := by
  have hm : maxLen (fun j => s (e5 j)) = 0 :=
    Nat.le_zero.mp ((maxLen_le_iff _ _).mpr fun j => by show (s 5).length ≤ 0; simp [h])
  simp [bitP, exactTime, hm, Prim.pad]

theorem exists_cons {n : ℕ} (hn : 0 < n) : ∃ u us, Component.bitsBE (Nat.size n) n = u :: us := by
  have h : 1 ≤ (Component.bitsBE (Nat.size n) n).length := by
    rw [Component.length_bitsBE]; exact Nat.size_pos.mpr hn
  match Component.bitsBE (Nat.size n) n, h with
  | u :: us, _ => exact ⟨u, us, rfl⟩

theorem hP : ∀ i ∈ P, ParamOrBlank InBox i.val := by
  intro i hi
  simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, InBox]

theorem implements : (toComponent (MultiTapePTM.ofDeterministic tm : PM 22 _)).Implements InBox steps := by
  refine implements_det tm InBox steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨n, N, K, B, C, v, rfl, rfl, hv, hv'⟩ := admissible hx
  have hs := inputStore_eq n N K B C v
  have hzero : n * N = 0 → ∀ i : Fin 22, [n, N, K, B, C].length ≤ i.val →
      place e5 (InBox.inputStore 22 [n, N, K, B, C] [v])
        (run (bitP true) (fun j => InBox.inputStore 22 [n, N, K, B, C] [v] (e5 j))) i =
      InBox.outputStore 22 [n, N, K, B, C] (InBox.meaning [n, N, K, B, C] [v] []) i := by
    intro h0 i hi
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [hv, h0])
    subst hv0
    rw [meaning_eq n N K B C [] hv, List.all_nil, outputStore_eq]
    by_cases hi5 : i = 5
    · subst hi5
      rw [← e5_0, place_apply_embed]
      simp [bitP, run_prim, Prim.apply, ofList, e5_0, hs, bsOf]
    · have hn : i ∉ Set.range e5 := by rintro ⟨j, rfl⟩; exact hi5 rfl
      rw [place_apply_of_not_mem _ _ _ hn, hs]
      rcases i with ⟨i, hi22⟩
      simp only [List.length_cons, List.length_nil] at hi
      have : i ≠ 5 := fun h => hi5 (Fin.ext h)
      interval_cases i <;> simp_all [ofList]
  have h5 : n * N = 0 → InBox.inputStore 22 [n, N, K, B, C] [v] 5 = [] := by
    intro h0
    have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by rw [hv, h0])
    rw [hs, hv0]; rfl
  rcases Nat.eq_zero_or_pos n with hn | hn
  · have h0 : InBox.inputStore 22 [n, N, K, B, C] [v] 0 = [] := by rw [hs]; subst hn; rfl
    refine ⟨_, ?_, hzero (by simp [hn])⟩
    rw [show steps [n, N, K, B, C] = 5 + 1 by simp [steps, par, hn],
      ← exactTime_bitP true _ (h5 (by simp [hn]))]
    exact detRun_branch_eq h0 (detRun_progE e5 (bitP true) trivial rfl _)
  have h0 : InBox.inputStore 22 [n, N, K, B, C] [v] 0 ≠ [] := by
    rw [hs]; obtain ⟨u, us, hu⟩ := exists_cons hn; simp [ofList, bsOf, hu]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have h1 : InBox.inputStore 22 [n, N, K, B, C] [v] 1 = [] := by rw [hs]; subst hN; rfl
    refine ⟨_, ?_, hzero (by simp [hN])⟩
    rw [show steps [n, N, K, B, C] = 5 + 1 + 1 by simp [steps, par, hN, show n ≠ 0 by omega],
      ← exactTime_bitP true _ (h5 (by simp [hN]))]
    exact detRun_branch_ne h0 (detRun_branch_eq h1 (detRun_progE e5 (bitP true) trivial rfl _))
  have h1 : InBox.inputStore 22 [n, N, K, B, C] [v] 1 ≠ [] := by
    rw [hs]; obtain ⟨u, us, hu⟩ := exists_cons hN; simp [ofList, bsOf, hu]
  refine ⟨run (relay InBox prog) (InBox.inputStore 22 [n, N, K, B, C] [v]), ?_, fun i hi => ?_⟩
  · rw [show steps [n, N, K, B, C] =
        exactTime (relay InBox prog) (canon InBox 22 [n, N, K, B, C]) + 1 + 1 by
      simp [steps, par, show n ≠ 0 by omega, show N ≠ 0 by omega]]
    obtain ⟨ht, hl⟩ := ObP.agree_seq obp_pAB obp_finC (Finset.empty_subset _)
      (agree_canon InBox hP hx)
    exact detRun_branch_ne h0 (detRun_branch_ne h1 (detRun_relay' InBox prog wf coinFree ht hl))
  · exact run_relay_agree InBox (by decide) prog rfl _ _ (run_out n N K B C v hv hv') i hi

/-- The cost `n N (K + B + C + 1)(n N K + n N + B + C)`. -/
def cost : Size :=
  .mul (.mul (.mul "n" "N") (.add (.add "K" (.add "B" "C")) (.const 1)))
    (.add (.add (.mul (.mul "n" "N") "K") (.mul "n" "N")) (.add "B" "C"))

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = InBox.params.length →
    steps ps ≤ C * (cost.eval 0 (InBox.env ps) + 1) ∧ cost.eval 0 (InBox.env ps) ≤ C * steps ps := by
  refine tight_split InBox _ steps (fun ps => par ps 0 * par ps 1 = 0) 7 (fun ps hps h0 => ?_)
    ⟨700000, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [n, N, K, B, C], _ =>
      have e1 : InBox.env [n, N, K, B, C] "n" = n := rfl
      have e2 : InBox.env [n, N, K, B, C] "N" = N := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [cost, Size.eval, e1, e2, h0, Nat.zero_mul, and_true]
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ]
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> simp [h] <;> split_ifs <;> omega
  · match ps, hps with
    | [n, N, K, B, C], _ =>
      have e1 : InBox.env [n, N, K, B, C] "n" = n := rfl
      have e2 : InBox.env [n, N, K, B, C] "N" = N := rfl
      have e3 : InBox.env [n, N, K, B, C] "K" = K := rfl
      have e4 : InBox.env [n, N, K, B, C] "B" = B := rfl
      have e5 : InBox.env [n, N, K, B, C] "C" = C := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      have hn : 0 < n := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hN : 0 < N := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hst : steps [n, N, K, B, C] =
          exactTime (relay InBox prog) (canon InBox 22 [n, N, K, B, C]) + 1 + 1 := by
        simp [steps, par, show n ≠ 0 by omega, show N ≠ 0 by omega]
      simp only [cost, Size.eval, e1, e2, e3, e4, e5, hst]
      have hr := relay_bounds InBox (p := prog) rfl (canon InBox 22 [n, N, K, B, C])
      rw [show InBox.outputs.length = 1 from rfl] at hr
      obtain ⟨hu, hl⟩ := prog_bounds n N K B C hn hN
      constructor <;> omega

end InBoxTM

/-- **`InBox` on column primitives**: `Θ(n N (K + B + C + 1)(n N K + n N + B + C))` steps, at most
`7` when `n N = 0`. -/
noncomputable def InBox.tm : Impl InBox where
  label := "tm"
  cost := InBoxTM.cost
  steps := InBoxTM.steps
  size := 6 * Fintype.card (Option (Option ((relay InBox InBoxTM.prog).State ⊕
      (InBoxTM.bitP true).State) ⊕ (InBoxTM.bitP true).State)) * 3 ^ 22 *
    ComponentMachine.entryBits 22 (Fintype.card (Option (Option ((relay InBox InBoxTM.prog).State ⊕
      (InBoxTM.bitP true).State) ⊕ (InBoxTM.bitP true).State)))
  shaped := InBox.shaped
  machine := ⟨_, InBoxTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := InBoxTM.tight

end AdvancedCryptography.ExpLUT.Arch
