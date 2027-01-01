import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.SampFlood

/-!
# `SampleU` on column primitives

`SampleU⟨n, N, K⟩` is `SampleFlood⟨n, N, K, K⟩` with three parameters: the output port is on tape
`3`. The machine copies `K` onto tape `3` (the fourth parameter of the flooding machine), runs the
flooding machine's phases, then moves the output word from tape `4` to tape `3`:
`Θ((n N K)²)` steps; with `n N K = 0` it halts in `O(1)` steps without drawing coins.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler

/-! ### The machine -/

/-- The three parameter words. -/
def U0 (n N K : ℕ) : Tape.Store 20 := ofList [Wb n, Wb N, Wb K]

def preU : Prog 20 :=
  .ifBlank 0 sk (.ifBlank 1 sk (.ifBlank 2 sk (.seq (.prim (.copy 3 2)) preBase)))

def finU : Prog 20 := .seq (.prim (.copy 3 4)) (.prim (.clear 4))

def postU : Prog 20 :=
  .ifBlank 0 sk (.ifBlank 1 sk (.ifBlank 2 sk (.seq (postMain innerH) finU)))

/-- The number of coins drawn. -/
noncomputable def mU (ps : List ℕ) : ℕ :=
  (run preU (U0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0)) 10).length

theorem inputStore_U (n N K : ℕ) : SampleU.inputStore 20 [n, N, K] [] = U0 n N K := by
  funext i; fin_cases i <;> rfl

@[simp] theorem U0_0 (n N K : ℕ) : U0 n N K 0 = Wb n := rfl
@[simp] theorem U0_1 (n N K : ℕ) : U0 n N K 1 = Wb N := rfl
@[simp] theorem U0_2 (n N K : ℕ) : U0 n N K 2 = Wb K := rfl

theorem run_sk_U0 (n N K : ℕ) : run sk (U0 n N K) = U0 n N K := run_skipP _ _ _ rfl
theorem time_sk_U0 (n N K : ℕ) : exactTime sk (U0 n N K) = 2 := exactTime_skipP _ _ _ rfl

theorem copy_U0 (n N K : ℕ) : run (.prim (.copy 3 2)) (U0 n N K) = T0 n N K K := by
  funext i; fin_cases i <;> rfl

theorem maxLen_U0 (n N K : ℕ) : maxLen (U0 n N K) ≤ Lp n N K K := by
  apply maxLen_ofList_le; simp [length_Wb, Lp]; omega

theorem preU_zero {n N K : ℕ} (h : n = 0 ∨ N = 0 ∨ K = 0) :
    run preU (U0 n N K) = U0 n N K ∧ exactTime preU (U0 n N K) ≤ 5 := by
  rcases h with rfl | rfl | rfl
  · simp [preU, run_ifBlank, exactTime_ifBlank, run_sk_U0, time_sk_U0]
  · by_cases hn : n = 0
    · subst hn; simp [preU, run_ifBlank, exactTime_ifBlank, run_sk_U0, time_sk_U0]
    · simp [preU, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, run_sk_U0, time_sk_U0]
  · by_cases hn : n = 0
    · subst hn; simp [preU, run_ifBlank, exactTime_ifBlank, run_sk_U0, time_sk_U0]
    · by_cases hN : N = 0
      · subst hN; simp [preU, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, run_sk_U0, time_sk_U0]
      · simp [preU, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN, run_sk_U0, time_sk_U0]

theorem preU_main {n N K : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) :
    run preU (U0 n N K) = SpH n N K K K [] ∧
      exactTime preU (U0 n N K) ≤ 3 + (2 * Lp n N K K + 3) + exactTime preBase (T0 n N K K) := by
  simp only [preU, run_ifBlank, exactTime_ifBlank, U0_0, U0_1, U0_2, Wb_eq_nil, hn, hN, hK,
    if_false, run_seq, exactTime_seq, copy_U0, run_preBase]
  refine ⟨?_, ?_⟩
  · have := run_sk_Sp n N K K
    rwa [sk, run_skipP _ _ _ rfl] at this
  · have := maxLen_U0 n N K
    simp only [exactTime_prim, Prim.pad]
    omega

theorem postU_zero {n N K : ℕ} (h : n = 0 ∨ N = 0 ∨ K = 0) :
    run postU (U0 n N K) = U0 n N K ∧ exactTime postU (U0 n N K) ≤ 5 := by
  rcases h with rfl | rfl | rfl
  · simp [postU, run_ifBlank, exactTime_ifBlank, run_sk_U0, time_sk_U0]
  · by_cases hn : n = 0
    · subst hn; simp [postU, run_ifBlank, exactTime_ifBlank, run_sk_U0, time_sk_U0]
    · simp [postU, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, run_sk_U0, time_sk_U0]
  · by_cases hn : n = 0
    · subst hn; simp [postU, run_ifBlank, exactTime_ifBlank, run_sk_U0, time_sk_U0]
    · by_cases hN : N = 0
      · subst hN; simp [postU, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, run_sk_U0, time_sk_U0]
      · simp [postU, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN, run_sk_U0, time_sk_U0]

theorem length_outs (K Y : ℕ) (l : List Bool) (f : List Bool → ℕ) (j : ℕ) :
    (outs K Y l f j).length = j * K := by
  induction j with
  | zero => simp [outs]
  | succ j ih =>
    rw [outs, List.range_succ, List.flatMap_append, List.length_append, ← outs, ih]
    simp [Circuit.Component.bitsBE]; ring

theorem run_finU (n N K : ℕ) (w : List Bool) :
    run finU (ofList [Wb n, Wb N, Wb K, Wb K, w]) = ofList [Wb n, Wb N, Wb K, w] := by
  funext i; fin_cases i <;> rfl

theorem time_finU (n N K : ℕ) (w : List Bool) (L : ℕ) (hL : Lp n N K K ≤ L) (hw : w.length ≤ L) :
    exactTime finU (ofList [Wb n, Wb N, Wb K, Wb K, w]) ≤ 4 * L + 6 := by
  have h1 : maxLen (ofList [Wb n, Wb N, Wb K, Wb K, w] : Tape.Store 20) ≤ L := by
    apply maxLen_ofList_le; simp only [List.mem_cons, List.not_mem_nil]
    rintro x (rfl | rfl | rfl | rfl | rfl | h) <;> simp_all [length_Wb, Lp] <;> omega
  have h2 : maxLen (run (.prim (.copy 3 4)) (ofList [Wb n, Wb N, Wb K, Wb K, w]) : Tape.Store 20) ≤ L := by
    rw [maxLen_le_iff]; intro i
    rw [maxLen_le_iff] at h1
    rw [run_copy]
    by_cases hi : i = 3
    · subst hi; simpa using h1 4
    · rw [Function.update_of_ne hi]; exact h1 i
  simp only [finU, exactTime_seq, exactTime_prim, Prim.pad]
  omega

theorem postU_main {n N K : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool)
    (hl : l.length = n * N * K) :
    run postU (Function.update (SpH n N K K K []) 11 l) =
        ofList [Wb n, Wb N, Wb K, outs K K l (fun c => bitsVal c % (2 ^ K - 1)) (n * N)] ∧
      exactTime postU (Function.update (SpH n N K K K []) 11 l) ≤
        3 + exactTime (postMain innerH) (Function.update (SpH n N K K K []) 11 l) +
          (4 * Lp n N K K + 6) ∧
      exactTime (postMain innerH) (Function.update (SpH n N K K K []) 11 l) ≤
        exactTime postU (Function.update (SpH n N K K K []) 11 l) := by
  have hs := innerSpec_H (X := K) (Nat.one_le_iff_ne_zero.mpr hK) []
  have e0 : Function.update (SpH n N K K K []) 11 l 0 = Wb n := rfl
  have e1 : Function.update (SpH n N K K K []) 11 l 1 = Wb N := rfl
  have e2 : Function.update (SpH n N K K K []) 11 l 2 = Wb K := rfl
  simp only [postU, run_ifBlank, exactTime_ifBlank, e0, e1, e2, Wb_eq_nil, hn, hN, hK, if_false,
    run_seq, exactTime_seq]
  rw [run_postMain hs hl, run_finU]
  have := time_finU n N K (outs K K l (fun c => bitsVal c % (2 ^ K - 1)) (n * N)) (Lp n N K K)
    le_rfl (by rw [length_outs]; simp only [Lp]; rw [Nat.mul_comm (n * N) K] at *; nlinarith)
  refine ⟨rfl, by omega, by omega⟩

/-! ### Correctness -/

theorem cut3_outputStore (n N K : ℕ) (y : List ℕ) (a b c : List Bool) :
    ComponentMachines.cut 3 (SampleU.outputStore 20 [n, N, K] [y]) =
      ComponentMachines.cut 3 (ofList [a, b, c, y.flatMap (Component.bitsBE K)] : Tape.Store 20) := by
  funext i
  simp only [ComponentMachines.cut]
  split_ifs with h
  · have : ∀ j : ℕ, 3 ≤ j → ([[], [], [], y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] =
        ([a, b, c, y.flatMap (Component.bitsBE K)] : List (List Bool)).getD j [] := by
      intro j hj
      match j, hj with
      | 3, _ => rfl
      | j + 4, _ => simp
    rw [ofList_apply, ← this _ h]
    rfl
  · rfl

theorem wf_preU : preU.WF := by
  have := wf_preBase
  simp [preU, sk, skipP, Prog.WF, Prog.Preserves, Prim.writes, this]

theorem coinFree_preU : preU.CoinFree := by
  have h1 : preBase.coinFreeB = true := coinFree_preBase
  simp [Prog.CoinFree, preU, sk, skipP, Prog.coinFreeB, h1]

theorem postU_props : postU.WF ∧ postU.CoinFree ∧ postU.Obl := by
  have hs := innerSpec_H (X := 0) (le_refl 1) []
  have hw := wf_postMain hs
  have hc : (postMain innerH).coinFreeB = true := coinFree_postMain hs
  have ho := obl_postMain hs
  refine ⟨?_, ?_, ?_⟩
  · simp [postU, sk, skipP, finU, Prog.WF, Prog.Preserves, Prim.writes, hw]
  · simp [Prog.CoinFree, postU, sk, skipP, finU, Prog.coinFreeB, hc]
  · unfold postU sk skipP finU
    repeat' first
      | exact ho
      | exact Obl.prim _
      | apply Obl.seq
      | apply Obl.loop
      | apply Obl.ifBlank

theorem ps3 {ps : List ℕ} (h : ps.length = 3) : ps = [ps.getD 0 0, ps.getD 1 0, ps.getD 2 0] := by
  match ps, h with
  | [a, b, c], _ => rfl

theorem implements_U :
    (toComponent (sampMachine preU 11 10 postU)).Implements SampleU (sampSteps SampleU preU 11 postU mU) := by
  obtain ⟨pwf, pcf, pobl⟩ := postU_props
  refine implements_samp SampleU rfl preU postU (by decide) wf_preU coinFree_preU pwf pcf mU
    ?_ ?_ ?_ ?_ ?_
  · intro ps hps
    rw [ps3 hps]
    simp only [mU, List.getD_cons_zero, List.getD_cons_succ]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0
    by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
    · rw [(preU_zero hz).1]; simp [U0]
    · push Not at hz
      rw [(preU_main hz.1 hz.2.1 hz.2.2).1]
      simp only [SpH, Sp, Function.update_apply]
      simp
      exact le_of_eq rfl
  · intro ps hps
    rw [ps3 hps, inputStore_U]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0
    by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
    · rw [(preU_zero hz).1]; rfl
    · push Not at hz
      rw [(preU_main hz.1 hz.2.1 hz.2.2).1]; rfl
  · intro ps hps
    rw [ps3 hps, inputStore_U]
    rfl
  · intro ps hps l hl
    rw [ps3 hps, inputStore_U] at *
    exact pobl.exactTime_eq (fun i => by
      by_cases hi : i = 11
      · subst hi; simp [hl]
      · simp [hi])
  · intro ps hps l l' hl hl'
    rw [ps3 hps, inputStore_U] at *
    simp only [List.length_cons, List.length_nil] at *
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0
    simp only [mU, List.getD_cons_zero, List.getD_cons_succ] at hl
    show ComponentMachines.cut 3 _ = ComponentMachines.cut 3 _
    rw [show SampleU.meaning [n, N, K] [] (l ++ l') = [sampleCoefs N K n K (uCoef K) (l ++ l')]
      from rfl, cut3_outputStore n N K _ (Wb n) (Wb N) (Wb K)]
    by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
    · have h1 := (preU_zero hz).1
      rw [h1] at hl ⊢
      have hl0 : l = [] := by simpa [U0] using hl
      subst hl0
      rw [show Function.update (U0 n N K) 11 [] = U0 n N K by
        funext i; by_cases hi : i = 11
        · subst hi; rfl
        · simp [hi], (postU_zero hz).1]
      have : (sampleCoefs N K n K (uCoef K) ([] ++ l')).flatMap (Component.bitsBE K) = [] := by
        apply sampleCoefs_nil
        rcases hz with h | h | h
        · left; simp [h]
        · left; simp [h]
        · right; exact h
      show _ = ComponentMachines.cut 3 (ofList [Wb n, Wb N, Wb K,
        (sampleCoefs N K n K (uCoef K) ([] ++ l')).flatMap (Component.bitsBE K)])
      rw [this]
      funext i; simp only [ComponentMachines.cut]; split_ifs with h
      · simp only [U0, ofList_apply]
        match i, h with
        | ⟨3, _⟩, _ => rfl
        | ⟨j + 4, _⟩, _ => simp
      · rfl
    · push Not at hz
      obtain ⟨hn, hN, hK⟩ := hz
      have h1 := (preU_main hn hN hK).1
      rw [h1] at hl ⊢
      have hl2 : l.length = n * N * K := by simpa [SpH, Sp] using hl
      rw [(postU_main hn hN hK l hl2).1]
      show _ = ComponentMachines.cut 3 (ofList [Wb n, Wb N, Wb K,
        (sampleCoefs N K n K (uCoef K) (l ++ l')).flatMap (Component.bitsBE K)])
      rw [← outs_eq_sampleCoefs n N K K (uCoef K) _ l l' hl2
        (fun c hc => flood_value K K c hK hc)]

/-! ### Running time -/

/-- The cost `(n N (K + K))²`. -/
def uCost : Size := .mul (.mul (.mul "n" "N") (.add "K" "K")) (.mul (.mul "n" "N") (.add "K" "K"))

theorem tight_U : ∃ C, 0 < C ∧ ∀ ps, ps.length = SampleU.params.length →
    sampSteps SampleU preU 11 postU mU ps ≤ C * (uCost.eval 0 (SampleU.env ps) + 1) ∧
      uCost.eval 0 (SampleU.env ps) ≤ C * sampSteps SampleU preU 11 postU mU ps := by
  refine ⟨60000 + 200 * 9, by omega, fun ps hps => ?_⟩
  match ps, hps with
  | [n, N, K], _ =>
  have ec : uCost.eval 0 (SampleU.env [n, N, K]) = n * N * (K + K) * (n * N * (K + K)) := rfl
  rw [ec]
  simp only [sampSteps, mU, inputStore_U, List.getD_cons_zero, List.getD_cons_succ]
  by_cases hz : n = 0 ∨ N = 0 ∨ K = 0
  · obtain ⟨h1, h2⟩ := preU_zero hz
    rw [h1]
    have hlen : (U0 n N K 10).length = 0 := rfl
    have e : Function.update (U0 n N K) 11 (List.replicate 0 false) = U0 n N K := by
      funext i; by_cases hi : i = 11
      · subst hi; rfl
      · simp [hi]
    rw [hlen, e]
    have h3 := (postU_zero hz).2
    have hc : n * N * (K + K) = 0 := by
      rcases hz with h | h | h <;> simp [h]
    rw [hc]
    constructor
    · omega
    · simp
  push Not at hz
  obtain ⟨hn, hN, hK⟩ := hz
  obtain ⟨h1, h2⟩ := preU_main hn hN hK
  rw [h1]
  have hlen : (SpH n N K K K [] 10).length = n * N * K := by simp [SpH, Sp]
  rw [hlen]
  have hl : (List.replicate (n * N * K) false).length = n * N * K := by simp
  obtain ⟨_, t3, t4⟩ := postU_main hn hN hK _ hl
  have hs := innerSpec_H (X := K) (Nat.one_le_iff_ne_zero.mpr hK) []
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  have hnN : 1 ≤ n * N := Nat.mul_le_mul hn1 hN1
  have hnNW : n * N ≤ n * N * (K + K) := Nat.le_mul_of_pos_right _ (by omega)
  have hnW : n ≤ n * N * (K + K) := (Nat.le_mul_of_pos_right _ hN1).trans hnNW
  have hNW : N ≤ n * N * (K + K) := (Nat.le_mul_of_pos_left _ hn1).trans hnNW
  have hKW : n * N * K ≤ n * N * (K + K) := Nat.mul_le_mul_left _ (by omega)
  have hKW' : K ≤ n * N * (K + K) := (Nat.le_mul_of_pos_left _ hnN).trans hKW
  have sn := size_le_self n; have sN := size_le_self N; have sK := size_le_self K
  have hL : Lp n N K K ≤ 12 * (n * N * (K + K)) := by simp only [Lp]; omega
  obtain ⟨t1, t2⟩ := time_postMain hs hl (L := 13 * (n * N * (K + K)) + 1) (by omega)
    (by omega) (by simp)
  have hp1 := time_preBase (n := n) (N := N) (K := K) (X := K)
  have hmul : n * N * (K + K + 1) = n * N * (K + K) + n * N := by ring
  generalize exactTime preU (U0 n N K) = P at h2 ⊢
  generalize exactTime preBase (T0 n N K K) = A at hp1 h2
  generalize exactTime postU _ = Q at t3 t4 ⊢
  generalize exactTime (postMain innerH) _ = B at t1 t2 t3 t4
  generalize Lp n N K K = L at hp1 hL h2 t3
  have hE : 6 * L + 9 ≤ 9 * (L + 1) * (L + 1) := by nlinarith
  have := arith_main A (6 * L + 9) B L _ (n * N * (K + K + 1)) (n * N * K) _ 9 hp1 hE t1 hL
    (by omega) hKW (hnN.trans hnNW) rfl
  constructor
  · omega
  · have : B ≤ (60000 + 200 * 9) * Q := by nlinarith
    omega

/-- **`SampleU`**: the flooding machine with `B = K`, `Θ((n N K)²)` steps. -/
noncomputable def SampleU.tm : Impl SampleU where
  label := "tm"
  cost := uCost
  steps := sampSteps SampleU preU 11 postU mU
  size := (toComponent (sampMachine preU 11 10 postU)).descLen
  shaped := SampleU.shaped
  machine := ⟨_, implements_U, by decide, le_rfl⟩
  tight := tight_U

end SigabaNeo.Circuit.RingOps
