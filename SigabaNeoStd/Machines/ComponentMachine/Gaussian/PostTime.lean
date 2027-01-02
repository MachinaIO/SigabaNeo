import SigabaNeoStd.Machines.ComponentMachine.Gaussian.Post

/-!
# The time of the coefficient loop of the Gaussian sampler machine

* `time_postMainG`: between `(n N (Y + K))²` and `200 (n N (Y + K + 1) + 1) (L + 1)` steps for
  `Y = tapeBits X` and a bound `L` on the word lengths.
* `postK0G`: with words of no bits the machine sweeps once per coin; `postK0G_spec`.
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

variable {n N K X : ℕ} {l : List Bool}

theorem cnt_coefG (hK : 1 ≤ K) (hl : l.length = n * N * Dyadic.tapeBits X) {j : ℕ}
    (hj : j < n * N) (w : List Bool) (M : ℕ) :
    cnt M coefBodyG (Function.update (GsG n N K X l j) 5 w) =
      2 * M + 3 + (RG X M + Re M K) := by
  set t0 := Function.update (Function.update (GsG n N K X l j) 5 w) 12 (rp false (K + 1))
    with ht0
  have hX : Dyadic.tapeBits X ≤ (l.drop (j * Dyadic.tapeBits X)).length := by
    simp only [List.length_drop, hl]
    have := Nat.mul_le_mul_right (Dyadic.tapeBits X) (show j + 1 ≤ n * N by omega)
    rw [Nat.add_mul] at this; omega
  have h1 : run (.prim (.copy 12 9)) (Function.update (GsG n N K X l j) 5 w) = t0 := by
    simp [ht0, GsG, SG]
  have e11 : t0 11 = l.drop (j * Dyadic.tapeBits X) := by simp [ht0, GsG]
  have h2 := run_innerG hK t0 (attemptStore_round hK j w) (by simp [ht0, GsG, SG])
    (by simp [ht0]) (by simp [ht0, GsG, SG]) (by simp [ht0, GsG, SG]) (by rw [e11]; exact hX)
  have hc : cnt M innerG t0 = RG X M := cnt_innerG M (tm_round j w _)
  show cnt M (.prim _) _ + (cnt M innerG (run (.prim _) _) +
    cnt M emitG (run innerG (run (.prim _) _))) = _
  rw [h1, hc, h2]
  simp only [emitG, cnt_seq, cnt_prim, Prim.pad, run_seq, run_copy, run_tail, run_clear]
  rw [cnt_shiftL]
  simp [ht0, GsG, SG, Re]
  ring

theorem cnt_loopMainG (hK : 1 ≤ K) (hl : l.length = n * N * Dyadic.tapeBits X) (M : ℕ) :
    cnt M (.loop 5 coefBodyG) (Function.update (GsG n N K X l 0) 5 (rp true (n * N))) =
      1 + if n * N = 0 then 1 else n * N * (2 * M + 4 + (2 * M + 3 + (RG X M + Re M K))) := by
  rw [cnt_stage M 5 _ (GsG n N K X l) (rp true (n * N)) _
    (fun j hj w => coef_stepG hK hl (by simpa using hj) w)
    fun j hj w => cnt_coefG hK hl (by simpa using hj) w M]
  simp

/-- **The time of the coefficient loop.** -/
theorem time_postMainG (hK : 1 ≤ K) (hl : l.length = n * N * Dyadic.tapeBits X) {L : ℕ}
    (hL : maxLen (Function.update (SG n N K X) 11 l) ≤ L) :
    exactTime postMainG (Function.update (SG n N K X) 11 l) ≤
      200 * (n * N * (Dyadic.tapeBits X + K + 1) + 1) * (L + 1) ∧
    (n * N * (Dyadic.tapeBits X + K)) * (n * N * (Dyadic.tapeBits X + K)) ≤
      exactTime postMainG (Function.update (SG n N K X) 11 l) := by
  set s := Function.update (SG n N K X) 11 l
  constructor
  · refine (exactTime_le_cnt _ _ (maxLe_of_noGrow _ noGrow_postMainG s hL)).trans ?_
    show cnt L (.prim _) s + (cnt L (.loop 5 _) (run (.prim _) s) + cnt L cleanupG _) ≤ _
    rw [copy_startG, cnt_loopMainG hK hl, cleanupG, cnt_clearL]
    simp only [cnt, Prim.pad, List.length_cons, List.length_nil]
    have hR := RG_hi X L
    have hRe : Re L K ≤ 8 * L + 14 + K * (6 * L + 11) := by
      unfold Re; split_ifs <;> omega
    have hite := ite_nil_le (rp true (n * N)) (2 * L + 4 + (2 * L + 3 + (RG X L + Re L K)))
    simp only [List.length_replicate, List.replicate_eq_nil_iff] at hite
    generalize hP : n * N = P at hite ⊢
    generalize hYb : Dyadic.tapeBits X = Y at hR ⊢
    have hk : 2 * L + 4 + (2 * L + 3 + (RG X L + Re L K)) ≤ 121 * (Y + K + 1) * (L + 1) := by
      have : K * (6 * L + 11) ≤ 11 * K * (L + 1) := by nlinarith
      nlinarith
    have h3 : P * (2 * L + 4 + (2 * L + 3 + (RG X L + Re L K))) ≤
        121 * (P * (Y + K + 1)) * (L + 1) :=
      (Nat.mul_le_mul_left P hk).trans (le_of_eq (by ring))
    generalize P * (Y + K + 1) = A at h3 ⊢
    generalize (if P = 0 then 1 else P * (2 * L + 4 + (2 * L + 3 + (RG X L + Re L K)))) = I
      at hite ⊢
    generalize P * (2 * L + 4 + (2 * L + 3 + (RG X L + Re L K))) = J at hite h3
    nlinarith
  · by_cases h0 : n * N = 0
    · rw [h0]; simp
    have e : exactTime (.loop 5 coefBodyG) (Function.update (GsG n N K X l 0) 5
        (rp true (n * N))) ≤ exactTime postMainG s := by
      rw [← copy_startG]
      exact (le_exactTime_seq_left _ _ _).trans (le_exactTime_seq_right _ _ _)
    have hcf : (Prog.loop 5 coefBodyG).CoinFree := by unfold Prog.CoinFree; decide
    have p10 : (Prog.loop 5 coefBodyG).Preserves 10 := preserves_of_preservesB (by decide)
    have p16 : (Prog.loop 5 coefBodyG).Preserves 16 := preserves_of_preservesB (by decide)
    set s0 := Function.update (GsG n N K X l 0) 5 (rp true (n * N))
    have m10 := maxGe_of_preserves _ hcf p10 s0
    have m16 := maxGe_of_preserves _ hcf p16 s0
    have e10 : (s0 10).length = n * N * Dyadic.tapeBits X := by simp [s0, GsG, SG]
    have e16 : (s0 16).length = n * N * K := by simp [s0, GsG, SG]
    rw [e10] at m10
    rw [e16] at m16
    have g10 := cnt_le_exactTime _ _ m10
    have g16 := cnt_le_exactTime _ _ m16
    rw [cnt_loopMainG hK hl, if_neg h0] at g10 g16
    have re : ∀ m, K * (2 * m) ≤ Re m K := fun m => by
      have : K * (2 * m) ≤ K * (6 * m + 11) := Nat.mul_le_mul_left _ (by omega)
      unfold Re; split_ifs with hK0
      · subst hK0; simp
      · omega
    have l10 := RG_lo X (n * N * Dyadic.tapeBits X)
    have l16 := RG_lo X (n * N * K)
    have r10 := re (n * N * Dyadic.tapeBits X)
    have r16 := re (n * N * K)
    generalize hP : n * N = P at g10 g16 l10 l16 r10 r16 h0 ⊢
    generalize hYb : Dyadic.tapeBits X = Y at g10 g16 l10 l16 r10 r16 ⊢
    generalize exactTime (.loop 5 coefBodyG) s0 = E at e g10 g16
    have k10 : P * (Y * (2 * (P * Y)) + K * (2 * (P * Y))) ≤ E := by
      refine le_trans (Nat.mul_le_mul_left P (show Y * (2 * (P * Y)) + K * (2 * (P * Y)) ≤
        2 * (P * Y) + 4 + (2 * (P * Y) + 3 + (RG X (P * Y) + Re (P * Y) K)) by omega)) ?_
      omega
    have k16 : P * (Y * (2 * (P * K)) + K * (2 * (P * K))) ≤ E := by
      refine le_trans (Nat.mul_le_mul_left P (show Y * (2 * (P * K)) + K * (2 * (P * K)) ≤
        2 * (P * K) + 4 + (2 * (P * K) + 3 + (RG X (P * K) + Re (P * K) K)) by omega)) ?_
      omega
    have eq : P * (Y * (2 * (P * Y)) + K * (2 * (P * Y))) + P * (Y * (2 * (P * K)) +
        K * (2 * (P * K))) = 2 * (P * (Y + K) * (P * (Y + K))) := by ring
    omega

/-! ### Words of no bits -/

/-- Sweep once per coin, then clear. -/
def postK0G : Prog 40 := .seq (.loop 11 (.prim (.clear 19))) cleanupG

theorem run_sweepG (s : Store 40) (h19 : s 19 = []) (l : List Bool) :
    run (.loop 11 (.prim (.clear 19))) (Function.update s 11 l) = Function.update s 11 [] := by
  refine run_stage 11 _ (fun _ => s) l fun j _ w => ?_
  funext t; by_cases ht : t = 19
  · subst ht; simp [h19]
  · simp [ht]

theorem cnt_sweepG (M : ℕ) (s : Store 40) (h19 : s 19 = []) (l : List Bool) :
    cnt M (.loop 11 (.prim (.clear 19))) (Function.update s 11 l) =
      1 + if l = [] then 1 else l.length * (4 * M + 7) := by
  rw [cnt_stage M 11 _ (fun _ => s) l (2 * M + 3) (fun j _ w => by
    funext t; by_cases ht : t = 19
    · subst ht; simp [h19]
    · simp [ht]) fun _ _ _ => by simp [cnt, Prim.pad]]
  congr 2; ring

theorem postK0G_spec (hl : l.length = n * N * Dyadic.tapeBits X) {L : ℕ}
    (hL : maxLen (Function.update (SG n N K X) 11 l) ≤ L) :
    run postK0G (Function.update (SG n N K X) 11 l) = ofList [Wb n, Wb N, Wb K, Wb X] ∧
      exactTime postK0G (Function.update (SG n N K X) 11 l) ≤
        2 + n * N * Dyadic.tapeBits X * (4 * L + 7) + 35 * (2 * L + 3) ∧
      (n * N * Dyadic.tapeBits X) * (n * N * Dyadic.tapeBits X) ≤
        exactTime postK0G (Function.update (SG n N K X) 11 l) := by
  set s := Function.update (SG n N K X) 11 l
  have hsw : run (.loop 11 (.prim (.clear 19))) s = Function.update (SG n N K X) 11 [] :=
    run_sweepG _ (by simp [SG]) l
  refine ⟨?_, ?_, ?_⟩
  · rw [postK0G, run_seq, hsw, cleanupG, run_clearL]
    funext i; fin_cases i <;> simp [Function.update_apply, SG]
  · have hng : postK0G.NoGrow := by decide
    have h1 := exactTime_le_cnt _ _ (maxLe_of_noGrow _ hng s hL)
    have hc : cnt L postK0G s = cnt L (.loop 11 (.prim (.clear 19))) s + 35 * (2 * L + 3) := by
      show _ + cnt _ cleanupG _ = _
      rw [cleanupG, cnt_clearL]; simp
    have hc2 : cnt L (.loop 11 (.prim (.clear 19))) s =
        1 + if l = [] then 1 else l.length * (4 * L + 7) := cnt_sweepG _ _ (by simp [SG]) l
    have hb := ite_nil_le l (4 * L + 7)
    rw [hl] at hb hc2
    omega
  · have hp : (Prog.loop (11 : Fin 40) (.prim (.clear 19))).Preserves 10 :=
      preserves_of_preservesB (by decide)
    have hm := maxGe_of_preserves (Prog.loop (11 : Fin 40) (.prim (.clear 19))) rfl hp s
    have e10 : (s 10).length = n * N * Dyadic.tapeBits X := by simp [s, SG]
    rw [e10] at hm
    have g := cnt_le_exactTime _ _ hm
    have hc2 : cnt (n * N * Dyadic.tapeBits X) (.loop 11 (.prim (.clear 19))) s =
        1 + if l = [] then 1 else l.length * (4 * (n * N * Dyadic.tapeBits X) + 7) :=
      cnt_sweepG _ _ (by simp [SG]) l
    have hb := le_ite_nil l (4 * (n * N * Dyadic.tapeBits X) + 7)
    rw [hl] at hb hc2
    rw [hc2] at g
    have : exactTime (.loop 11 (.prim (.clear 19))) s ≤ exactTime postK0G s :=
      le_exactTime_seq_left _ _ _
    nlinarith

end SigabaNeo.ComponentMachines.Gaussian
