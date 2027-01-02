import SigabaNeoStd.Machines.ComponentMachine.Sampler.Post

/-!
# Sampler machines with four parameters

The machine of a sampler Component with parameters `n N K X` (in this order) and no inputs, whose output
is `n N` coefficients of `K` bits, each computed from `Y` coins:

* when `n N = 0`, or `K = X = 0`, it halts in `O(1)` steps without drawing coins;
* when `K = 0 < X`, the output is empty: it writes the templates (`preBase`), draws `n N X`
  coins and sweeps once per coin (`postK0`), so that its time is `Θ((n N X)²)`;
* otherwise it writes the templates, runs `extra` (which must leave the template of `n N Y`
  coins on tape `10` and a word `Hw` on tape `17`), draws the coins and runs the coefficient
  loop (`postMain`).

`implements_samp4` proves the machine correct from the correctness of the coefficients;
`steps_samp4_*` bound its exact time in each case.
-/

namespace SigabaNeo.ComponentMachines.Sampler

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-! ### The programs -/

def sk : Prog 20 := skipP 19 18

def preS (extra : Prog 20) : Prog 20 :=
  .ifBlank 0 sk (.ifBlank 1 sk (.ifBlank 2 (.ifBlank 3 sk preBase) (.seq preBase extra)))

def postK0 : Prog 20 := .seq (.loop 11 (.prim (.clear 19))) cleanup

def postS (inner : Prog 20) : Prog 20 :=
  .ifBlank 0 sk (.ifBlank 1 sk (.ifBlank 2 (.ifBlank 3 sk postK0) (postMain inner)))

@[simp] theorem Wb_zero : Wb 0 = [] := rfl

theorem Wb_eq_nil (x : ℕ) : Wb x = [] ↔ x = 0 := by
  rw [← List.length_eq_zero_iff, length_Wb, Nat.size_eq_zero]

variable {n N K X : ℕ} {extra inner : Prog 20}

/-! ### The first part -/

@[simp] theorem T0_0 (a b c d : ℕ) : T0 a b c d 0 = Wb a := rfl
@[simp] theorem T0_1 (a b c d : ℕ) : T0 a b c d 1 = Wb b := rfl
@[simp] theorem T0_2 (a b c d : ℕ) : T0 a b c d 2 = Wb c := rfl
@[simp] theorem T0_3 (a b c d : ℕ) : T0 a b c d 3 = Wb d := rfl
@[simp] theorem run_sk_T0 (a b c d : ℕ) : run sk (T0 a b c d) = T0 a b c d := run_skipP _ _ _ rfl
@[simp] theorem exactTime_sk_T0 (a b c d : ℕ) : exactTime sk (T0 a b c d) = 2 :=
  exactTime_skipP _ _ _ rfl

theorem preS_zero (extra : Prog 20) (h : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)) :
    run (preS extra) (T0 n N K X) = T0 n N K X ∧ exactTime (preS extra) (T0 n N K X) ≤ 6 := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩
  · simp [preS, run_ifBlank, exactTime_ifBlank, Wb_zero]
  · by_cases hn : n = 0
    · subst hn; simp [preS, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · simp [preS, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
  · by_cases hn : n = 0
    · subst hn; simp [preS, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · by_cases hN : N = 0
      · subst hN; simp [preS, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
      · simp [preS, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN]

theorem preS_K0 (extra : Prog 20) (hn : n ≠ 0) (hN : N ≠ 0) (hK : K = 0) (hX : X ≠ 0) :
    run (preS extra) (T0 n N K X) = Sp n N K X ∧
      exactTime (preS extra) (T0 n N K X) = 4 + exactTime preBase (T0 n N K X) := by
  subst hK
  simp only [preS, run_ifBlank, exactTime_ifBlank, T0_0, T0_1, T0_2, T0_3, Wb_eq_nil, hn, hN, hX,
    if_true, if_false, run_preBase]
  exact ⟨trivial, by omega⟩

theorem preS_main (extra : Prog 20) (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) :
    run (preS extra) (T0 n N K X) = run extra (Sp n N K X) ∧
      exactTime (preS extra) (T0 n N K X) =
        3 + (exactTime preBase (T0 n N K X) + exactTime extra (Sp n N K X)) := by
  simp only [preS, run_ifBlank, exactTime_ifBlank, T0_0, T0_1, T0_2, Wb_eq_nil, hn, hN, hK,
    if_false, run_seq, exactTime_seq, run_preBase]
  exact ⟨trivial, by omega⟩

/-! ### The second part -/

theorem postS_zero (inner : Prog 20) (h : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)) :
    run (postS inner) (T0 n N K X) = T0 n N K X ∧ exactTime (postS inner) (T0 n N K X) ≤ 6 := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩
  · simp [postS, run_ifBlank, exactTime_ifBlank, Wb_zero]
  · by_cases hn : n = 0
    · subst hn; simp [postS, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · simp [postS, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
  · by_cases hn : n = 0
    · subst hn; simp [postS, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · by_cases hN : N = 0
      · subst hN; simp [postS, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
      · simp [postS, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN]

/-- The coin-sweeping loop of `postK0`. -/
theorem run_sweep (s : Store 20) (h19 : s 19 = []) (l : List Bool) :
    run (.loop 11 (.prim (.clear 19))) (Function.update s 11 l) = Function.update s 11 [] := by
  refine run_stage 11 _ (fun _ => s) l fun j _ w => ?_
  funext t; by_cases ht : t = 19
  · subst ht; simp [h19]
  · simp [ht]

theorem cnt_sweep (M : ℕ) (s : Store 20) (h19 : s 19 = []) (l : List Bool) :
    cnt M (.loop 11 (.prim (.clear 19))) (Function.update s 11 l) =
      1 + if l = [] then 1 else l.length * (4 * M + 7) := by
  rw [cnt_stage M 11 _ (fun _ => s) l (2 * M + 3) (fun j _ w => by
    funext t; by_cases ht : t = 19
    · subst ht; simp [h19]
    · simp [ht]) fun _ _ _ => by simp [cnt, Prim.pad]]
  congr 2; ring

theorem postS_K0 (inner : Prog 20) (hn : n ≠ 0) (hN : N ≠ 0) (hK : K = 0) (hX : X ≠ 0)
    (l : List Bool) (hl : l.length = n * N * X) :
    run (postS inner) (Function.update (Sp n N K X) 11 l) = ofList [Wb n, Wb N, Wb K, Wb X] ∧
      exactTime (postS inner) (Function.update (Sp n N K X) 11 l) ≤
        4 + (2 * Lp n N K X + 4 + (n * N * X) * (4 * Lp n N K X + 7) + 15 * (2 * Lp n N K X + 3)) ∧
      (n * N * X) * (n * N * X) ≤ exactTime (postS inner) (Function.update (Sp n N K X) 11 l) := by
  set s := Function.update (Sp n N K X) 11 l
  have e0 : s 0 = Wb n := rfl
  have e1 : s 1 = Wb N := rfl
  have e2 : s 2 = Wb K := rfl
  have e3 : s 3 = Wb X := rfl
  have hr : run (postS inner) s = run postK0 s := by
    simp only [postS, run_ifBlank, e0, e1, e2, e3, Wb_eq_nil, hn, hN, hK, hX, if_true, if_false]
  have ht : exactTime (postS inner) s = 4 + exactTime postK0 s := by
    simp only [postS, exactTime_ifBlank, e0, e1, e2, e3, Wb_eq_nil, hn, hN, hK, hX, if_true,
      if_false]; omega
  have hsw : run (.loop 11 (.prim (.clear 19))) s = Sp n N K X := by
    rw [run_sweep _ rfl]
    exact Function.update_eq_self_iff.mpr rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hr, postK0, run_seq, hsw]
    funext i; fin_cases i <;> simp [cleanup, Sp]
  · rw [ht]
    have hng : postK0.NoGrow := by
      simp [Prog.NoGrow, Prog.noGrowB, postK0, cleanup, Prim.noGrowB]
    have hm : maxLen s ≤ Lp n N K X := maxLen_update_le _ _ _ (mp n N K X)
      (by rw [hl]; simp [Lp]; omega)
    have h1 := exactTime_le_cnt _ _ (maxLe_of_noGrow _ hng s hm)
    have hc : cnt (Lp n N K X) postK0 s = cnt (Lp n N K X) (.loop 11 (.prim (.clear 19))) s +
        15 * (2 * Lp n N K X + 3) := by
      show _ + cnt _ cleanup _ = _
      simp only [cleanup, cnt, Prim.pad]; ring
    have hc2 : cnt (Lp n N K X) (.loop 11 (.prim (.clear 19))) s =
        1 + if l = [] then 1 else l.length * (4 * Lp n N K X + 7) := cnt_sweep _ _ rfl l
    have hb := ite_nil_le l (4 * Lp n N K X + 7)
    rw [hl] at hb hc2
    omega
  · rw [ht]
    have hp : (Prog.loop (11 : Fin 20) (.prim (.clear 19))).Preserves 10 := by
      simp [Prog.Preserves, Prim.writes]
    have hm := maxGe_of_preserves (Prog.loop (11 : Fin 20) (.prim (.clear 19))) rfl hp s
    have e10 : (s 10).length = n * N * X := by simp [s, Sp]
    rw [e10] at hm
    have g := cnt_le_exactTime _ _ hm
    have hc2 : cnt (n * N * X) (.loop 11 (.prim (.clear 19))) s =
        1 + if l = [] then 1 else l.length * (4 * (n * N * X) + 7) := cnt_sweep _ _ rfl l
    have hb := le_ite_nil l (4 * (n * N * X) + 7)
    rw [hl] at hb hc2
    rw [hc2] at g
    have : exactTime (.loop 11 (.prim (.clear 19))) s ≤ exactTime postK0 s :=
      le_exactTime_seq_left _ _ _
    nlinarith

theorem postS_main (inner : Prog 20) (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) (Y : ℕ)
    (Hw l : List Bool) :
    run (postS inner) (Function.update (SpH n N K X Y Hw) 11 l) =
      run (postMain inner) (Function.update (SpH n N K X Y Hw) 11 l) ∧
    exactTime (postS inner) (Function.update (SpH n N K X Y Hw) 11 l) =
      3 + exactTime (postMain inner) (Function.update (SpH n N K X Y Hw) 11 l) := by
  set s := Function.update (SpH n N K X Y Hw) 11 l
  have e0 : s 0 = Wb n := rfl
  have e1 : s 1 = Wb N := rfl
  have e2 : s 2 = Wb K := rfl
  simp only [postS, run_ifBlank, exactTime_ifBlank, e0, e1, e2, Wb_eq_nil, hn, hN, hK, if_false]
  exact ⟨trivial, by omega⟩

/-! ### Implementation -/

theorem wf_preS (hw : extra.WF) : (preS extra).WF := by
  have := wf_preBase
  simp [preS, sk, skipP, Prog.WF, Prog.Preserves, Prim.writes, this, hw]

theorem coinFree_preS (hc : extra.CoinFree) : (preS extra).CoinFree := by
  have h1 : preBase.coinFreeB = true := coinFree_preBase
  simp [Prog.CoinFree, preS, sk, skipP, Prog.coinFreeB, h1] at hc ⊢
  exact hc

section Impl

variable (Y : ℕ → ℕ) (Hw : ℕ → ℕ → List Bool) (f : ℕ → ℕ → List Bool → ℕ)
  (Rin : ℕ → ℕ → ℕ → ℕ)

theorem postS_props (hng : inner.NoGrow) (hobl : inner.Obl) (hwf : inner.WF)
    (hp5 : inner.Preserves 5) :
    (postS inner).WF ∧ (postS inner).CoinFree ∧ (postS inner).Obl := by
  have hc := coinFree_of_noGrow hng
  refine ⟨?_, ?_, ?_⟩
  · simp [postS, sk, skipP, postK0, postMain, coefBody, emit, cleanup, shiftL, push, sin,
      Prog.WF, Prog.Preserves, Prim.writes, hwf, hp5]
  · simp [postS, sk, skipP, postK0, postMain, coefBody, emit, cleanup, shiftL, push, sin,
      Prog.CoinFree, Prog.coinFreeB] at hc ⊢
    exact hc
  · unfold postS sk skipP postK0 postMain coefBody emit cleanup shiftL push sin
    repeat' first
      | exact hobl
      | exact Obl.prim _
      | apply Obl.seq
      | apply Obl.loop
      | apply Obl.ifBlank
      | (refine Obl.ifBit _ ?_ ?_ rfl)

/-- The input store of a sampler with four parameters. -/
theorem inputStore_samp4 (component : Circuit.Component) (hin : component.inputs = []) (n N K X : ℕ) :
    component.inputStore 20 [n, N, K, X] [] = T0 n N K X := by
  funext i; fin_cases i <;> simp [Circuit.Component.inputStore, Circuit.Component.words, hin, T0, Wb]

/-- The number of coins drawn. -/
noncomputable def mS (extra : Prog 20) (ps : List ℕ) : ℕ :=
  (run (preS extra) (T0 (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0)) 10).length

theorem ps4 {ps : List ℕ} (h : ps.length = 4) :
    ps = [ps.getD 0 0, ps.getD 1 0, ps.getD 2 0, ps.getD 3 0] := by
  match ps, h with
  | [a, b, c, d], _ => rfl

/-- **The machine of a sampler with four parameters implements it.** -/
theorem implements_samp4 (component : Circuit.Component) (hin : component.inputs = []) (hp : component.params.length = 4)
    (hng : inner.NoGrow) (hobl : inner.Obl) (hwf : inner.WF) (hp5 : inner.Preserves 5)
    (hewf : extra.WF) (hecf : extra.CoinFree)
    (hspec : ∀ K X, K ≠ 0 → InnerSpec inner X (Y X) K (Hw K X) (f K X) (Rin K X))
    (hextra : ∀ n N K X, n ≠ 0 → N ≠ 0 → K ≠ 0 →
      run extra (Sp n N K X) = SpH n N K X (Y X) (Hw K X))
    (hrand : ∀ n N K X, n ≠ 0 → N ≠ 0 →
      (K ≠ 0 → n * N * Y X ≤ component.randAt [n, N, K, X]) ∧
      (K = 0 → n * N * X ≤ component.randAt [n, N, K, X]))
    (hmain : ∀ n N K X (l l' : List Bool), n ≠ 0 → N ≠ 0 → K ≠ 0 → l.length = n * N * Y X →
      cut 4 (ofList [Wb n, Wb N, Wb K, Wb X, outs K (Y X) l (f K X) (n * N)] : Store 20) =
        cut 4 (component.outputStore 20 [n, N, K, X] (component.meaning [n, N, K, X] [] (l ++ l'))))
    (hempty : ∀ n N K X (cs : List Bool), (n * N = 0 ∨ K = 0) →
      cut 4 (component.outputStore 20 [n, N, K, X] (component.meaning [n, N, K, X] [] cs)) =
        cut 4 (T0 n N K X)) :
    (toComponent (sampMachine (preS extra) 11 10 (postS inner))).Implements component
      (sampSteps component (preS extra) 11 (postS inner) (mS extra)) := by
  obtain ⟨pwf, pcf, pobl⟩ := postS_props hng hobl hwf hp5
  refine implements_samp component hin _ _ (by decide) (wf_preS hewf) (coinFree_preS hecf) pwf pcf _
    ?_ ?_ ?_ ?_ ?_
  · intro ps hps
    rw [hp] at hps
    rw [ps4 hps]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0; set X := ps.getD 3 0
    simp only [mS, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
    · rw [(preS_zero extra hz).1]; simp [T0]
    · push Not at hz
      obtain ⟨hn, hN, hKX⟩ := hz
      by_cases hK : K = 0
      · rw [(preS_K0 extra hn hN hK (hKX hK)).1]
        simpa [Sp] using (hrand n N K X hn hN).2 hK
      · rw [(preS_main (X := X) extra hn hN hK).1, hextra n N K X hn hN hK]
        simpa [SpH, Sp] using (hrand n N K X hn hN).1 hK
  · intro ps hps
    rw [hp] at hps
    rw [ps4 hps, inputStore_samp4 component hin]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0; set X := ps.getD 3 0
    by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
    · rw [(preS_zero extra hz).1]; rfl
    · push Not at hz
      obtain ⟨hn, hN, hKX⟩ := hz
      by_cases hK : K = 0
      · rw [(preS_K0 extra hn hN hK (hKX hK)).1]; rfl
      · rw [(preS_main (X := X) extra hn hN hK).1, hextra n N K X hn hN hK]; rfl
  · intro ps hps
    rw [hp] at hps
    rw [ps4 hps, inputStore_samp4 component hin]
    rfl
  · intro ps hps l hl
    rw [hp] at hps
    rw [ps4 hps, inputStore_samp4 component hin] at *
    exact pobl.exactTime_eq (fun i => by
      by_cases hi : i = 11
      · subst hi; simp [hl]
      · simp [hi])
  · intro ps hps l l' hl hl'
    rw [hp] at hps
    rw [ps4 hps, inputStore_samp4 component hin] at *
    simp only [List.length_cons, List.length_nil] at *
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0; set X := ps.getD 3 0
    simp only [mS, List.getD_cons_zero, List.getD_cons_succ] at hl
    by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
    · have h1 := (preS_zero extra hz).1
      rw [h1] at hl ⊢
      have hl0 : l = [] := by simpa [T0] using hl
      subst hl0
      rw [show Function.update (T0 n N K X) 11 [] = T0 n N K X by
        funext i; by_cases hi : i = 11 <;> simp [hi, T0], (postS_zero inner hz).1]
      refine (hempty n N K X _ ?_).symm
      rcases hz with h | h | h
      · left; simp [h]
      · left; simp [h]
      · right; exact h.1
    · push Not at hz
      obtain ⟨hn, hN, hKX⟩ := hz
      by_cases hK : K = 0
      · have h1 := (preS_K0 extra hn hN hK (hKX hK)).1
        rw [h1] at hl ⊢
        have hl2 : l.length = n * N * X := by simpa [Sp] using hl
        rw [(postS_K0 inner hn hN hK (hKX hK) l hl2).1, hempty n N K X _ (Or.inr hK)]
        funext i; simp only [cut]; split_ifs <;> simp [T0]
      · have h1 := (preS_main (X := X) extra hn hN hK).1
        rw [h1, hextra n N K X hn hN hK] at hl ⊢
        have hl2 : l.length = n * N * Y X := by simpa [SpH, Sp] using hl
        rw [(postS_main inner hn hN hK (Y X) (Hw K X) l).1,
          run_postMain (hspec K X hK) hl2]
        exact hmain n N K X l l' hn hN hK hl2

/-! ### Running time -/

theorem arith_K0 (A B L W c Ce : ℕ) (hA : A ≤ 300 * (L + 1) * (L + 1))
    (hB : B ≤ 4 + (2 * L + 4 + W * (4 * L + 7) + 15 * (2 * L + 3))) (hL : L ≤ 9 * W)
    (hW : 1 ≤ W) (hc : W * W ≤ c) :
    4 + A + (2 * W + 2) + B ≤ (60000 + 200 * Ce) * (c + 1) := by
  have h1 : (L + 1) * (L + 1) ≤ (10 * W) * (10 * W) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : W * L ≤ W * (9 * W) := Nat.mul_le_mul_left _ hL
  have h3 : W ≤ W * W := Nat.le_mul_self W
  have h4 : 300 * (L + 1) * (L + 1) = 300 * ((L + 1) * (L + 1)) := by ring
  have h5 : (10 * W) * (10 * W) = 100 * (W * W) := by ring
  have h6 : W * (9 * W) = 9 * (W * W) := by ring
  have h7 : W * (4 * L + 7) = 4 * (W * L) + 7 * W := by ring
  have h8 : 60000 * (c + 1) ≤ (60000 + 200 * Ce) * (c + 1) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem arith_main (A E B L W Q m c Ce : ℕ) (hA : A ≤ 300 * (L + 1) * (L + 1))
    (hE : E ≤ Ce * (L + 1) * (L + 1)) (hB : B ≤ 200 * (Q + 1) * (13 * W + 1 + 1))
    (hL : L ≤ 12 * W) (hQ : Q ≤ 2 * W) (hm : m ≤ W) (hW : 1 ≤ W) (hc : c = W * W) :
    3 + (A + E) + (2 * m + 2) + (3 + B) ≤ (60000 + 200 * Ce) * (c + 1) := by
  subst hc
  have h1 : (L + 1) * (L + 1) ≤ (13 * W) * (13 * W) := Nat.mul_le_mul (by omega) (by omega)
  have h5 : (13 * W) * (13 * W) = 169 * (W * W) := by ring
  have h2 : (Q + 1) * (13 * W + 1 + 1) ≤ (3 * W) * (15 * W) := Nat.mul_le_mul (by omega) (by omega)
  have h6 : (3 * W) * (15 * W) = 45 * (W * W) := by ring
  have h3 : W ≤ W * W := Nat.le_mul_self W
  have h4 : 300 * (L + 1) * (L + 1) = 300 * ((L + 1) * (L + 1)) := by ring
  have h7 : 200 * (Q + 1) * (13 * W + 1 + 1) = 200 * ((Q + 1) * (13 * W + 1 + 1)) := by ring
  have h8 : Ce * (L + 1) * (L + 1) ≤ Ce * (200 * (W * W + 1)) := by
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (by omega)
  have h9 : (60000 + 200 * Ce) * (W * W + 1) = 60000 * (W * W + 1) + Ce * (200 * (W * W + 1)) := by
    ring
  omega

/-- The exact time of the machine, by parameters. -/
noncomputable def stepsS (extra inner : Prog 20) (n N K X : ℕ) : ℕ :=
  exactTime (preS extra) (T0 n N K X) + (2 * (run (preS extra) (T0 n N K X) 10).length + 2) +
    exactTime (postS inner) (Function.update (run (preS extra) (T0 n N K X)) 11
      (List.replicate (run (preS extra) (T0 n N K X) 10).length false))

theorem sampSteps_eq (component : Circuit.Component) (hin : component.inputs = []) (n N K X : ℕ) :
    sampSteps component (preS extra) 11 (postS inner) (mS extra) [n, N, K, X] =
      stepsS extra inner n N K X := by
  simp only [sampSteps, mS, inputStore_samp4 component hin, stepsS, List.getD_cons_zero,
    List.getD_cons_succ]

theorem stepsS_zero (h : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)) :
    stepsS extra inner n N K X ≤ 14 := by
  obtain ⟨h1, h2⟩ := preS_zero extra h
  have h3 := (postS_zero inner h).2
  have hlen : (T0 n N K X 10).length = 0 := rfl
  have e : Function.update (T0 n N K X) 11 (List.replicate 0 false) = T0 n N K X := by
    funext i; by_cases hi : i = 11
    · subst hi; rfl
    · simp [hi]
  simp only [stepsS, h1, hlen, e]
  omega

theorem stepsS_K0 (hn : n ≠ 0) (hN : N ≠ 0) (hK : K = 0) (hX : X ≠ 0) (Ce : ℕ) :
    stepsS extra inner n N K X ≤ (60000 + 200 * Ce) * ((n * N * X) * (n * N * X) + 1) ∧
      (n * N * X) * (n * N * X) ≤ stepsS extra inner n N K X := by
  obtain ⟨h1, h2⟩ := preS_K0 extra hn hN hK hX
  have hl : (List.replicate (Sp n N K X 10).length false).length = n * N * X := by simp [Sp]
  obtain ⟨_, h4, h5⟩ := postS_K0 inner hn hN hK hX _ hl
  have hlen : (Sp n N K X 10).length = n * N * X := by simp [Sp]
  simp only [stepsS, h1, h2]
  rw [hlen] at h4 h5 ⊢
  have hp1 := time_preBase (n := n) (N := N) (K := K) (X := X)
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hX1 : 1 ≤ X := Nat.one_le_iff_ne_zero.mpr hX
  have hnN : 1 ≤ n * N := Nat.mul_le_mul hn1 hN1
  have hnNW : n * N ≤ n * N * X := Nat.le_mul_of_pos_right _ hX1
  have hnW : n ≤ n * N * X := (Nat.le_mul_of_pos_right _ hN1).trans hnNW
  have hNW : N ≤ n * N * X := (Nat.le_mul_of_pos_left _ hn1).trans hnNW
  have hXW : X ≤ n * N * X := Nat.le_mul_of_pos_left _ hnN
  have sn := size_le_self n; have sN := size_le_self N; have sX := size_le_self X
  have hL : Lp n N K X ≤ 9 * (n * N * X) := by
    simp only [Lp, hK, Nat.size_zero, mul_zero, add_zero]; omega
  generalize exactTime preBase (T0 n N K X) = A at hp1 ⊢
  generalize exactTime (postS inner) _ = B at h4 h5 ⊢
  generalize Lp n N K X = L at hp1 h4 hL
  have := arith_K0 A B L (n * N * X) _ Ce hp1 h4 hL (hnN.trans hnNW) le_rfl
  constructor <;> omega

theorem stepsS_main {Y : ℕ} {Hw : List Bool} {f : List Bool → ℕ} {Rin : ℕ → ℕ}
    (hspec : InnerSpec inner X Y K Hw f Rin)
    (hextra : run extra (Sp n N K X) = SpH n N K X Y Hw) (hXY : X ≤ Y) (hY2 : Y ≤ 2 * X)
    (hH : Hw.length ≤ K + 1) (Ce : ℕ)
    (hext : exactTime extra (Sp n N K X) ≤ Ce * (Lp n N K X + 1) * (Lp n N K X + 1))
    (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) :
    stepsS extra inner n N K X ≤
        (60000 + 200 * Ce) * ((n * N * (Y + K)) * (n * N * (Y + K)) + 1) ∧
      (n * N * (Y + K)) * (n * N * (Y + K)) ≤ stepsS extra inner n N K X := by
  obtain ⟨h1, h2⟩ := preS_main (X := X) extra hn hN hK
  have hlen : (SpH n N K X Y Hw 10).length = n * N * Y := by simp [SpH, Sp]
  have hl : (List.replicate (SpH n N K X Y Hw 10).length false).length = n * N * Y := by
    simp [SpH, Sp]
  simp only [stepsS, h1, h2, hextra]
  rw [(postS_main inner hn hN hK Y Hw _).2]
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  have hnN : 1 ≤ n * N := Nat.mul_le_mul hn1 hN1
  have hnNW : n * N ≤ n * N * (Y + K) := Nat.le_mul_of_pos_right _ (by omega)
  have hnW : n ≤ n * N * (Y + K) := (Nat.le_mul_of_pos_right _ hN1).trans hnNW
  have hNW : N ≤ n * N * (Y + K) := (Nat.le_mul_of_pos_left _ hn1).trans hnNW
  have hYW : n * N * Y ≤ n * N * (Y + K) := Nat.mul_le_mul_left _ (by omega)
  have hKW : n * N * K ≤ n * N * (Y + K) := Nat.mul_le_mul_left _ (by omega)
  have hKW' : K ≤ n * N * (Y + K) := (Nat.le_mul_of_pos_left _ hnN).trans hKW
  have hXW : n * N * X ≤ n * N * (Y + K) := (Nat.mul_le_mul_left _ hXY).trans hYW
  have hXW' : X ≤ n * N * (Y + K) := (Nat.le_mul_of_pos_left _ hnN).trans hXW
  have sn := size_le_self n; have sN := size_le_self N; have sX := size_le_self X
  have sK := size_le_self K
  have hL : Lp n N K X ≤ 12 * (n * N * (Y + K)) := by simp only [Lp]; omega
  obtain ⟨t1, t2⟩ := time_postMain hspec hl (L := 13 * (n * N * (Y + K)) + 1) (by omega)
    (by omega) (by omega)
  have hp1 := time_preBase (n := n) (N := N) (K := K) (X := X)
  have hmul : n * N * (Y + K + 1) = n * N * (Y + K) + n * N := by ring
  rw [hlen] at t1 t2 ⊢
  generalize exactTime preBase (T0 n N K X) = A at hp1 ⊢
  generalize exactTime extra (Sp n N K X) = E at hext ⊢
  generalize exactTime (postMain inner) _ = B at t1 t2 ⊢
  generalize Lp n N K X = L at hp1 hext hL
  have := arith_main A E B L _ (n * N * (Y + K + 1)) (n * N * Y) _ Ce hp1 hext t1 hL (by omega)
    hYW (hnN.trans hnNW) rfl
  constructor <;> omega

/-- **The exact time is `Θ(cost)`** for `cost = (n N (Y + K))²`. -/
theorem tight_samp4 (component : Circuit.Component) (hin : component.inputs = []) (hp : component.params.length = 4)
    (cost : Size) (Ce : ℕ)
    (hspec : ∀ K X, K ≠ 0 → InnerSpec inner X (Y X) K (Hw K X) (f K X) (Rin K X))
    (hextra : ∀ n N K X, n ≠ 0 → N ≠ 0 → K ≠ 0 →
      run extra (Sp n N K X) = SpH n N K X (Y X) (Hw K X))
    (hY : ∀ X, X ≤ Y X ∧ Y X ≤ 2 * X) (hH : ∀ K X, (Hw K X).length ≤ K + 1)
    (hext : ∀ n N K X, n ≠ 0 → N ≠ 0 → K ≠ 0 →
      exactTime extra (Sp n N K X) ≤ Ce * (Lp n N K X + 1) * (Lp n N K X + 1))
    (hcost : ∀ n N K X,
      cost.eval 0 (component.env [n, N, K, X]) = n * N * (Y X + K) * (n * N * (Y X + K))) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      sampSteps component (preS extra) 11 (postS inner) (mS extra) ps ≤
          C * (cost.eval 0 (component.env ps) + 1) ∧
        cost.eval 0 (component.env ps) ≤ C * sampSteps component (preS extra) 11 (postS inner) (mS extra) ps := by
  refine ⟨60000 + 200 * Ce, by omega, fun ps hps => ?_⟩
  rw [hp] at hps
  match ps, hps with
  | [n, N, K, X], _ =>
  rw [hcost, sampSteps_eq component hin]
  by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
  · have h := stepsS_zero (extra := extra) (inner := inner) hz
    have hc : n * N * (Y X + K) = 0 := by
      rcases hz with h | h | ⟨h, h'⟩
      · simp [h]
      · simp [h]
      · have := (hY X).2; simp [h, h'] at this ⊢; omega
    rw [hc]
    constructor
    · have : 14 ≤ (60000 + 200 * Ce) * (0 * 0 + 1) := by simp; omega
      omega
    · simp
  push Not at hz
  obtain ⟨hn, hN, hKX⟩ := hz
  by_cases hK : K = 0
  · have hX := hKX hK
    obtain ⟨h1, h2⟩ := stepsS_K0 (extra := extra) (inner := inner) hn hN hK hX Ce
    have hXY := hY X
    subst hK
    simp only [add_zero]
    have a1 : n * N * X ≤ n * N * Y X := Nat.mul_le_mul_left _ hXY.1
    have a2 : n * N * Y X ≤ 2 * (n * N * X) := by
      calc n * N * Y X ≤ n * N * (2 * X) := Nat.mul_le_mul_left _ hXY.2
        _ = 2 * (n * N * X) := by ring
    have a3 := Nat.mul_le_mul a1 a1
    have a4 := Nat.mul_le_mul a2 a2
    have a5 : 2 * (n * N * X) * (2 * (n * N * X)) = 4 * (n * N * X * (n * N * X)) := by ring
    have a6 : (60000 + 200 * Ce) * (n * N * X * (n * N * X) + 1) ≤
        (60000 + 200 * Ce) * (n * N * Y X * (n * N * Y X) + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have a7 : 4 * stepsS extra inner n N 0 X ≤ (60000 + 200 * Ce) * stepsS extra inner n N 0 X :=
      Nat.mul_le_mul_right _ (by omega)
    constructor <;> omega
  · obtain ⟨h1, h2⟩ := stepsS_main (hspec K X hK) (hextra n N K X hn hN hK) (hY X).1 (hY X).2
      (hH K X) Ce (hext n N K X hn hN hK) hn hN hK
    refine ⟨h1, h2.trans ?_⟩
    exact Nat.le_mul_of_pos_left _ (by omega)

end Impl
