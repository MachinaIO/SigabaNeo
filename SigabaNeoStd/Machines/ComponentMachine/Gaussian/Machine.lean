import SigabaNeoStd.Machines.ComponentMachine.Gaussian.ExtraRun
import SigabaNeoStd.Machines.ComponentMachine.Gaussian.PostTime
import SigabaNeoStd.Machines.Prog.Gaussian.Embed

/-!
# The Gaussian sampler machine

The machine of a sampler with parameters `n N K X` whose output is `n N` coefficients of `K`
bits, each read from `tapeBits X` coins by `Dyadic.readTape`:

* when `n N = 0`, or `K = X = 0`, it halts in `O(1)` steps without drawing coins;
* otherwise it writes the templates (`mainPre`: the templates of the sampler machines on the
  first twenty tapes, then `extraG`) and draws `n N tapeBits X` coins;
* when `K = 0` it then sweeps once per coin (`postK0G`); otherwise it runs the coefficient loop
  (`postMainG`).

`implements_gauss` proves the machine correct.
-/

namespace SigabaNeo.ComponentMachines.Gaussian

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Sampler SigabaNeo.Lattices.Trapdoor.MP12

/-! ### The programs -/

/-- The first twenty tapes. -/
abbrev emb : Fin 20 → Fin 40 := Fin.castLE (by norm_num)

theorem emb_inj : Function.Injective emb := Fin.castLE_injective _

/-- The input store. -/
def T0G (n N K X : ℕ) : Store 40 := ofList [Wb n, Wb N, Wb K, Wb X]

def skG : Prog 40 := skipP 19 18

/-- The templates of the sampler machines, on the first twenty tapes. -/
def preBaseG : Prog 40 := Prog.map emb preBase

/-- All templates. -/
def mainPre : Prog 40 := .seq preBaseG extraG

def preG : Prog 40 :=
  .ifBlank 0 skG (.ifBlank 1 skG (.ifBlank 2 (.ifBlank 3 skG mainPre) mainPre))

def postG : Prog 40 :=
  .ifBlank 0 skG (.ifBlank 1 skG (.ifBlank 2 (.ifBlank 3 skG postK0G) postMainG))

variable {n N K X : ℕ}

/-! ### The templates -/

theorem comp_T0G (n N K X : ℕ) : T0G n N K X ∘ emb = T0 n N K X := rfl

theorem blank_of_le {l : List (List Bool)} (t : Fin 40) (h : l.length ≤ t.val) :
    (ofList l : Store 40) t = [] := by
  rw [ofList_apply]; exact List.getD_eq_default _ _ h

theorem blank_T0G (n N K X : ℕ) : BlankOff emb (T0G n N K X) := by
  intro t ht
  have h20 : 20 ≤ t.val := by
    by_contra h
    exact ht ⟨t.val, by omega⟩ (Fin.ext rfl)
  exact blank_of_le t (by simp; omega)

theorem run_preBaseG (n N K X : ℕ) : run preBaseG (T0G n N K X) = SpG n N K X := by
  rw [preBaseG, Prog.run_map emb_inj, comp_T0G, run_preBase]
  funext t
  by_cases h : t.val < 20
  · have e : t = emb ⟨t.val, h⟩ := Fin.ext rfl
    rw [e, emb_inj.extend_apply]
    rfl
  · rw [Function.extend_apply' _ _ _ (by
      rintro ⟨m, rfl⟩
      exact h m.isLt)]
    rw [T0G, SpG, blank_of_le t (by simp; omega), blank_of_le t (by simp; omega)]

theorem time_preBaseG (n N K X : ℕ) :
    exactTime preBaseG (T0G n N K X) = exactTime preBase (T0 n N K X) := by
  rw [preBaseG, exactTime_map_of_blank emb_inj _ _ (blank_T0G n N K X), comp_T0G]

theorem maxLen_SpG (n N K X : ℕ) : maxLen (SpG n N K X) ≤ LG n N K X := by
  rw [maxLen_le_iff]; intro i
  fin_cases i <;> simp [SpG, length_Wb, LG, Lp] <;> omega

/-- **All templates**: the store `SG`, in at most `300 (Lp + 1)² + 38 · 30 (LG + 1)²` steps. -/
theorem mainPre_spec (n N K X : ℕ) :
    run mainPre (T0G n N K X) = SG n N K X ∧ maxLen (SG n N K X) ≤ LG n N K X ∧
      exactTime mainPre (T0G n N K X) ≤
        300 * (Lp n N K X + 1) * (Lp n N K X + 1) + 38 * blk (LG n N K X) := by
  obtain ⟨r, m, c, l⟩ := step_extraG n N K X (LG n N K X) le_rfl (maxLen_SpG n N K X)
  refine ⟨by rw [mainPre, run_seq, run_preBaseG, r], l, ?_⟩
  rw [mainPre, exactTime_seq, run_preBaseG, time_preBaseG]
  have h1 := time_preBase (n := n) (N := N) (K := K) (X := X)
  have h2 := (exactTime_le_cnt _ _ m).trans c
  omega

/-! ### The cases -/

@[simp] theorem T0G_0 (a b c d : ℕ) : T0G a b c d 0 = Wb a := rfl
@[simp] theorem T0G_1 (a b c d : ℕ) : T0G a b c d 1 = Wb b := rfl
@[simp] theorem T0G_2 (a b c d : ℕ) : T0G a b c d 2 = Wb c := rfl
@[simp] theorem T0G_3 (a b c d : ℕ) : T0G a b c d 3 = Wb d := rfl
@[simp] theorem run_skG_T0G (a b c d : ℕ) : run skG (T0G a b c d) = T0G a b c d :=
  run_skipP _ _ _ rfl
@[simp] theorem exactTime_skG_T0G (a b c d : ℕ) : exactTime skG (T0G a b c d) = 2 :=
  exactTime_skipP _ _ _ rfl

theorem preG_zero (h : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)) :
    run preG (T0G n N K X) = T0G n N K X ∧ exactTime preG (T0G n N K X) ≤ 6 := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩
  · simp [preG, run_ifBlank, exactTime_ifBlank, Wb_zero]
  · by_cases hn : n = 0
    · subst hn; simp [preG, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · simp [preG, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
  · by_cases hn : n = 0
    · subst hn; simp [preG, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · by_cases hN : N = 0
      · subst hN; simp [preG, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
      · simp [preG, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN]

theorem postG_zero (h : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)) :
    run postG (T0G n N K X) = T0G n N K X ∧ exactTime postG (T0G n N K X) ≤ 6 := by
  rcases h with rfl | rfl | ⟨rfl, rfl⟩
  · simp [postG, run_ifBlank, exactTime_ifBlank, Wb_zero]
  · by_cases hn : n = 0
    · subst hn; simp [postG, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · simp [postG, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
  · by_cases hn : n = 0
    · subst hn; simp [postG, run_ifBlank, exactTime_ifBlank, Wb_zero]
    · by_cases hN : N = 0
      · subst hN; simp [postG, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
      · simp [postG, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN]

/-- The templates are written unless the output and the tapes are empty. -/
theorem preG_main (hn : n ≠ 0) (hN : N ≠ 0) (hKX : K = 0 → X ≠ 0) :
    run preG (T0G n N K X) = SG n N K X ∧
      exactTime preG (T0G n N K X) ≤ 4 + exactTime mainPre (T0G n N K X) ∧
      exactTime mainPre (T0G n N K X) ≤ exactTime preG (T0G n N K X) := by
  have hr := (mainPre_spec n N K X).1
  by_cases hK : K = 0
  · have hX := hKX hK
    subst hK
    simp only [preG, run_ifBlank, exactTime_ifBlank, T0G_0, T0G_1, T0G_2, T0G_3, Wb_eq_nil, hn, hN,
      hX, if_true, if_false, hr]
    exact ⟨trivial, by omega, by omega⟩
  · simp only [preG, run_ifBlank, exactTime_ifBlank, T0G_0, T0G_1, T0G_2, Wb_eq_nil, hn, hN, hK,
      if_false, hr]
    exact ⟨trivial, by omega, by omega⟩

theorem postG_K0 (hn : n ≠ 0) (hN : N ≠ 0) (hK : K = 0) (hX : X ≠ 0) (l : List Bool) :
    run postG (Function.update (SG n N K X) 11 l) =
        run postK0G (Function.update (SG n N K X) 11 l) ∧
      exactTime postG (Function.update (SG n N K X) 11 l) =
        4 + exactTime postK0G (Function.update (SG n N K X) 11 l) := by
  set s := Function.update (SG n N K X) 11 l
  have e0 : s 0 = Wb n := rfl
  have e1 : s 1 = Wb N := rfl
  have e2 : s 2 = Wb K := rfl
  have e3 : s 3 = Wb X := rfl
  simp only [postG, run_ifBlank, exactTime_ifBlank, e0, e1, e2, e3, Wb_eq_nil, hn, hN, hK, hX,
    if_true, if_false]
  exact ⟨trivial, by omega⟩

theorem postG_main (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool) :
    run postG (Function.update (SG n N K X) 11 l) =
        run postMainG (Function.update (SG n N K X) 11 l) ∧
      exactTime postG (Function.update (SG n N K X) 11 l) =
        3 + exactTime postMainG (Function.update (SG n N K X) 11 l) := by
  set s := Function.update (SG n N K X) 11 l
  have e0 : s 0 = Wb n := rfl
  have e1 : s 1 = Wb N := rfl
  have e2 : s 2 = Wb K := rfl
  simp only [postG, run_ifBlank, exactTime_ifBlank, e0, e1, e2, Wb_eq_nil, hn, hN, hK, if_false]
  exact ⟨trivial, by omega⟩

/-! ### Implementation -/

theorem wf_preG : preG.WF := by
  have hsk : skG.WF := wf_of_wfB (by decide)
  have hm : mainPre.WF := ⟨WF.map emb_inj wf_preBase, wf_of_wfB (by decide)⟩
  exact ⟨hsk, hsk, ⟨hsk, hm⟩, hm⟩

theorem coinFree_preG : preG.CoinFree := by
  have h1 : preBase.coinFreeB = true := coinFree_preBase
  have h2 : extraG.coinFreeB = true := by decide
  simp [Prog.CoinFree, preG, skG, skipP, mainPre, preBaseG, Prog.coinFreeB, coinFreeB_map, h1, h2]

theorem wf_postG : postG.WF := wf_of_wfB (by decide)

theorem coinFree_postG : postG.CoinFree := by unfold Prog.CoinFree; decide

theorem obl_postG : postG.Obl :=
  have osk : skG.Obl := .loop _ (.prim _)
  .ifBlank _ osk (.ifBlank _ osk (.ifBlank _ (.ifBlank _ osk
    (.seq (.loop _ (.prim _)) (obl_clearL _))) obl_postMainG))

/-- The input store of a sampler with four parameters. -/
theorem inputStore_gauss (component : Circuit.Component) (hin : component.inputs = [])
    (n N K X : ℕ) : component.inputStore 40 [n, N, K, X] [] = T0G n N K X := by
  funext i
  fin_cases i <;> simp [Circuit.Component.inputStore, Circuit.Component.words, hin, T0G, Wb]

/-- The number of coins drawn. -/
noncomputable def mSG (ps : List ℕ) : ℕ :=
  (run preG (T0G (ps.getD 0 0) (ps.getD 1 0) (ps.getD 2 0) (ps.getD 3 0)) 10).length

theorem update_T0G_nil (n N K X : ℕ) : Function.update (T0G n N K X) 11 [] = T0G n N K X := by
  funext i; by_cases hi : i = 11
  · subst hi; rfl
  · simp [hi]

/-- **The Gaussian sampler machine implements a sampler** whose coefficients are those of
`gaussN` on blocks of `tapeBits X` coins. -/
theorem implements_gauss (component : Circuit.Component) (hin : component.inputs = [])
    (hp : component.params.length = 4)
    (hrand : ∀ n N K X, n * N * Dyadic.tapeBits X ≤ component.randAt [n, N, K, X])
    (hmain : ∀ n N K X (l l' : List Bool), n ≠ 0 → N ≠ 0 → K ≠ 0 →
      l.length = n * N * Dyadic.tapeBits X →
      cut 4 (ofList [Wb n, Wb N, Wb K, Wb X,
          outs K (Dyadic.tapeBits X) l (gaussN K X) (n * N)] : Store 40) =
        cut 4 (component.outputStore 40 [n, N, K, X]
          (component.meaning [n, N, K, X] [] (l ++ l'))))
    (hempty : ∀ n N K X (cs : List Bool), (n * N = 0 ∨ K = 0) →
      cut 4 (component.outputStore 40 [n, N, K, X] (component.meaning [n, N, K, X] [] cs)) =
        cut 4 (T0G n N K X)) :
    (toComponent (sampMachine preG 11 10 postG)).Implements component
      (sampSteps component preG 11 postG mSG) := by
  refine implements_samp component hin _ _ (by decide) wf_preG coinFree_preG wf_postG
    coinFree_postG _ ?_ ?_ ?_ ?_ ?_
  · intro ps hps
    rw [hp] at hps
    rw [ps4 hps]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0; set X := ps.getD 3 0
    simp only [mSG, List.getD_cons_zero, List.getD_cons_succ]
    by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
    · rw [(preG_zero hz).1]; simp [T0G]
    · push Not at hz
      obtain ⟨hn, hN, hKX⟩ := hz
      rw [(preG_main hn hN hKX).1]
      simpa [SG] using hrand n N K X
  · intro ps hps
    rw [hp] at hps
    rw [ps4 hps, inputStore_gauss component hin]
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0; set X := ps.getD 3 0
    by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
    · rw [(preG_zero hz).1]; rfl
    · push Not at hz
      obtain ⟨hn, hN, hKX⟩ := hz
      rw [(preG_main hn hN hKX).1]; rfl
  · intro ps hps
    rw [hp] at hps
    rw [ps4 hps, inputStore_gauss component hin]
    rfl
  · intro ps hps l hl
    rw [hp] at hps
    rw [ps4 hps, inputStore_gauss component hin] at *
    exact obl_postG.exactTime_eq (fun i => by
      by_cases hi : i = 11
      · subst hi; simp [hl]
      · simp [hi])
  · intro ps hps l l' hl hl'
    rw [hp] at hps
    rw [ps4 hps, inputStore_gauss component hin] at *
    simp only [List.length_cons, List.length_nil] at *
    set n := ps.getD 0 0; set N := ps.getD 1 0; set K := ps.getD 2 0; set X := ps.getD 3 0
    simp only [mSG, List.getD_cons_zero, List.getD_cons_succ] at hl
    by_cases hz : n = 0 ∨ N = 0 ∨ (K = 0 ∧ X = 0)
    · have h1 := (preG_zero hz).1
      rw [h1] at hl ⊢
      have hl0 : l = [] := by simpa [T0G] using hl
      subst hl0
      rw [update_T0G_nil, (postG_zero hz).1]
      refine (hempty n N K X _ ?_).symm
      rcases hz with h | h | h
      · left; simp [h]
      · left; simp [h]
      · right; exact h.1
    · push Not at hz
      obtain ⟨hn, hN, hKX⟩ := hz
      have h1 := (preG_main hn hN hKX).1
      rw [h1] at hl ⊢
      have hl2 : l.length = n * N * Dyadic.tapeBits X := by simpa [SG] using hl
      by_cases hK : K = 0
      · rw [(postG_K0 hn hN hK (hKX hK) l).1, (postK0G_spec hl2 le_rfl).1,
          hempty n N K X _ (Or.inr hK)]
        funext i; simp only [cut]; split_ifs <;> simp [T0G]
      · rw [(postG_main hn hN hK l).1, run_postMainG (Nat.one_le_iff_ne_zero.mpr hK) hl2]
        exact hmain n N K X l l' hn hN hK hl2

end SigabaNeo.ComponentMachines.Gaussian
