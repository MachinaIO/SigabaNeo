import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Impl.LutBound
import SigabaNeoStd.Circuit.RingOps.Impl.LutObl
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `LutCoefs` on column primitives

`LutCoefs⟨N, K, b, E⟩` maps a table `L` of `W = 2^b` entries of `E` bits and a mode bit to the
`W N` coefficients of the LUT polynomials. The machine first reads the parameter tapes `N` and
`K`: if one of them is blank (`N K = 0`, the output word is empty) it runs `zprog` on the input
tapes alone, which clears them in `Θ((W E)² + 1)` steps (it sweeps a copy of `L` once per bit of
`L`, so that the cost `(W E)²` of the table term is matched). Otherwise it runs the program `prog`
(`SigabaNeoStd.Circuit.RingOps.Impl.LutProg`), which leaves the coefficients on tape `4` and clears every other
tape from `5` on.

The time is `Θ((W E)² + W³ N² K (clog2 N + K + 3))` (`SigabaNeoStd.Circuit.RingOps.Impl.LutBound`).
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace LutTM

/-! ### The program for `N K = 0` -/

/-- On the tapes `L`, `mode` and a blank scratch tape: a copy of `L`, one round per bit of the
copy (each sweeps `L`), then both input tapes cleared. -/
def zprog : Prog 3 :=
  .seq (.prim (.copy 2 0)) (.seq (.loop 2 (.prim (.clear 1)))
    (.seq (.prim (.clear 0)) (.prim (.clear 1))))

def e3 : Fin 3 ↪ Fin 68 :=
  ⟨fun j => ⟨j.val + 4, by omega⟩, fun a b h => Fin.ext (by simpa using congrArg Fin.val h)⟩

theorem e3_apply (j : Fin 3) : (e3 j).val = j.val + 4 := rfl

theorem wf_zprog : zprog.WF := wf_of_wfB (by decide)

theorem obp_zprog : ObP (∅ : Finset (Fin 3)) zprog := by
  unfold zprog; obp_tac

theorem iter_clear1 : ∀ (n : ℕ) (t : Tape.Store 3),
    ((fun t => run (.prim (.clear 1)) (tailAt 2 t))^[n] t) 2 = (t 2).drop n
  | 0, t => rfl
  | n + 1, t => by
    rw [Function.iterate_succ_apply, iter_clear1 n]
    simp [run_prim, Prim.apply, Tape.tailAt, List.drop_tail]

theorem run_zprog (z : Tape.Store 3) (j : Fin 3) : run zprog z j = [] := by
  have h2 : (run (.loop 2 (.prim (.clear 1))) (run (.prim (.copy 2 0)) z)) 2 = [] := by
    rw [run_loop, iter_clear1]; simp
  simp only [zprog, run_seq]
  fin_cases j
  · simp [run_prim, Prim.apply]
  · simp [run_prim, Prim.apply]
  · simp only [run_prim, Prim.apply] at h2 ⊢
    simp [Function.update_apply, h2]

theorem zbounds (z : Tape.Store 3) (X : ℕ) (h0 : (z 0).length = X) (h1 : (z 1).length = 1)
    (h2 : z 2 = []) : X * X ≤ exactTime zprog z ∧ exactTime zprog z ≤ 20 * (X + 1) * (X + 1) := by
  have hm : maxLen z ≤ X + 1 := (maxLen_le_iff _ _).mpr fun j => by
    fin_cases j
    · show (z 0).length ≤ _; omega
    · show (z 1).length ≤ _; omega
    · show (z 2).length ≤ _; simp [h2]
  set t := run (.prim (.copy 2 0)) z with ht
  have ht2 : (t 2).length = X := by simp [ht, run_prim, Prim.apply, h0]
  have ht0 : (t 0).length = X := by simp [ht, run_prim, Prim.apply, h0]
  have hloop : ∀ M, cnt M (.loop 2 (.prim (.clear 1))) t =
      1 + if t 2 = [] then 1 else X * (2 * M + 4 + (2 * M + 3)) := by
    intro M
    rw [cnt_loop_const M 2 _ t (R := 2 * M + 3) (fun _ _ => rfl), ht2]
  constructor
  · have hge := cnt_le_exactTime (.loop 2 (.prim (.clear 1))) t
      (maxGe_of_preserves (c := 0) _ (by rfl) (preserves_of_preservesB (by decide)) t)
    rw [ht0, hloop] at hge
    have e : exactTime zprog z = exactTime (.prim (.copy 2 0)) z +
        (exactTime (.loop 2 (.prim (.clear 1))) t + exactTime (.seq (.prim (.clear 0))
          (.prim (.clear 1))) (run (.loop 2 (.prim (.clear 1))) t)) := rfl
    rw [e]
    split_ifs at hge with hh
    · have : X = 0 := by rw [← ht2, hh]; rfl
      subst this; simp
    · nlinarith
  · have hle := exactTime_le_cnt zprog z (maxLe_of_noGrow zprog (by decide) z hm)
    refine hle.trans ?_
    have e : cnt (X + 1) zprog z = (2 * (X + 1 + 0) + 3) +
        (cnt (X + 1) (.loop 2 (.prim (.clear 1))) t + ((2 * (X + 1 + 0) + 3) +
          (2 * (X + 1 + 0) + 3))) := rfl
    rw [e, hloop]
    split_ifs <;> nlinarith

/-! ### Inputs and outputs -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : LutCoefs.Admissible ps xs) :
    ∃ N K b E L md, ps = [N, K, b, E] ∧ xs = [L, [md]] ∧ L.length = 2 ^ b ∧
      (∀ v ∈ L, v < 2 ^ E) ∧ md < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [N, K, b, E], [L, m], _, _ =>
    simp only [LutCoefs, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, Size.eval] at hsh
    obtain ⟨⟨hL, hL'⟩, hm, hm'⟩ := hsh
    have hm1 : m.length = 1 := by simpa [Component.env, List.lookup] using hm
    match m, hm1 with
    | [md], _ =>
      refine ⟨N, K, b, E, L, md, rfl, rfl, by simpa [Component.env, List.lookup] using hL,
        by simpa [Component.env, List.lookup] using hL', ?_⟩
      simpa [Component.env, List.lookup] using hm'

theorem input_facts (N K b E : ℕ) (L : List ℕ) (md : ℕ) :
    let s := LutCoefs.inputStore 68 [N, K, b, E] [L, [md]]
    s pN = Component.bitsBE (Nat.size N) N ∧ s pK = Component.bitsBE (Nat.size K) K ∧
    s pb = Component.bitsBE (Nat.size b) b ∧ s pE = Component.bitsBE (Nat.size E) E ∧
    s tL = L.flatMap (Component.bitsBE E) ∧ s tMd = Component.bitsBE 1 md ∧
    ∀ i : Fin 68, 6 ≤ i.val → s i = [] := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩
  · simp [Component.inputStore, Component.words, LutCoefs, pt, Size.eval, Component.env, List.lookup]
  · simp [Component.inputStore, Component.words, LutCoefs, pt, Size.eval, Component.env, List.lookup]
  · intro i hi
    simp only [Component.inputStore]
    rw [List.getD_eq_default]
    simp [Component.words, LutCoefs, pt]
    omega

theorem outputStore_eq (N K b E : ℕ) (c : List ℕ) (i : Fin 68) :
    LutCoefs.outputStore 68 [N, K, b, E] [c] i =
      if i.val = 4 then c.flatMap (Component.bitsBE K) else [] := by
  rcases i with ⟨i, hi⟩
  by_cases h5 : i < 5
  · interval_cases i <;>
      simp [Component.outputStore, Component.words, LutCoefs, pt, Size.eval, Component.env, List.lookup]
  · simp only [Component.outputStore]
    rw [List.getD_eq_default]
    · simp; omega
    · simp [Component.words, LutCoefs, pt]; omega

theorem meaning_eq (N K b E : ℕ) (L : List ℕ) (md : ℕ) :
    LutCoefs.meaning [N, K, b, E] [L, [md]] [] =
      [rlist N K (2 ^ b) fun j => if md = 0 then lutc N K b (fun i => monoX N ^ L.getD i 0) j
        else lutc N K b (fun i => ((L.getD i 0 : ℕ) : RR N K)) j] := rfl

theorem word_zero (N K b : ℕ) (f : ℕ → RR N K) (h : N * K = 0) :
    (rlist N K (2 ^ b) f).flatMap (Component.bitsBE K) = [] := by
  rcases Nat.mul_eq_zero.mp h with h | h
  · subst h; simp [rlist, rcoefs]
  · subst h; simp [Component.bitsBE]

/-! ### The gated machine -/

noncomputable def tm1 : MultiTapeTM 68 Bool (Option (prog.State ⊕ zprog.State)) :=
  MultiTapeTM.branch 1 (detP prog) ((detP zprog).extendTapes e3)

noncomputable def tm : MultiTapeTM 68 Bool
    (Option (Option (prog.State ⊕ zprog.State) ⊕ zprog.State)) :=
  MultiTapeTM.branch 0 tm1 ((detP zprog).extendTapes e3)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then exactTime zprog (fun j => canon LutCoefs 68 ps (e3 j)) + 1
  else if par ps 1 = 0 then exactTime zprog (fun j => canon LutCoefs 68 ps (e3 j)) + 1 + 1
  else exactTime prog (canon LutCoefs 68 ps) + 1 + 1

theorem exists_cons {n : ℕ} (hn : 0 < n) : ∃ u us, Component.bitsBE (Nat.size n) n = u :: us := by
  have h : 1 ≤ (Component.bitsBE (Nat.size n) n).length := by
    rw [Component.length_bitsBE]; exact Nat.size_pos.mpr hn
  match Component.bitsBE (Nat.size n) n, h with
  | u :: us, _ => exact ⟨u, us, rfl⟩

theorem hP : ∀ i ∈ pubP, ParamOrBlank LutCoefs i.val := by
  intro i hi
  simp only [pubP, privT, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
    Finset.mem_singleton, not_or] at hi
  simp only [ParamOrBlank, LutCoefs, List.length_cons, List.length_nil]
  rcases i with ⟨i, hi68⟩
  simp [Fin.ext_iff] at hi ⊢
  omega

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 68 _)).Implements LutCoefs steps := by
  refine implements_det tm LutCoefs steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨N, K, b, E, L, md, rfl, rfl, hLl, hLv, hmd⟩ := admissible hx
  obtain ⟨h0, h1, h2, h3, hL, hMd, hz⟩ := input_facts N K b E L md
  set s := LutCoefs.inputStore 68 [N, K, b, E] [L, [md]] with hs
  have hagz : exactTime zprog (fun j => s (e3 j)) =
      exactTime zprog (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) :=
    (obp_zprog.agree (agree_canon_comp LutCoefs e3 (P := ∅) (by simp) hx)).1
  have hzero : N * K = 0 → ∀ i : Fin 68, [N, K, b, E].length ≤ i.val →
      place e3 s (run zprog (fun j => s (e3 j))) i =
      LutCoefs.outputStore 68 [N, K, b, E] (LutCoefs.meaning [N, K, b, E] [L, [md]] []) i := by
    intro h0' i hi
    rw [meaning_eq, outputStore_eq, word_zero N K b _ h0', ite_self]
    by_cases hr : i ∈ Set.range e3
    · obtain ⟨j, rfl⟩ := hr
      rw [place_apply_embed, run_zprog]
    · rw [place_apply_of_not_mem _ _ _ hr]
      apply hz
      simp only [List.length_cons, List.length_nil] at hi
      by_contra hlt
      apply hr
      refine ⟨⟨i.val - 4, by omega⟩, Fin.ext ?_⟩
      rw [e3_apply]; simp; omega
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have h0e : s 0 = [] := by rw [h0, hN]; rfl
    refine ⟨_, ?_, hzero (by simp [hN])⟩
    rw [show steps [N, K, b, E] =
        exactTime zprog (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) + 1 by
      simp [steps, par, hN], ← hagz]
    exact detRun_branch_eq h0e (detRun_progE e3 zprog wf_zprog rfl _)
  have h0e : s 0 ≠ [] := by
    rw [h0]; obtain ⟨u, us, hu⟩ := exists_cons hN; simp [hu]
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h1e : s 1 = [] := by rw [h1, hK]; rfl
    refine ⟨_, ?_, hzero (by simp [hK])⟩
    rw [show steps [N, K, b, E] =
        exactTime zprog (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) + 1 + 1 by
      simp [steps, par, hK, show N ≠ 0 by omega], ← hagz]
    exact detRun_branch_ne h0e (detRun_branch_eq h1e (detRun_progE e3 zprog wf_zprog rfl _))
  have h1e : s 1 ≠ [] := by
    rw [h1]; obtain ⟨u, us, hu⟩ := exists_cons hK; simp [hu]
  refine ⟨run prog s, ?_, fun i hi => ?_⟩
  · rw [show steps [N, K, b, E] = exactTime prog (canon LutCoefs 68 [N, K, b, E]) + 1 + 1 by
      simp [steps, par, show N ≠ 0 by omega, show K ≠ 0 by omega],
      ← (obp_prog.agree (agree_canon LutCoefs hP hx)).1]
    exact detRun_branch_ne h0e (detRun_branch_ne h1e (detRun_prog prog wf_prog coinFree_prog s))
  · simp only [List.length_cons, List.length_nil] at hi
    rw [run_prog s hN hK h0 h1 h2 h3 hL hLl hLv hMd hmd hz i hi, meaning_eq, outputStore_eq]
    rfl

/-- The cost `(W E)² + W³ N² K (clog2 N + K + 3)`, `W = 2^b`. -/
def cost : Size :=
  .add (.mul (.mul (.pow2 "b") "E") (.mul (.pow2 "b") "E"))
    (.mul (.mul (.mul (.pow2 "b") (.mul (.pow2 "b") (.pow2 "b"))) (.mul (.mul "N" "N") "K"))
      (.add (.add (.clog2 "N") "K") (.const 3)))

theorem cost_eval (N K b E : ℕ) : cost.eval 0 (LutCoefs.env [N, K, b, E]) = Fv N K b E := rfl

theorem canon_zero (N K b E : ℕ) :
    ((canon LutCoefs 68 [N, K, b, E]) (e3 0)).length = 2 ^ b * E ∧
      ((canon LutCoefs 68 [N, K, b, E]) (e3 1)).length = 1 ∧
      (canon LutCoefs 68 [N, K, b, E]) (e3 2) = [] := by
  obtain ⟨-, -, -, -, hL, hMd, hz⟩ := canon_facts N K b E
  refine ⟨?_, ?_, hz _ (by decide)⟩
  · show ((canon LutCoefs 68 [N, K, b, E]) tL).length = _
    rw [hL]; simp [List.length_flatMap, Nat.mul_comm]
  · show ((canon LutCoefs 68 [N, K, b, E]) tMd).length = _
    rw [hMd]; simp [Component.length_bitsBE]

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = LutCoefs.params.length →
    steps ps ≤ C * (cost.eval 0 (LutCoefs.env ps) + 1) ∧
      cost.eval 0 (LutCoefs.env ps) ≤ C * steps ps := by
  refine ⟨1000000000, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [N, K, b, E], _ =>
    rw [cost_eval]
    by_cases hz : N = 0 ∨ K = 0
    · obtain ⟨c0, c1, c2⟩ := canon_zero N K b E
      obtain ⟨lo, hi⟩ := zbounds (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) (2 ^ b * E) c0 c1 c2
      have hF : Fv N K b E = 2 ^ b * E * (2 ^ b * E) := by
        unfold Fv; rcases hz with h | h <;> simp [h]
      have hst : steps [N, K, b, E] ≤
          exactTime zprog (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) + 2 ∧
          exactTime zprog (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) ≤
            steps [N, K, b, E] := by
        simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ]
        split_ifs <;> omega
      rw [hF]
      generalize exactTime zprog (fun j => canon LutCoefs 68 [N, K, b, E] (e3 j)) = T at *
      generalize 2 ^ b * E = X at *
      constructor <;> nlinarith
    · have hN : 1 ≤ N := by omega
      have hK : 1 ≤ K := by omega
      obtain ⟨hu, hl⟩ := prog_bounds N K b E hN hK
      have hst : steps [N, K, b, E] = exactTime prog (canon LutCoefs 68 [N, K, b, E]) + 1 + 1 := by
        simp [steps, par, show N ≠ 0 by omega, show K ≠ 0 by omega]
      rw [hst]
      constructor <;> omega

end LutTM

/-- **`LutCoefs` on column primitives**: `Θ((W E)² + W³ N² K (clog2 N + K + 3))` steps,
`W = 2^b`. -/
noncomputable def LutCoefs.tm : Impl LutCoefs where
  label := "tm"
  cost := LutTM.cost
  steps := LutTM.steps
  size := 6 * Fintype.card (Option (Option (LutTM.prog.State ⊕ LutTM.zprog.State) ⊕
      LutTM.zprog.State)) * 3 ^ 68 *
    ComponentMachine.entryBits 68 (Fintype.card (Option (Option (LutTM.prog.State ⊕ LutTM.zprog.State) ⊕
      LutTM.zprog.State)))
  shaped := LutCoefs.shaped
  machine := ⟨_, LutTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := LutTM.tight

end SigabaNeo.Circuit.RingOps
