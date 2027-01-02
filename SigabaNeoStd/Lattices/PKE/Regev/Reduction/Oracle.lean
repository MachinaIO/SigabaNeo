import SigabaNeoStd.Lattices.PKE.Regev.Reduction.Oracle.Channels

/-!
# Part 1 of the reduction: the replaced oracle nodes

`Red.oracleGoal : Red.OracleGoal`. Every oracle node of the adversary, replaced in the reduction's
circuit by `Red.handle`, simulates the adversary's query against the simulated game
`simHandler`: from every encoded state whose table has room, the law of the reduction's run is the
image of the law of the adversary's query, and every reached state is good with at most the work
of the node more entries.

The modules in `Reduction/Oracle/` cover these cases.

* `Base.lean`: the reduction's own part of the store as contents `F` (`Eg`), reads and
  writes of own buffers, laws of the monad `NB`.
* `Read.lean`, `Write.lean`, `Clear.lean`: reading the query word,
  writing the answer word, clearing the scratch buffers.
* `Blocks.lean`, `Lookup.lean`: the random oracle's table in slots.
* `Challenge.lean`: the challenge ciphertext.
* `Sides.lean`, `Channels.lean`: both sides of an oracle node and the answers
  of the channels.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

namespace SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit Cslib
open Regev.Math (Public rows dim width matrixBits unif)

variable (C : Consts)

theorem run_bind_pure {α β : Type} (x : NB α) (g : α → β) :
    (x >>= fun a => pure (g a)).run = x.run.map (Option.map g) := by
  rw [runB_bind, PMF.map]
  congr 1; funext o; cases o <;> rfl

theorem run_lift_bind {α β : Type} (u : PMF α) (f : α → NB β) :
    ((OptionT.lift u : NB α) >>= f).run = u.bind fun v => (f v).run := by
  rw [runB_bind, OptionT.run_lift]
  show (u.bind fun x => PMF.pure (some x)).bind _ = _
  rw [PMF.bind_bind]
  simp [PMF.pure_bind]

theorem roAnswer_ofFn (κ : ℕ) :
    roAnswer κ = (unif (Fin (matrixBits κ) → Bool)).map List.ofFn := by
  have hc : Fintype.card (BitVec (matrixBits κ)) = 2 ^ matrixBits κ := by
    rw [Fintype.card_congr (⟨BitVec.toFin, BitVec.ofFin, fun _ => rfl, fun _ => rfl⟩ :
      BitVec (matrixBits κ) ≃ Fin (2 ^ matrixBits κ)), Fintype.card_fin]
  rw [unif_bits_eq_map (SigabaNeo.DSL.HasBits.bits : BitVec (matrixBits κ) → List Bool) (fun _ => List.length_ofFn)
    SigabaNeo.DSL.HasBits.bits_injective hc, PMF.map_comp, roAnswer]
  congr 1
  funext y
  simp only [Function.comp_apply]
  exact (ofFn_getD _ List.length_ofFn).symm

theorem core (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il : ℕ)
    (st : SimState) (s : Store) (outs : List (Ref × Size)) (w : List Bool) (i : ℕ) (hi : i < 5)
    (hwL : w.length ≤ C.L) (htQ : st.table.length < C.Q) (hG : Good C st) (hw : WideEnough C)
    (hρ : ρ.length = C.κ) :
    (Node.run (rcircuit C A kA a) kA HB (answer C (jv A) i (preOuts A outs)) env
        (Eg C (qk C (fE C p ρ il st) w) ++ s.prefixed ap) >>= fun s1 =>
          Node.run (rcircuit C A kA a) kA HB (clear C) env s1).run =
      (simHandler C.κ C.bit p ρ (⟨i, hi⟩, w) st).bind fun q =>
        (WR A kA env outs s q.1).run.map (Option.map (encS (E C p ρ il) q.2)) := by
  obtain _ | _ | _ | _ | _ | i := i
  · rw [ch_zero C A kA a env p ρ il st s outs w 0 (Or.inl rfl) hw, run_bind_pure]
    simp [simHandler]; rfl
  · rw [ch_ro C A kA a env p ρ il st s outs w hwL htQ hG hw, run_lift_bind]
    simp only [run_bind_pure]
    simp only [simHandler]
    unfold tab2 ansV
    cases hl : List.lookup w st.table with
    | some y =>
      simp only [PMF.pure_bind, PMF.bind_const]
      rfl
    | none =>
      rw [PMF.bind_map, roAnswer_ofFn, PMF.bind_map]
      rfl
  · rw [ch_zero C A kA a env p ρ il st s outs w 2 (Or.inr rfl) hw, run_bind_pure]
    simp [simHandler]; rfl
  · rw [ch_pk C A kA a env p ρ il st s outs w hρ hw, run_bind_pure]
    simp [simHandler]; rfl
  · rw [ch_ch C A kA a env p ρ il st s outs w hwL hw, run_lift_bind]
    simp only [run_bind_pure]
    simp only [simHandler]
    unfold chAns chUsed
    rcases hd : decodeLR w with _ | ⟨x, y⟩ <;> cases hu : st.used
    · simp only [PMF.pure_bind, PMF.bind_const]; rw [← hu]; rfl
    · simp only [PMF.pure_bind, PMF.bind_const]; rw [← hu]; rfl
    · rw [PMF.bind_map]; rfl
    · simp only [PMF.pure_bind, PMF.bind_const]; rw [← hu]; rfl
  · omega

theorem simHandler_support (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool)
    (st : SimState) (w : List Bool) (i : ℕ) (hi : i < 5) (hG : Good C st) (hwL : w.length ≤ C.L) :
    ∀ q ∈ (simHandler C.κ C.bit p ρ (⟨i, hi⟩, w) st).support,
      Good C q.2 ∧ q.2.table.length ≤ st.table.length + 1 := by
  intro q hq
  obtain _ | _ | _ | _ | _ | i := i
  · simp [simHandler] at hq; subst hq; exact ⟨hG, by simp⟩
  · simp only [simHandler] at hq
    cases hl : List.lookup w st.table with
    | some y =>
      rw [hl] at hq; simp at hq; subst hq; exact ⟨hG, by simp⟩
    | none =>
      rw [hl] at hq
      simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨y, hy, rfl⟩ := hq
      rw [roAnswer, PMF.support_map] at hy
      obtain ⟨b, -, rfl⟩ := hy
      refine ⟨?_, by simp⟩
      intro e he
      simp only [List.mem_append, List.mem_singleton] at he
      rcases he with he | rfl
      · exact hG e he
      · exact ⟨hwL, List.length_ofFn⟩
  · simp [simHandler] at hq; subst hq; exact ⟨hG, by simp⟩
  · simp [simHandler] at hq; subst hq; exact ⟨hG, by simp⟩
  · simp only [simHandler] at hq
    rcases hd : decodeLR w with _ | ⟨x, y⟩ <;> cases hu : st.used <;> rw [hd, hu] at hq
    · simp at hq; subst hq; exact ⟨hG, by simp⟩
    · simp at hq; subst hq; exact ⟨hG, by simp⟩
    · simp only [PMF.support_map, Set.mem_image] at hq
      obtain ⟨c, -, rfl⟩ := hq
      exact ⟨hG, by simp⟩
    · simp at hq; subst hq; exact ⟨hG, by simp⟩
  · omega

theorem runA_lift_bind {α β : Type} (u : StateT SimState PMF α) (g : α → NA β) (st : SimState) :
    ((OptionT.lift u : NA α) >>= g).run.run st = (u st).bind fun q => (g q.1).run.run q.2 := by
  rw [runA_bind]
  show ((u st).bind fun q => PMF.pure (some q.1, q.2)).bind _ = _
  rw [PMF.bind_bind]
  simp [PMF.pure_bind]

theorem oracle_sim (A : Implementation) (kA : ℕ) (a : Algorithm)
    (p : Public (rows C.κ) (dim C.κ) (width C.κ)) (ρ : List Bool) (il Lq : ℕ)
    (hw : WideEnough C) (hLq : Lq ≤ C.L) (hρ : ρ.length = C.κ) :
    Bounded.OracleSim A (rcircuit C A kA a) kA (handle C (jv A)) (E C p ρ il)
      (HAof (simHandler C.κ C.bit p ρ)) HB (Good C) tableLen C.Q Lq := by
  intro o ins outs env hW s st hG hμ
  beta_reduce
  have hq := qBound_lt A kA env o ins outs
  simp only [tableLen] at hμ
  by_cases hgood : ∃ i, o.toNat? = some i ∧ i < 5
  · obtain ⟨i, ho, hi⟩ := hgood
    rw [run_B_ch C A kA a p ρ il st o i hi ho ins outs env s,
      run_A_ch A kA _ o i hi ho ins outs env s]
    have key : ∀ xs, some xs ∈ (ins.mapM (rdA A kA env s)).run.support →
        (Program.wordOf xs).length ≤ C.L := by
      intro xs hxs
      have := wordOf_le A kA env ins xs (mem_support_mapM_rdA A kA env s ins xs hxs)
      omega
    constructor
    · rw [runB_bind, runA_bind, run_liftB, PMF.bind_map, PMF.map_bind]
      apply pmf_bind_congr
      intro o' ho'
      cases o' with
      | none => simp
      | some xs =>
        simp only [Function.comp_apply]
        rw [core C A kA a env p ρ il st s outs _ i hi (key xs ho') (by omega) hG hw hρ,
          runA_lift_bind, PMF.map_bind]
        congr 1; funext q
        rw [run_liftB, PMF.map_comp]
        rfl
    · intro q hq'
      rw [runA_bind, run_liftB, PMF.bind_map, PMF.mem_support_bind_iff] at hq'
      obtain ⟨o', ho', hq'⟩ := hq'
      cases o' with
      | none =>
        simp only [Function.comp_apply, PMF.support_pure, Set.mem_singleton_iff] at hq'
        subst hq'; exact ⟨hG, by simp [tableLen]⟩
      | some xs =>
        simp only [Function.comp_apply] at hq'
        rw [runA_lift_bind, PMF.mem_support_bind_iff] at hq'
        obtain ⟨q0, hq0, hq'⟩ := hq'
        rw [run_liftB, PMF.support_map] at hq'
        obtain ⟨r, -, rfl⟩ := hq'
        obtain ⟨h1, h2⟩ := simHandler_support C p ρ st _ i hi hG (key xs ho') q0 hq0
        exact ⟨h1, by simp only [tableLen]; omega⟩
  · have ho : ∀ i, o.toNat? = some i → 5 ≤ i := by
      intro i h; by_contra h'; exact hgood ⟨i, h, by omega⟩
    rw [run_B_bad C A kA a o ho ins outs env, run_A_bad A kA _ o ho ins outs env s]
    have e : (((liftB (ins.mapM (rdA A kA env s)) >>= fun _ => failure : NA Store)).run.run st) =
        PMF.pure (none, st) := by
      rw [runA_bind, run_liftB, PMF.bind_map]
      refine Eq.trans (congrArg (PMF.bind _) (funext fun o' => ?_)) (PMF.bind_const _ _)
      cases o' <;> rfl
    refine ⟨?_, ?_⟩
    · rw [e, runB_failure]; simp
    · intro q hq'
      rw [e] at hq'
      simp only [PMF.support_pure, Set.mem_singleton_iff] at hq'
      subst hq'; exact ⟨hG, by simp [tableLen]⟩

end SigabaNeo.Lattices.PKE.Regev.Red.OracleProof

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

/-- Part 1: the replaced oracle nodes simulate the adversary's queries against the simulated game. -/
theorem Red.oracleGoal : Red.OracleGoal :=
  fun C A kA a p ρ il Lq hw hLq hρ => Red.OracleProof.oracle_sim C A kA a p ρ il Lq hw hLq hρ

end SigabaNeo.Lattices.PKE.Regev
