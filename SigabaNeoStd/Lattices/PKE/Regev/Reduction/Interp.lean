import SigabaNeoStd.Lattices.PKE.Regev.Reduction.State

/-!
# The trusted handler, interpreted

`Program.runOracle` runs a circuit in the monad `OptionT (ProbOracleComp (Program.Spec n))` with the
trusted handler `Program.handler`. Interpreting the oracle computation against a stateful oracle
`O` (`ProbOracleComp.runWith O`) is a map of monads that can fail:

* `Red.φA O` into `OptionT (StateT σ PMF)`, which carries `Program.handler` to `Red.HA O`
  (`Red.hom_handler_A`);
* `Red.φB` into `NB = OptionT PMF`, for programs without channels, which carries
  `Program.handler` to `Ports.HB` (`Red.hom_handler_B`).
-/

set_option linter.overlappingInstances false

namespace SigabaNeo.Lattices.PKE.Regev.Red

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Ports SigabaNeo.Circuit.OracleXf

open SigabaNeo.Circuit Cslib

/-- `runWith` of the computation underlying an `OptionT` bind. -/
theorem runWith_optionT_bind {n : ℕ} {σ α β : Type}
    (O : Fin n × List Bool → StateT σ PMF (List Bool))
    (x : OptionT (ProbOracleComp (Program.Spec n)) α)
    (g : α → OptionT (ProbOracleComp (Program.Spec n)) β) (st : σ) :
    ProbOracleComp.runWith O (x >>= g).run st =
      (ProbOracleComp.runWith O x.run st).bind fun q => match q.1 with
        | some a => ProbOracleComp.runWith O (g a).run q.2
        | none => PMF.pure (none, q.2) := by
  simp only [OptionT.run_bind, Option.elimM]
  rw [ProbOracleComp.runWith_bind]
  congr 1; funext q; obtain ⟨o, st'⟩ := q
  cases o
  · exact ProbOracleComp.runWith_pure _ _ _
  · rfl

/-- The interpretation against the stateful oracle `O`. -/
noncomputable def φA {n : ℕ} {σ : Type} (O : Fin n × List Bool → StateT σ PMF (List Bool)) :
    FailHom (OptionT (ProbOracleComp (Program.Spec n))) (OptionT (StateT σ PMF)) where
  f x := OptionT.mk fun st => ProbOracleComp.runWith O x.run st
  map_pure a := by
    apply OptionT.ext; funext st
    exact ProbOracleComp.runWith_pure O (some a) st
  map_bind x g := by
    apply OptionT.ext; funext st
    simp only [OptionT.run_mk]
    rw [runWith_optionT_bind]
    simp only [OptionT.run_bind, Option.elimM]
    show _ = (StateT.bind _ _) st
    simp only [StateT.bind, OptionT.run_mk]
    show _ = (ProbOracleComp.runWith O x.run st).bind _
    congr 1; funext q; obtain ⟨o, st'⟩ := q
    cases o <;> rfl
  map_failure := by
    intro α
    apply OptionT.ext; funext st
    exact ProbOracleComp.runWith_pure O (none : Option α) st

theorem φA_run {n : ℕ} {σ α : Type} (O : Fin n × List Bool → StateT σ PMF (List Bool))
    (x : OptionT (ProbOracleComp (Program.Spec n)) α) (st : σ) :
    ((φA O).f x).run.run st = ProbOracleComp.runWith O x.run st := rfl

theorem hom_handler_A (O : Fin 5 × List Bool → StateT SimState PMF (List Bool)) :
    Handler.hom (φA O) Program.handler = HA O := by
  simp only [Handler.hom, HA]
  congr 1
  · funext k
    apply OptionT.ext; funext st
    show ProbOracleComp.runWith O (OptionT.lift (ProbOracleComp.sample (Program.coins k))).run st =
      (OptionT.lift (ProbComp.eval (Program.coins k))).run.map (·, st)
    simp only [OptionT.run_lift, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure]
    show _ = PMF.map _ ((Program.coins k).eval.bind fun a => PMF.pure (some a))
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]
  · funext o ins outs
    simp only [Program.handler]
    rcases h : o.toNat? with _ | i
    · exact (φA O).map_failure
    · dsimp only
      by_cases hi : i < 5
      · simp only [hi, dite_true]
        rw [(φA O).map_bind]
        have hq : (φA O).f (OptionT.lift (ProbOracleComp.query (spec := Program.Spec 5)
            (⟨i, hi⟩, Program.wordOf ins))) = OptionT.lift (O (⟨i, hi⟩, Program.wordOf ins)) := by
          apply OptionT.ext; funext st
          show ProbOracleComp.runWith O (OptionT.lift (ProbOracleComp.query (spec := Program.Spec 5)
            (⟨i, hi⟩, Program.wordOf ins))).run st = _
          simp only [OptionT.run_lift, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query,
            ProbOracleComp.runWith_pure]
          rfl
        rw [hq]
        congr 1
      · simp only [hi, dite_false]
        exact (φA O).map_failure

/-- The interpretation of programs without channels. -/
noncomputable def φB : FailHom (OptionT (ProbOracleComp (Program.Spec 0))) NB where
  f x := OptionT.mk ((ProbOracleComp.runWith (fun q => q.1.elim0) x.run ()).map Prod.fst)
  map_pure a := by
    apply OptionT.ext
    simp only [OptionT.run_mk]
    rw [show (pure a : OptionT (ProbOracleComp (Program.Spec 0)) _).run = pure (some a) from rfl,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl
  map_bind x g := by
    apply OptionT.ext
    simp only [OptionT.run_mk]
    rw [runWith_optionT_bind, runB_bind, PMF.map_bind, OptionT.run_mk, PMF.bind_map]
    congr 1; funext q; obtain ⟨o, ⟨⟩⟩ := q
    cases o
    · simp
    · rfl
  map_failure := by
    intro α
    apply OptionT.ext
    simp only [OptionT.run_mk]
    rw [show (failure : OptionT (ProbOracleComp (Program.Spec 0)) α).run = pure none from rfl,
      ProbOracleComp.runWith_pure, PMF.pure_map]
    rfl

theorem φB_run {α : Type} (x : OptionT (ProbOracleComp (Program.Spec 0)) α) :
    (φB.f x).run = (ProbOracleComp.runWith (fun q => q.1.elim0) x.run ()).map Prod.fst := rfl

theorem hom_handler_B : Handler.hom φB Program.handler = HB := by
  simp only [Handler.hom, HB]
  congr 1
  · funext k
    apply OptionT.ext
    show (ProbOracleComp.runWith _ (OptionT.lift (ProbOracleComp.sample (Program.coins k))).run
      ()).map Prod.fst = (OptionT.lift (ProbComp.eval (Program.coins k))).run
    simp only [OptionT.run_lift, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure]
    show _ = (Program.coins k).eval.bind fun a => PMF.pure (some a)
    simp only [PMF.bind_map, PMF.map_bind, Function.comp_def, PMF.pure_map]
  · funext o ins outs
    simp only [Program.handler]
    rcases h : o.toNat? with _ | i
    · exact φB.map_failure
    · dsimp only
      have hi : ¬ i < 0 := Nat.not_lt_zero i
      simp only [hi, dite_false]
      exact φB.map_failure

end SigabaNeo.Lattices.PKE.Regev.Red
