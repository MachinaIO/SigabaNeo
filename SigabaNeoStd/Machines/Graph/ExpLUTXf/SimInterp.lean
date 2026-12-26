import SigabaNeoStd.Machines.Graph.ExpLUTXf.Sim

/-!
# The trusted handler, interpreted

`Program.runOracle` runs a graph in the monad `OptionT (ProbOracleComp (Program.Spec n))` with the
trusted handler `Program.handler`. Interpreting the oracle computation against a stateful oracle
`O` (`ProbOracleComp.runWith O`) is a map of monads that can fail:

* `φA O` into `NA St = OptionT (StateT St PMF)`, which carries `Program.handler` to `HAof O`
  (`hom_handler_A`);
* `φB` into `NB = OptionT PMF`, for programs without channels, which carries `Program.handler`
  to `HBof` (`hom_handler_B`).

`HAof O` and `HBof` have the coins of `sim_node` (`HAof_coins`). `runWith_eq_of_hom` and
`run_eq_of_hom` carry a whole program's run to these monads.

This is the generic part of `SigabaNeoStd.Examples.Regev.ReductionInterp` and of the first section
of `SigabaNeoStd.Examples.Regev.ReductionAssemble`.
-/

set_option linter.overlappingInstances false

namespace SigabaNeo.Graph.OracleXf

open SigabaNeo.Graph Cslib

/-- The adversary's handler against the stateful oracle `O`: fair coins, and the query of channel
`i < n` answered by `O`, as `Program.handler` under `ProbOracleComp.runWith O`. -/
noncomputable def HAof {n : ℕ} {St : Type} (O : Fin n × List Bool → StateT St PMF (List Bool)) :
    Handler (NA St) where
  coins k := OptionT.mk fun st => (ProbComp.eval (Program.coins k)).map fun c => (some c, st)
  oracle o ins outs :=
    match o.toNat? with
    | some i =>
      if h : i < n then do
        let a ← (OptionT.lift (O (⟨i, h⟩, Program.wordOf ins)) : NA St (List Bool))
        pure (Program.wordIn outs a)
      else failure
    | none => failure

/-- The host's handler: fair coins, and no oracle. -/
noncomputable def HBof : Handler NB where
  coins k := OptionT.lift (ProbComp.eval (Program.coins k))
  oracle _ _ _ := failure

theorem HAof_coins {n : ℕ} {St : Type} (O : Fin n × List Bool → StateT St PMF (List Bool))
    (k : ℕ) : (HAof O).coins k = liftB (HBof.coins k) := by
  apply OptionT.ext; funext st
  show (ProbComp.eval (Program.coins k)).map (fun c => (some c, st)) =
    (OptionT.lift (ProbComp.eval (Program.coins k)) : NB _).run.map (·, st)
  simp only [OptionT.run_lift]
  show _ = PMF.map _ ((Program.coins k).eval.bind fun a => PMF.pure (some a))
  simp only [PMF.map_bind, PMF.pure_map]
  rfl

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

theorem hom_handler_A {n : ℕ} {St : Type} (O : Fin n × List Bool → StateT St PMF (List Bool)) :
    Handler.hom (φA O) Program.handler = HAof O := by
  simp only [Handler.hom, HAof]
  congr 1
  · funext k
    apply OptionT.ext; funext st
    show ProbOracleComp.runWith O (OptionT.lift (ProbOracleComp.sample (Program.coins k))).run st =
      (ProbComp.eval (Program.coins k)).map fun c => (some c, st)
    simp only [OptionT.run_lift, ProbOracleComp.runWith_bind,
      ProbOracleComp.runWith_sample, ProbOracleComp.runWith_pure]
    simp only [PMF.bind_map, Function.comp_def]
    rw [PMF.map]
    rfl
  · funext o ins outs
    simp only [Program.handler]
    rcases h : o.toNat? with _ | i
    · exact (φA O).map_failure
    · dsimp only
      by_cases hi : i < n
      · simp only [hi, dite_true]
        rw [(φA O).map_bind]
        have hq : (φA O).f (OptionT.lift (ProbOracleComp.query (spec := Program.Spec n)
            (⟨i, hi⟩, Program.wordOf ins))) = OptionT.lift (O (⟨i, hi⟩, Program.wordOf ins)) := by
          apply OptionT.ext; funext st
          show ProbOracleComp.runWith O (OptionT.lift (ProbOracleComp.query (spec := Program.Spec n)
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

theorem hom_handler_B : Handler.hom φB Program.handler = HBof := by
  simp only [Handler.hom, HBof]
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

/-! ### Whole programs -/

section Hom

variable {m m' : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  [Monad m'] [Alternative m'] [LawfulMonad m'] [LawfulFailure m'] (φ : FailHom m m')

/-- A map of monads commutes with the run of an algorithm. -/
theorem run_hom_impl (impl : Implementation) (κ : ℕ) (H : Handler m) (alg : String)
    (xs : List (Array ℕ)) : φ.f (impl.run κ H alg xs) = impl.run κ (H.hom φ) alg xs := by
  cases h : impl.algorithm? alg with
  | none =>
    rw [Implementation.run_of_algorithm?_none impl κ H h,
      Implementation.run_of_algorithm?_none impl κ (H.hom φ) h, φ.map_failure]
  | some a =>
    rw [Implementation.run_of_algorithm? impl κ H h, Implementation.run_of_algorithm? impl κ _ h]
    simp only [φ.map_bind, φ.map_guardM, Node.run_hom, φ.map_mapM, φ.map_get]

end Hom

/-- The output word of a run of the algorithm `a`, as `Program.runOracle` reads it. -/
def progOut (impl : Implementation) (κ : ℕ) (a : Algorithm) : Option (List (Array ℕ)) → List Bool
  | some ys => Program.wordOf (ys.map Array.toList |>.zip ((Program.shapes impl κ a.outputs).map (·.2)))
  | none => []

/-- The input arrays of the algorithm `a` on the word `x`, as `Program.runOracle` writes them. -/
def progIns (impl : Implementation) (κ : ℕ) (a : Algorithm) (x : List Bool) : List (Array ℕ) :=
  (Program.wordIn (Program.shapes impl κ a.inputs) x).map List.toArray

/-- The run of a program against a stateful oracle, through a map of monads that interprets
`ProbOracleComp.runWith`. -/
theorem runWith_eq_of_hom {n : ℕ} {σ : Type} (O : Fin n × List Bool → StateT σ PMF (List Bool))
    (P : Program n) {a : Algorithm} (ha : P.graph.algorithm? P.alg = some a) (x : List Bool)
    (s : σ) :
    P.runWith O x s =
      ((P.graph.run P.κ (HAof O) P.alg (progIns P.graph P.κ a x)).run.run s).map
        fun q => (progOut P.graph P.κ a q.1, q.2) := by
  unfold Program.runWith Program.runOracle
  simp only [ha]
  rw [ProbOracleComp.runWith_bind, ← hom_handler_A O, ← run_hom_impl, φA_run]
  rw [PMF.map]
  congr 1
  funext q
  obtain ⟨r, s'⟩ := q
  cases r <;> simp [progOut, ProbOracleComp.runWith_pure]

/-- The run of a program without channels, through `φB`. -/
theorem run_eq_of_hom (P : Program) {a : Algorithm} (ha : P.graph.algorithm? P.alg = some a)
    (x : List Bool) :
    P.run x = ((P.graph.run P.κ HBof P.alg (progIns P.graph P.κ a x)).run).map
      (progOut P.graph P.κ a) := by
  unfold Program.run Program.runWith Program.runOracle
  simp only [ha]
  rw [ProbOracleComp.runWith_bind, ← hom_handler_B, ← run_hom_impl, φB_run, PMF.map_comp, PMF.map,
    PMF.map, PMF.bind_bind]
  congr 1
  funext q
  obtain ⟨r, u⟩ := q
  cases r <;> simp [progOut, ProbOracleComp.runWith_pure]

end SigabaNeo.Graph.OracleXf
