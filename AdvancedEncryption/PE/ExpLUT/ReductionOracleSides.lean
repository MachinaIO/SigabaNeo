import PE.ExpLUT.ReductionOracleRead
import SigabaNeoStd.Examples.Regev.ReductionOracleSides

/-!
# The replaced oracle nodes: the adversary's side of an oracle node

The run of an oracle node of the adversary against the handler `HA` of the experiment's oracle
(`run_A_ch`, `run_A_bad`), split at the reads of the input regions (`rdA`). As in the Regev
reduction (`SigabaNeoStd.Examples.Regev.ReductionOracleSides`), with the state of the experiment
`St κ`.
-/

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Cslib
open SigabaNeo.Examples.Regev.Red.OracleProof (WR shOut reads_eq length_wordIn')

/-- A computation of the reduction, seen in the adversary's monad: the state is untouched. -/
def liftA {κ : ℕ} {α : Type} (y : NB α) : NA κ α :=
  OptionT.mk fun st => y.run.map (·, st)

theorem run_liftA {κ : ℕ} {α : Type} (y : NB α) (st : St κ) :
    (liftA y : NA κ α).run.run st = y.run.map (·, st) := rfl

/-- `liftA` as a map of monads that can fail. -/
def ψA (κ : ℕ) : FailHom NB (NA κ) where
  f := liftA
  map_pure a := by
    apply OptionT.ext; funext st
    show (PMF.pure (some a)).map (·, st) = PMF.pure (some a, st)
    simp
  map_bind x g := by
    apply OptionT.ext; funext st
    simp only [liftA, OptionT.run_bind, OptionT.run_mk]
    simp only [Option.elimM]
    show PMF.map _ (x.run >>= _) = (StateT.bind _ _) st
    simp only [StateT.bind]
    show PMF.map _ (x.run.bind _) = (PMF.map _ x.run).bind _
    rw [PMF.map_bind, PMF.bind_map]
    congr 1; funext o
    cases o
    · show PMF.map _ (PMF.pure none) = PMF.pure (none, st)
      simp
    · rfl
  map_failure := by
    intro α
    apply OptionT.ext; funext st
    show (PMF.pure none).map (·, st) = PMF.pure (none, st)
    simp

theorem runA_bind {κ : ℕ} {α β : Type} (x : NA κ α) (f : α → NA κ β) (st : St κ) :
    (x >>= f).run.run st = (x.run.run st).bind fun q => match q.1 with
      | some a => (f a).run.run q.2
      | none => PMF.pure (none, q.2) := by
  simp only [OptionT.run_bind, Option.elimM]
  show (x.run.run st).bind _ = _
  congr 1; funext q; obtain ⟨o, st'⟩ := q; cases o <;> rfl

theorem runA_lift_bind {κ : ℕ} {α β : Type} (u : StateT (St κ) PMF α) (g : α → NA κ β)
    (st : St κ) :
    ((OptionT.lift u : NA κ α) >>= g).run.run st = (u st).bind fun q => (g q.1).run.run q.2 := by
  rw [runA_bind]
  show ((u st).bind fun q => PMF.pure (some q.1, q.2)).bind _ = _
  rw [PMF.bind_bind]
  simp [PMF.pure_bind]

theorem rdA_eq (A : Implementation) (kA : ℕ) :
    rdA A kA = SigabaNeo.Examples.Regev.Red.OracleProof.rdA A kA := rfl

theorem run_oracle_A (A : Implementation) (kA : ℕ) {κ : ℕ} (H : Handler (NA κ)) (o : String)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run A kA H (.oracle o ins outs) env s =
      liftA (ins.mapM (rdA A kA env s)) >>= fun xs => H.oracle o xs (shOut A kA env outs) >>=
        fun ys => liftA (guardM (ys.length = outs.length) >>= fun _ =>
          (outs.zip ys).foldlM (fun s ((r, c), y) => do
            guardM (y.length = c.eval kA env)
            writeRef A kA s env r y) s) := by
  rw [Node.run_oracle, ← bind_pure (ins.mapM (rdA A kA env s)), rdA_eq, ← reads_eq]
  have hf : ∀ {α : Type} (x : NB α), (liftA x : NA κ α) = (ψA κ).f x := fun _ => rfl
  simp only [hf, (ψA κ).map_bind, (ψA κ).map_mapM, (ψA κ).map_readRef, (ψA κ).map_pureM,
    (ψA κ).map_guardM, (ψA κ).map_foldlM, (ψA κ).map_writeRef, bind_assoc, pure_bind]
  rfl

theorem run_A_ch (A : Implementation) (kA : ℕ) {κ : ℕ}
    (O : Fin 3 × List Bool → StateT (St κ) PMF (List Bool))
    (o : String) (i : ℕ) (hi : i < 3) (ho : o.toNat? = some i)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run A kA (HA O) (.oracle o ins outs) env s =
      liftA (ins.mapM (rdA A kA env s)) >>= fun xs =>
        (OptionT.lift (O (⟨i, hi⟩, Program.wordOf xs)) : NA κ (List Bool)) >>= fun ans =>
          liftA (WR A kA env outs s ans) := by
  rw [run_oracle_A]
  congr 1; funext xs
  simp only [HA, ho, dif_pos hi, bind_assoc, pure_bind]
  congr 1; funext ans
  rw [length_wordIn', shOut, List.length_map]
  simp [WR, shOut]

theorem run_A_bad (A : Implementation) (kA : ℕ) {κ : ℕ}
    (O : Fin 3 × List Bool → StateT (St κ) PMF (List Bool))
    (o : String) (ho : ∀ i, o.toNat? = some i → 3 ≤ i)
    (ins outs : List (Ref × Size)) (env : String → ℕ) (s : Store) :
    Node.run A kA (HA O) (.oracle o ins outs) env s =
      liftA (ins.mapM (rdA A kA env s)) >>= fun _ => failure := by
  rw [run_oracle_A]
  congr 1; funext xs
  have : (HA O).oracle o xs (shOut A kA env outs) = failure := by
    simp only [HA]
    split
    · rename_i i hi; rw [dif_neg (by have := ho i hi; omega)]
    · rfl
  rw [this, failure_bind]

end AdvancedEncryption.ExpLUT.Red.Oracle

end
