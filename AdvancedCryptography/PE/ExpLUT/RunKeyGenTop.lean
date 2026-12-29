import PE.ExpLUT.RunKeyGenB

/-!
# The output law of a program with one randomized stage

`program_run_eq_law`: a program whose body is `X >>= fun s => B s >>= R`, where `X` and `R` cannot
fail, `R` ends with outputs that depend only on the draws of `B`, and `B` is a randomized stage
`G` followed by a pure update, has the law of `G` mapped to the output word.

`runWith_drawsM`: the law of `drawsM`, as iterated draws of `PMF`s (`drawsP`).
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib

namespace KGB

theorem drawsM_lift {ops : ℕ} (c : ProbOracleComp (Program.Spec ops) (List Bool)) :
    ∀ k, (drawsM (OptionT.lift c : PM ops (List Bool)) k) = OptionT.lift (drawsM c k)
  | 0 => (optionT_lift_pure _).symm
  | k + 1 => by
    rw [drawsM, drawsM, drawsM_lift c k]
    simp only [← optionT_lift_pure, optionT_lift_bind]

/-- `k` draws of the law `p`, the draw `i` at the index `i`. -/
noncomputable def drawsP (p : PMF (List Bool)) : ℕ → PMF (ℕ → List Bool)
  | 0 => PMF.pure fun _ => []
  | k + 1 => (drawsP p k).bind fun g => p.bind fun cs => PMF.pure fun i => if i = k then cs else g i

theorem drawsM_sample {ops : ℕ} (c : ProbComp (List Bool)) :
    ∀ k, drawsM (ProbOracleComp.sample (spec := Program.Spec ops) c) k =
      ProbOracleComp.sample (drawsM c k)
  | 0 => rfl
  | k + 1 => by
    rw [drawsM, drawsM, drawsM_sample c k]
    simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure]

theorem eval_drawsM (c : ProbComp (List Bool)) :
    ∀ k, ProbComp.eval (drawsM c k) = drawsP (ProbComp.eval c) k
  | 0 => rfl
  | k + 1 => by
    rw [drawsM, drawsP, ProbComp.eval_bind, eval_drawsM c k]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure]

/-- **A program with one randomized stage.** -/
theorem program_run_eq_law {impl : Implementation} {alg : String} {a : Algorithm} {κ : ℕ}
    (halg : impl.algorithm? alg = some a) (x : List Bool)
    (hlen : (Program.wordIn (Program.shapes impl κ a.inputs) x).length = a.inputs.length)
    (hfit : impl.inputsFit κ a.inputs
      ((Program.wordIn (Program.shapes impl κ a.inputs) x).map List.toArray) = true)
    {β : Type} (G : ProbComp β) (outs : β → List (Array ℕ))
    {Q : Store → Prop} (X : PM 0 Store) (Bs R : Store → PM 0 Store)
    (hbody : (impl.body a).run impl κ Program.handler (impl.sizeEnv κ)
        (impl.initStore κ a.inputs
          ((Program.wordIn (Program.shapes impl κ a.inputs) x).map List.toArray)) =
      X >>= fun s => Bs s >>= R)
    (hX : Good (nfOpt 0) Q X) (P : β → Store → Prop)
    (hB : ∀ s, Q s → ∃ σ : β → Store, Bs s = (OptionT.lift (ProbOracleComp.sample G) >>= fun b => pure (σ b)) ∧
      ∀ b, P b (σ b))
    (hR : ∀ b s, P b s → Good (nfOpt 0)
      (fun s' => a.outputs.mapM (Store.get s') = (pure (outs b) : PM 0 _)) (R s)) :
    (⟨impl, alg, κ⟩ : Program).run x =
      (ProbComp.eval G).map fun b =>
        Program.wordOf (((outs b).map Array.toList).zip ((Program.shapes impl κ a.outputs).map (·.2))) := by
  obtain ⟨y, ⟨z, rfl⟩, rfl⟩ := hX
  choose σ hσ hP using fun v : {s // Q s} => hB v.1 v.2
  choose w hw using fun (v : {s // Q s}) (b : β) => hR b (σ v b) (hP v b)
  have hw' : ∀ v b, ∃ z', w v b = OptionT.lift z' := fun v b => (hw v b).1
  choose z' hz' using hw'
  have hrun : ((Subtype.val <$> (OptionT.lift z : PM 0 _)) >>= fun s => Bs s >>= R) >>=
      (fun s => a.outputs.mapM (Store.get s)) =
      OptionT.lift (z >>= fun v => ProbOracleComp.sample G >>= fun b => z' v b >>= fun _ => pure (outs b)) := by
    rw [bind_map_left, bind_assoc]
    simp only [← optionT_lift_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [hσ v, bind_assoc, bind_assoc]
    refine congrArg _ (funext fun b => ?_)
    rw [pure_bind, (hw v b).2, hz' v b, bind_map_left]
    refine congrArg _ (funext fun u => ?_)
    rw [optionT_lift_pure]
    exact u.2
  simp only [Program.run, Program.runWith, Program.runOracle, halg]
  rw [Implementation.run_of_algorithm? _ _ _ halg]
  simp only [List.length_map, hlen, decide_true, guardM, ite_true, hfit, LawfulFailure.pure_eq,
    pure_bind]
  rw [hbody, hrun, OptionT.run_lift]
  simp only [bind_assoc, pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    ProbOracleComp.runWith_sample_bind, PMF.map_bind, PMF.pure_map, PMF.bind_const]
  simp only [ProbOracleComp.runWith_sample, PMF.bind_map, Function.comp_def, PMF.bind_const]
  rw [← PMF.bind_pure_comp]
  rfl

end KGB

end AdvancedCryptography.ExpLUT.Arch
