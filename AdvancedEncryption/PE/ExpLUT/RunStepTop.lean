import PE.ExpLUT.RunStepSafe
import SigabaNeoStd.Machines.Graph.Run

/-!
# Programs whose run cannot fail

`nfOpt`: in the monad of `Program.runOracle`, the computations that never fail (`OptionT.lift`).
`program_run_eq_pure`: a program whose body, from the initial store, does not fail and always ends
with the same outputs, has a constant output law. `fits_initStore`: the initial store fits the
buffers.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false

namespace AdvancedEncryption.ExpLUT.Arch

open SigabaNeo SigabaNeo.Graph Cslib

/-- The monad of the runs of programs with `ops` oracle channels. -/
abbrev PM (ops : ℕ) := OptionT (ProbOracleComp (Program.Spec ops))

theorem optionT_lift_pure {ops : ℕ} {α : Type} (a : α) :
    (OptionT.lift (pure a : ProbOracleComp (Program.Spec ops) α) : PM ops α) = pure a := by
  apply OptionT.ext
  simp [OptionT.run_lift]

theorem optionT_lift_bind {ops : ℕ} {α β : Type} (z : ProbOracleComp (Program.Spec ops) α)
    (w : α → ProbOracleComp (Program.Spec ops) β) :
    (OptionT.lift z >>= fun a => OptionT.lift (w a) : PM ops β) = OptionT.lift (z >>= w) := by
  apply OptionT.ext
  simp [OptionT.run_bind, OptionT.run_lift]

/-- The computations that never fail. -/
def nfOpt (ops : ℕ) : NoFail (PM ops) where
  P x := ∃ z, x = OptionT.lift z
  pure' a := ⟨pure a, (optionT_lift_pure a).symm⟩
  bind' x f := by
    rintro ⟨z, rfl⟩ hf
    choose w hw using hf
    refine ⟨z >>= w, ?_⟩
    rw [← optionT_lift_bind]
    congr 1
    funext a
    exact hw a

theorem nfOpt_coins {ops : ℕ} (n : ℕ) : (nfOpt ops).P ((Program.handler (ops := ops)).coins n) :=
  ⟨_, rfl⟩

/-- **A program that cannot fail and always ends with the outputs `outs`.** -/
theorem program_run_eq_pure {impl : Implementation} {alg : String} {a : Algorithm} {κ : ℕ}
    (halg : impl.algorithm? alg = some a) (x : List Bool)
    (hlen : (Program.wordIn (Program.shapes impl κ a.inputs) x).length = a.inputs.length)
    (hfit : impl.inputsFit κ a.inputs
      ((Program.wordIn (Program.shapes impl κ a.inputs) x).map List.toArray) = true)
    (outs : List (Array ℕ))
    (hgood : Good (nfOpt 0) (fun s => a.outputs.mapM (Store.get s) = (pure outs : PM 0 _))
      ((impl.body a).run impl κ Program.handler (impl.sizeEnv κ)
        (impl.initStore κ a.inputs
          ((Program.wordIn (Program.shapes impl κ a.inputs) x).map List.toArray)))) :
    (⟨impl, alg, κ⟩ : Program).run x =
      PMF.pure (Program.wordOf ((outs.map Array.toList).zip
        ((Program.shapes impl κ a.outputs).map (·.2)))) := by
  obtain ⟨y, ⟨z, rfl⟩, hy⟩ := hgood
  simp only [Program.run, Program.runWith, Program.runOracle, halg]
  rw [Implementation.run_of_algorithm? _ _ _ halg]
  simp only [List.length_map, hlen, decide_true, guardM, ite_true, hfit, LawfulFailure.pure_eq,
    pure_bind]
  rw [hy]
  have h1 : ((Subtype.val <$> (OptionT.lift z : PM 0 _)) >>= fun s => a.outputs.mapM (Store.get s)) =
      (OptionT.lift z >>= fun _ => (pure outs : PM 0 _)) := by
    rw [bind_map_left]
    congr 1
    funext v
    exact v.2
  rw [h1]
  have h2 : (OptionT.lift z >>= fun _ => (pure outs : PM 0 _)) =
      OptionT.lift (z >>= fun _ => pure outs) := by
    rw [← optionT_lift_bind]
    simp only [optionT_lift_pure]
  rw [h2, OptionT.run_lift]
  simp only [bind_map_left, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure,
    PMF.bind_pure_comp, PMF.map_bind]
  simp

/-! ### The initial store -/

theorem lookup_initBuffers (impl : Implementation) (κ : ℕ) (b : String) :
    ((impl.buffers.map fun x => (x.name, Array.replicate (x.length.eval κ (impl.sizeEnv κ)) 0)).lookup b) =
      (impl.buffer? b).map fun x => Array.replicate (x.length.eval κ (impl.sizeEnv κ)) 0 := by
  simp only [Implementation.buffer?]
  induction impl.buffers with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons, List.lookup, List.find?_cons]
    by_cases h : b = x.name
    · subst h; simp
    · have h1 : (b == x.name) = false := by simp [h]
      have h2 : (x.name == b) = false := by simp [Ne.symm h]
      simp [h1, h2, ih]

theorem fits_initBuffers (impl : Implementation) (κ : ℕ) :
    Fits impl κ (impl.sizeEnv κ)
      (impl.buffers.map fun x => (x.name, Array.replicate (x.length.eval κ (impl.sizeEnv κ)) 0)) := by
  intro nm b hb
  rw [lookup_initBuffers, hb]
  refine ⟨_, rfl, by simp, fun x hx => ?_⟩
  simp only [Array.toList_replicate, List.mem_replicate] at hx
  rw [hx.2]; exact Nat.two_pow_pos _

theorem fits_put_whole {impl : Implementation} {κ : ℕ} {env : String → ℕ} {s : Store}
    (hs : Fits impl κ env s) {b : String} {buf : Buffer} (hb : impl.buffer? b = some buf)
    {x : Array ℕ} (hx : x.size = buf.length.eval κ env) (hw : ∀ y ∈ x.toList, y < 2 ^ buf.width.eval κ env) :
    Fits impl κ env (s.put b x) := by
  obtain ⟨a, ha, hsz, -⟩ := hs b buf hb
  have h := fits_put impl κ hs hb ha (i := 0) (ys := x.toList) (by simp [hsz, hx]) hw
  rwa [wr_all a _ (by simp [hsz, hx])] at h

theorem fits_foldl_put (impl : Implementation) (κ : ℕ) :
    ∀ (l : List (String × Array ℕ)) (s : Store), Fits impl κ (impl.sizeEnv κ) s →
      (l.all fun (b, x) => match impl.buffer? b with
        | some buf => x.size == buf.length.eval κ (impl.sizeEnv κ) &&
            x.toList.all (· < 2 ^ buf.width.eval κ (impl.sizeEnv κ))
        | none => false) = true →
      Fits impl κ (impl.sizeEnv κ) (l.foldl (fun s (b, x) => s.put b x) s)
  | [], s, hs, _ => hs
  | (b, x) :: l, s, hs, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    rw [List.foldl_cons]
    refine fits_foldl_put impl κ l _ ?_ h.2
    have h1 := h.1
    split at h1
    · rename_i buf hb
      simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at h1
      exact fits_put_whole hs hb h1.1 h1.2
    · simp at h1

/-- **The initial store fits the buffers.** -/
theorem fits_initStore (impl : Implementation) (κ : ℕ) (ins : List String) (xs : List (Array ℕ))
    (hfit : impl.inputsFit κ ins xs = true) :
    Fits impl κ (impl.sizeEnv κ) (impl.initStore κ ins xs) :=
  fits_foldl_put impl κ _ _ (fits_initBuffers impl κ) hfit

end AdvancedEncryption.ExpLUT.Arch
