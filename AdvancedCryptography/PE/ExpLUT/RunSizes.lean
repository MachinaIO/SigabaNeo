import PE.ExpLUT.Circuit

/-!
# The named sizes of a circuit, one definition at a time

`Implementation.sizeEnv` folds the definitions of the named sizes into nested closures, so
unfolding it on a circuit with many sizes re-evaluates shared sizes exponentially often. Here
`sizeEnv_of_lookup`: when every definition only mentions sizes defined before it and no name is
defined twice (`envOK`, decidable), the value of a size is its definition evaluated in the whole
environment. Every equation `env_X` of `PE.ExpLUT.Spec` is one rewrite with it.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo (Size)
open SigabaNeo.Circuit

/-- One step of `Implementation.sizeEnv`. -/
def envStep (κ : ℕ) (env : String → ℕ) (p : String × Size) : String → ℕ :=
  fun y => if y = p.1 then p.2.eval κ env else env y

theorem sizeEnv_eq_foldl (impl : Implementation) (κ : ℕ) :
    impl.sizeEnv κ = impl.sizes.foldl (envStep κ) fun _ => 0 := rfl

/-- Every definition mentions only names defined before it (or in `seen`), and no name is defined
twice or is in `seen`. -/
def envOK : List String → List (String × Size) → Bool
  | _, [] => true
  | seen, (x, d) :: l => !seen.contains x && d.vars.all (seen.contains ·) && envOK (x :: seen) l

theorem foldl_envStep_of_not_mem (κ : ℕ) :
    ∀ (l : List (String × Size)) (env : String → ℕ) (y : String), y ∉ l.map (·.1) →
      l.foldl (envStep κ) env y = env y
  | [], _, _, _ => rfl
  | p :: l, env, y, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.foldl_cons, foldl_envStep_of_not_mem κ l _ y h.2]
    simp [envStep, h.1]

theorem eval_congr (κ : ℕ) (e : Size) (E E' : String → ℕ) (h : ∀ z ∈ e.vars, E z = E' z) :
    e.eval κ E = e.eval κ E' := by
  induction e with
  | const _ => rfl
  | kappa => rfl
  | var x => exact h x (by simp [Size.vars])
  | add a b iha ihb =>
    simp only [Size.vars, List.mem_append] at h
    simp only [Size.eval, iha fun z hz => h z (.inl hz), ihb fun z hz => h z (.inr hz)]
  | mul a b iha ihb =>
    simp only [Size.vars, List.mem_append] at h
    simp only [Size.eval, iha fun z hz => h z (.inl hz), ihb fun z hz => h z (.inr hz)]
  | clog2 a iha | pow2 a iha | nthRoot _ a iha => simp only [Size.eval, iha h]

theorem envOK_fresh : ∀ (seen : List String) (l : List (String × Size)), envOK seen l = true →
    ∀ y ∈ seen, y ∉ l.map (·.1)
  | _, [], _, _, _ => by simp
  | seen, (x, d) :: l, h, y, hy => by
    simp only [envOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h
    simp only [List.map_cons, List.mem_cons, not_or]
    refine ⟨fun e => h.1.1 (e ▸ hy), envOK_fresh (x :: seen) l h.2 y (.tail _ hy)⟩

theorem foldl_envStep_lookup (κ : ℕ) :
    ∀ (seen : List String) (l : List (String × Size)) (env : String → ℕ) (x : String) (d : Size),
      envOK seen l = true → l.lookup x = some d →
      l.foldl (envStep κ) env x = d.eval κ (l.foldl (envStep κ) env)
  | _, [], _, _, _, _, h => by simp at h
  | seen, (y, e) :: l, env, x, d, hok, hl => by
    have hok' := hok
    simp only [envOK, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.all_eq_true, decide_eq_true_eq] at hok'
    rw [List.foldl_cons]
    by_cases hxy : x = y
    · subst hxy
      have hd : e = d := by simpa [List.lookup] using hl
      subst hd
      have hfr := envOK_fresh (x :: seen) l hok'.2
      rw [foldl_envStep_of_not_mem κ l _ x (hfr x (.head _))]
      simp only [envStep, ↓reduceIte]
      refine eval_congr κ e _ _ fun z hz => ?_
      have hzs : z ∈ seen := hok'.1.2 z hz
      rw [foldl_envStep_of_not_mem κ l _ z (hfr z (.tail _ hzs))]
      have : z ≠ x := fun h => hok'.1.1 (h ▸ hzs)
      simp [envStep, this]
    · have hl' : l.lookup x = some d := by
        simpa [List.lookup, show (x == y) = false from beq_false_of_ne hxy] using hl
      exact foldl_envStep_lookup κ (y :: seen) l _ x d hok'.2 hl'

/-- **The value of a named size is its definition**, evaluated in the whole environment. -/
theorem sizeEnv_of_lookup {impl : Implementation} (hok : envOK [] impl.sizes = true) (κ : ℕ)
    {x : String} {d : Size} (hl : impl.sizes.lookup x = some d) :
    impl.sizeEnv κ x = d.eval κ (impl.sizeEnv κ) :=
  foldl_envStep_lookup κ [] impl.sizes _ x d hok hl

/-- The sizes of the ExpLUT circuit are defined in order, each once. -/
theorem envOK_explutCircuit (S : ℕ) : envOK [] (explutCircuit S).sizes = true := by
  have key : ∀ (seen : List String) (l : List (String × Size)),
      envOK seen (l.map fun d => if d.1 = "S" then (d.1, .const S) else d) =
        envOK seen (l.map fun d => if d.1 = "S" then (d.1, .const 0) else d) := by
    intro seen l
    induction l generalizing seen with
    | nil => rfl
    | cons p l ih =>
      obtain ⟨x, e⟩ := p
      by_cases hx : x = "S"
      · simp only [List.map_cons, if_pos hx, envOK, Size.vars, ih]
      · simp only [List.map_cons, if_neg hx, envOK, ih]
  unfold explutCircuit
  rw [key]
  decide +kernel

end AdvancedCryptography.ExpLUT.Arch
