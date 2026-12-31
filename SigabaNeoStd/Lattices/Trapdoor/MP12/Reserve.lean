import SigabaNeoStd.Lattices.Trapdoor.MP12.Stream

/-!
# Reserve tape slots for ambiguous comparisons

A physical execution of a `Plan` reads its uniform scalar proposals from a
tape of fixed length. A comparison against a truncated proposal can be
ambiguous, and each ambiguous comparison of the execution costs it one extra
slot. With a reserve of `t - 1` extra slots the execution stops at its `t`-th
ambiguous comparison.

`Reserve ε p n t d` witnesses such an execution `d` of the plan `p` with at
least `n` trials available: every trial is ambiguous with probability at most
`ε`, and the execution is constrained until its `t`-th ambiguous comparison
or until the `n` trials are spent. From then on it may stop or continue in
any way that returns outputs of the plan. Its outputs are outputs of the plan
(`Reserve.reach`), and it is within `(n * ε) ^ t` of the run `p.run n` on the
events without failure, so closeness of the run to an ideal law carries over
with that extra error (`Reserve.close`).
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Stream

open scoped ENNReal
open Cslib.Probability
noncomputable section

variable {α : Type}

/-- `Reserve ε p n t d`: `d` is a physical execution of the plan `p` with at
least `n` trials available that stops at its `t`-th ambiguous comparison.

* `done`: a finished plan returns its output.
* `cap`: with no ambiguous comparison left the execution is arbitrary, as
  long as its outputs are outputs of the plan.
* `extra`: beyond the `n` trials the execution is arbitrary, as long as its
  outputs are outputs of the plan.
* `step`: one trial `μ` of the next scalar, paired with the flag of an
  ambiguous comparison, which holds with probability at most `ε`. A rejected
  trial repeats the draw and an accepted one continues with the next draw. A
  flagged trial uses up one of the `t + 1` ambiguous comparisons.
* `pad`: one further slot `θ` read after the last draw, which never changes
  the output but may be flagged, again with probability at most `ε`. -/
inductive Reserve {α : Type} (ε : ℝ≥0∞) : {k : ℕ} → Plan α k → ℕ → ℕ → PMF (Option α) → Prop
  | done (x : α) (n t : ℕ) : Reserve ε (.done x) n t (PMF.pure (some x))
  | cap {k : ℕ} (p : Plan α k) (n : ℕ) {d : PMF (Option α)}
      (hd : ∀ x, some x ∈ d.support → p.Reach x) : Reserve ε p n 0 d
  | extra {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k} (t : ℕ) {d : PMF (Option α)}
      (hd : ∀ x, some x ∈ d.support → (Plan.step trial next).Reach x) :
      Reserve ε (.step trial next) 0 t d
  | step {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k} {n t : ℕ}
      (μ : PMF (Option ℤ × Bool)) (hμ : μ.map Prod.fst = trial)
      (hε : μ.toOuterMeasure {z | z.2 = true} ≤ ε) (d : Option ℤ × Bool → PMF (Option α))
      (hn : ∀ b, (none, b) ∈ μ.support →
        Reserve ε (.step trial next) n (if b then t else t+1) (d (none, b)))
      (hs : ∀ w b, (some w, b) ∈ μ.support →
        Reserve ε (next w) n (if b then t else t+1) (d (some w, b))) :
      Reserve ε (.step trial next) (n+1) (t+1) (μ.bind d)
  | pad {x : α} {n t : ℕ} (θ : PMF Bool) (hε : θ true ≤ ε) (d : Bool → PMF (Option α))
      (h : ∀ b, b ∈ θ.support → Reserve ε (.done x) n (if b then t else t+1) (d b)) :
      Reserve ε (.done x) (n+1) (t+1) (θ.bind d)

/-- Every output of a physical execution is an output of its plan. -/
theorem Reserve.reach {ε : ℝ≥0∞} {k : ℕ} {p : Plan α k} {n t : ℕ} {d : PMF (Option α)}
    (h : Reserve ε p n t d) {x : α} (hx : some x ∈ d.support) : p.Reach x := by
  induction h with
  | done y n t =>
    rw [PMF.support_pure, Set.mem_singleton_iff, Option.some_inj] at hx
    exact hx ▸ .done y
  | cap p n hd => exact hd x hx
  | extra t hd => exact hd x hx
  | step μ hμ hε d hn hs ihn ihs =>
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨⟨o, b⟩, hz, hx⟩ := hx
    cases o with
    | none => exact ihn b hz hx
    | some w =>
      refine .step ?_ (ihs w b hz hx)
      rw [← hμ, PMF.support_map]
      exact ⟨(some w, b), hz, rfl⟩
  | pad θ hε d h ih =>
    rw [PMF.mem_support_bind_iff] at hx
    obtain ⟨b, hb, hx⟩ := hx
    exact ih b hb hx

/-- One flagged trial. If the flag `tie` holds with probability at most `ε`
and the continuation after `z` loses at most `(n * ε) ^ t` when flagged and
`(n * ε) ^ (t + 1)` otherwise, the mixture loses at most
`((n + 1) * ε) ^ (t + 1)`. -/
theorem tie_sum_le {β : Type} (μ : PMF β) (tie : β → Bool) {ε : ℝ≥0∞}
    (hε : μ.toOuterMeasure {z | tie z = true} ≤ ε) (n t : ℕ) {f g : β → ℝ≥0∞}
    (h : ∀ z ∈ μ.support, f z ≤ g z + ((n:ℝ≥0∞) * ε) ^ (if tie z then t else t+1)) :
    ∑' z, μ z * f z ≤ ∑' z, μ z * g z + (((n+1 : ℕ) : ℝ≥0∞) * ε) ^ (t+1) := by
  have h1 : ∀ z, μ z * f z ≤ μ z * g z +
      (({z | tie z = true} : Set β).indicator μ z * ((n:ℝ≥0∞) * ε) ^ t +
        μ z * ((n:ℝ≥0∞) * ε) ^ (t+1)) := by
    intro z
    by_cases hz : μ z = 0
    · simp [hz]
    · have hf := h z ((PMF.mem_support_iff _ _).2 hz)
      cases ht : tie z with
      | false =>
        rw [ht] at hf
        calc μ z * f z ≤ μ z * (g z + ((n:ℝ≥0∞) * ε) ^ (t+1)) := by
              gcongr
              simpa using hf
          _ = μ z * g z + μ z * ((n:ℝ≥0∞) * ε) ^ (t+1) := mul_add _ _ _
          _ ≤ _ := by
              gcongr
              exact le_add_self
      | true =>
        rw [ht] at hf
        have hi : ({z | tie z = true} : Set β).indicator μ z = μ z :=
          Set.indicator_of_mem (by simpa using ht) _
        rw [hi]
        calc μ z * f z ≤ μ z * (g z + ((n:ℝ≥0∞) * ε) ^ t) := by
              gcongr
              simpa using hf
          _ = μ z * g z + μ z * ((n:ℝ≥0∞) * ε) ^ t := mul_add _ _ _
          _ ≤ _ := by
              gcongr
              exact le_self_add
  calc ∑' z, μ z * f z
      ≤ ∑' z, (μ z * g z +
          (({z | tie z = true} : Set β).indicator μ z * ((n:ℝ≥0∞) * ε) ^ t +
            μ z * ((n:ℝ≥0∞) * ε) ^ (t+1))) := tsum_le_tsum h1
    _ = ∑' z, μ z * g z + (μ.toOuterMeasure {z | tie z = true} * ((n:ℝ≥0∞) * ε) ^ t +
          ((n:ℝ≥0∞) * ε) ^ (t+1)) := by
        rw [tsum_add, tsum_add, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right,
          μ.tsum_coe, one_mul, PMF.toOuterMeasure_apply]
    _ ≤ ∑' z, μ z * g z + (ε * ((n:ℝ≥0∞) * ε) ^ t + ((n:ℝ≥0∞) * ε) ^ (t+1)) := by gcongr
    _ = ∑' z, μ z * g z + ((n:ℝ≥0∞) + 1) * ε * ((n:ℝ≥0∞) * ε) ^ t := by ring
    _ ≤ ∑' z, μ z * g z + ((n:ℝ≥0∞) + 1) * ε * (((n:ℝ≥0∞) + 1) * ε) ^ t := by
        gcongr
        exact le_self_add
    _ = ∑' z, μ z * g z + (((n+1 : ℕ) : ℝ≥0∞) * ε) ^ (t+1) := by
        push_cast
        ring

/-- On events without failure the run of a plan exceeds a physical execution
by at most `(n * ε) ^ t`, the probability of `t` ambiguous comparisons among
`n` trials. -/
theorem Reserve.run_le {ε : ℝ≥0∞} {k : ℕ} {p : Plan α k} {n t : ℕ} {d : PMF (Option α)}
    (h : Reserve ε p n t d) {event : Set (Option α)} (he : none ∉ event) :
    (p.run n).toOuterMeasure event ≤ d.toOuterMeasure event + ((n:ℝ≥0∞) * ε) ^ t := by
  induction h with
  | done y n t =>
    rw [Plan.run_done]
    exact le_self_add
  | cap p n hd =>
    rw [pow_zero]
    exact (PMF.toOuterMeasure_le_one _ _).trans le_add_self
  | extra t hd =>
    rw [Plan.run_step_zero, PMF.toOuterMeasure_pure_apply]
    simp [he]
  | @step k trial next n t μ hμ hε d hn hs ihn ihs =>
    subst hμ
    rw [Plan.run_step_succ, PMF.bind_map, PMF.toOuterMeasure_bind_apply,
      PMF.toOuterMeasure_bind_apply]
    refine tie_sum_le μ (fun z ↦ z.2) hε n t ?_
    rintro ⟨o, b⟩ hz
    cases o with
    | none => exact ihn b hz
    | some w => exact ihs w b hz
  | @pad y n t θ hε d h ih =>
    have hθ : θ.toOuterMeasure {b | b = true} ≤ ε := by
      rw [Set.ofPred_eq_eq_singleton, PMF.toOuterMeasure_apply_singleton]
      exact hε
    have hb := tie_sum_le θ (fun b ↦ b) hθ n t
      (f := fun _ ↦ (PMF.pure (some y)).toOuterMeasure event)
      (g := fun b ↦ (d b).toOuterMeasure event) (fun b hb ↦ by
        have := ih b hb
        rwa [Plan.run_done] at this)
    rw [ENNReal.tsum_mul_right, θ.tsum_coe, one_mul] at hb
    rw [Plan.run_done, PMF.toOuterMeasure_bind_apply]
    exact hb

/-- An ideal law never fails, so failure can be removed from any event. -/
theorem map_some_diff_none (law : PMF α) (event : Set (Option α)) :
    (law.map some).toOuterMeasure event = (law.map some).toOuterMeasure (event \ {none}) := by
  rw [PMF.toOuterMeasure_map_apply, PMF.toOuterMeasure_map_apply]
  congr 1
  ext x
  simp

/-- **The reserve of tape slots.** If the run of a plan under `n` trials is
within `δ` of an ideal law, a physical execution stopping at its `t`-th
ambiguous comparison is within `δ + (n * ε) ^ t` of it. -/
theorem Reserve.close {ε : ℝ≥0∞} {k : ℕ} {p : Plan α k} {n t : ℕ} {d : PMF (Option α)}
    (h : Reserve ε p n t d) {law : PMF α} {δ : ℝ≥0∞}
    (hc : CloseTo (p.run n) (law.map some) δ) :
    CloseTo d (law.map some) (δ + ((n:ℝ≥0∞) * ε) ^ t) :=
  CloseTo.symm fun event ↦ by
    calc (law.map some).toOuterMeasure event
        = (law.map some).toOuterMeasure (event \ {none}) := map_some_diff_none law event
      _ ≤ (p.run n).toOuterMeasure (event \ {none}) + δ := hc.symm _
      _ ≤ d.toOuterMeasure (event \ {none}) + ((n:ℝ≥0∞) * ε) ^ t + δ := by
          gcongr
          exact h.run_le (by simp)
      _ ≤ d.toOuterMeasure event + ((n:ℝ≥0∞) * ε) ^ t + δ := by
          gcongr
          exact Set.sdiff_subset
      _ = d.toOuterMeasure event + (δ + ((n:ℝ≥0∞) * ε) ^ t) := by ring

/-- The run of a plan is the physical execution without ambiguous comparisons. -/
theorem Reserve.of_run (ε : ℝ≥0∞) {k : ℕ} (p : Plan α k) (n t : ℕ) :
    Reserve ε p n (t+1) (p.run n) := by
  induction n generalizing k p with
  | zero =>
    cases p with
    | done x => exact Plan.run_done x 0 ▸ .done x 0 (t+1)
    | step trial next => exact .extra (t+1) fun x hx ↦ by simp at hx
  | succ n ih =>
    cases p with
    | done x => exact Plan.run_done x (n+1) ▸ .done x (n+1) (t+1)
    | step trial next =>
      have hrun : (Plan.step trial next).run (n+1) =
          (trial.map fun o ↦ (o, false)).bind fun z ↦
            match z.1 with
            | none => (Plan.step trial next).run n
            | some w => (next w).run n := by
        rw [Plan.run_step_succ, PMF.bind_map]
        rfl
      have hfalse : ∀ o b, (o, b) ∈ (trial.map fun o ↦ (o, false)).support → b = false := by
        intro o b hz
        rw [PMF.support_map] at hz
        obtain ⟨o', -, ho⟩ := hz
        exact (congrArg Prod.snd ho).symm
      rw [hrun]
      refine .step _ ?_ ?_ _ ?_ ?_
      · rw [PMF.map_comp]
        exact PMF.map_id trial
      · rw [PMF.toOuterMeasure_map_apply]
        simp
      · intro b hb
        rw [hfalse _ _ hb]
        exact ih _
      · intro w b hb
        rw [hfalse _ _ hb]
        exact ih _

end
end SigabaNeo.Lattices.Trapdoor.MP12.Stream
