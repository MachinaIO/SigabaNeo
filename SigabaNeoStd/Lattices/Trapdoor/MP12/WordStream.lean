import SigabaNeoStd.Lattices.Trapdoor.MP12.Reserve

/-!
# Adaptive draws from a tape of words

A physical execution of a `Plan` reads machine words from a tape of fixed
length. Every trial of the next scalar reads a number of words fixed in
advance for that trial, and a trial whose comparison is ambiguous reads three
further words to settle it. The number of words read therefore depends on the
outcomes, and the execution fails once the tape cannot pay for the next read.

`Script ε maxWords p` equips every trial of the plan `p` with a `Slot`: a
joint law of the outcome and the flag of an ambiguous comparison, which holds
with probability at most `ε`, and a positive number of words at most
`maxWords`. `Script.run s words` is the law of the execution on a tape of
`words` words.

A tape of `n * maxWords + 3 * t` words pays for `n` trials and `t` ambiguous
comparisons, so the execution is a `Reserve` of the plan with `n` trials
stopping at its `(t + 1)`-th ambiguous comparison (`Script.reserve`). Words
saved by cheaper trials may pay for more than `n` trials. Those executions
still return outputs of the plan (`Script.reach`).
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Stream

open scoped ENNReal
open Cslib.Probability
noncomputable section

variable {α : Type} {ε : ℝ≥0∞} {maxWords : ℕ}

abbrev Words64 (n : ℕ) := Fin n → Fin (2^64)

/-- The decision to read a suffix must be a function of the prefix alone. -/
inductive Request where
  | now (value : Option ℤ)
  | tie (resolve : Words64 3 → Option ℤ)

def Request.result : Request → Words64 3 → Option ℤ × Bool
  | .now z, _ => (z, false)
  | .tie g, v => (g v, true)

/-- The unused suffix has no effect on a direct answer. -/
def Request.law (r : Request) :=
  (PMF.uniformOfFintype (Words64 3)).map r.result

def trialLaw {w : ℕ} (read : Words64 w → Request) :=
  (PMF.uniformOfFintype (Words64 w)).bind fun v ↦ (read v).law

/-- One physical trial of a scalar, including the conditional suffix. -/
structure Slot (ε : ℝ≥0∞) (maxWords : ℕ) (trial : PMF (Option ℤ)) where
  words : ℕ
  positive : 0 < words
  bound : words ≤ maxWords
  read : Words64 words → Request
  proj : (trialLaw read).map Prod.fst = trial
  sparse : (trialLaw read).toOuterMeasure {z | z.2 = true} ≤ ε

abbrev Slot.μ {trial : PMF (Option ℤ)} (slot : Slot ε maxWords trial) := trialLaw slot.read

/-- A plan whose every trial carries its physical `Slot`. -/
inductive Script {α : Type} (ε : ℝ≥0∞) (maxWords : ℕ) : {k : ℕ} → Plan α k → Type
  | done (x : α) : Script ε maxWords (.done x)
  | step {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k} (slot : Slot ε maxWords trial)
      (rest : ∀ z, Script ε maxWords (next z)) : Script ε maxWords (.step trial next)

/-- The execution of a script on a tape of `words` words within `fuel`
trials. A finished script returns its output. Otherwise the trial fails when
the tape is shorter than its slot, and draws the outcome and the flag after
reading the slot. A flagged trial reads three further words and fails when
they are missing. A rejected trial repeats the same draw and an accepted one
continues with the next draw. -/
def Script.runAux : ℕ → {k : ℕ} → {p : Plan α k} → Script ε maxWords p → ℕ → PMF (Option α)
  | _, _, _, .done x, _ => PMF.pure (some x)
  | 0, _, _, .step _ _, _ => PMF.pure none
  | fuel+1, _, _, .step slot rest, words =>
      if words < slot.words then PMF.pure none else
        slot.μ.bind fun z ↦
          if z.2 = true ∧ words - slot.words < 3 then PMF.pure none else
            match z.1 with
            | none => runAux fuel (.step slot rest) (words - slot.words - cond z.2 3 0)
            | some v => runAux fuel (rest v) (words - slot.words - cond z.2 3 0)

/-- The law of the execution of a script on a tape of `words` words. Every
trial reads at least one word, so `words` trials exhaust the tape. -/
def Script.run {k : ℕ} {p : Plan α k} (s : Script ε maxWords p) (words : ℕ) : PMF (Option α) :=
  s.runAux words words

@[simp] theorem Script.runAux_done (x : α) (fuel words : ℕ) :
    (Script.done x : Script ε maxWords _).runAux fuel words = PMF.pure (some x) := by
  cases fuel <;> rfl

@[simp] theorem Script.run_done (x : α) (words : ℕ) :
    (Script.done x : Script ε maxWords _).run words = PMF.pure (some x) :=
  Script.runAux_done x words words

@[simp] theorem Script.runAux_step_zero {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k}
    (slot : Slot ε maxWords trial) (rest : ∀ z, Script ε maxWords (next z)) (words : ℕ) :
    (Script.step slot rest).runAux 0 words = PMF.pure none := rfl

theorem Script.runAux_step_succ {k : ℕ} {trial : PMF (Option ℤ)} {next : ℤ → Plan α k}
    (slot : Slot ε maxWords trial) (rest : ∀ z, Script ε maxWords (next z)) (fuel words : ℕ) :
    (Script.step slot rest).runAux (fuel+1) words =
      if words < slot.words then PMF.pure none else
        slot.μ.bind fun z ↦
          if z.2 = true ∧ words - slot.words < 3 then PMF.pure none else
            match z.1 with
            | none => (Script.step slot rest).runAux fuel (words - slot.words - cond z.2 3 0)
            | some v => (rest v).runAux fuel (words - slot.words - cond z.2 3 0) := rfl

/-- Every output of an execution within `fuel` trials is an output of the plan. -/
theorem Script.runAux_reach {k : ℕ} {p : Plan α k} (s : Script ε maxWords p) (fuel words : ℕ)
    {x : α} (hx : some x ∈ (s.runAux fuel words).support) : p.Reach x := by
  induction fuel generalizing k p s words with
  | zero =>
    cases s with
    | done y =>
      rw [runAux_done, PMF.support_pure, Set.mem_singleton_iff, Option.some_inj] at hx
      exact hx ▸ .done y
    | step slot rest => simp at hx
  | succ fuel ih =>
    cases s with
    | done y =>
      rw [runAux_done, PMF.support_pure, Set.mem_singleton_iff, Option.some_inj] at hx
      exact hx ▸ .done y
    | step slot rest =>
      rw [runAux_step_succ] at hx
      split_ifs at hx with h1
      · simp at hx
      · rw [PMF.mem_support_bind_iff] at hx
        obtain ⟨⟨o, b⟩, hz, hx⟩ := hx
        dsimp only at hx
        split_ifs at hx with h2
        · simp at hx
        · cases o with
          | none => exact ih _ _ hx
          | some v =>
            refine .step ?_ (ih _ _ hx)
            rw [← slot.proj, PMF.support_map]
            exact ⟨(some v, b), hz, rfl⟩

/-- Every output of an execution is an output of the plan, on a tape of any
length. -/
theorem Script.reach {k : ℕ} {p : Plan α k} (s : Script ε maxWords p) (words : ℕ) {x : α}
    (hx : some x ∈ (s.run words).support) : p.Reach x :=
  s.runAux_reach words words hx

/-- The execution within `fuel ≥ words` trials on a tape paying for `n`
trials and `t` ambiguous comparisons. -/
theorem Script.runAux_reserve (fuel : ℕ) {k : ℕ} {p : Plan α k} (s : Script ε maxWords p)
    {words n t : ℕ} (hf : words ≤ fuel) (h : n * maxWords + 3 * t ≤ words) :
    Reserve ε p n (t+1) (s.runAux fuel words) := by
  induction fuel generalizing k p s words n t with
  | zero =>
    cases s with
    | done x => exact runAux_done (ε := ε) (maxWords := maxWords) x 0 words ▸ .done x n (t+1)
    | step slot rest =>
      cases n with
      | zero => exact .extra (t+1) fun x hx ↦ runAux_reach _ _ _ hx
      | succ n =>
        have hp := slot.positive
        have hb := slot.bound
        rw [Nat.add_one_mul] at h
        omega
  | succ fuel ih =>
    cases s with
    | done x =>
      exact runAux_done (ε := ε) (maxWords := maxWords) x (fuel+1) words ▸ .done x n (t+1)
    | step slot rest =>
      cases n with
      | zero => exact .extra (t+1) fun x hx ↦ runAux_reach _ _ _ hx
      | succ n =>
        have hp := slot.positive
        have hb := slot.bound
        rw [Nat.add_one_mul] at h
        rw [runAux_step_succ, ite_eq_right (by omega)]
        refine .step slot.μ slot.proj slot.sparse _ ?_ ?_
        · intro b hz
          cases b with
          | false =>
            exact ih (Script.step slot rest) (words := words - slot.words - 0) (n := n) (t := t)
              (by omega) (by omega)
          | true =>
            cases t with
            | zero =>
              refine .cap _ n fun x hx ↦ ?_
              dsimp only at hx
              split_ifs at hx with h3
              · simp at hx
              · exact runAux_reach _ _ _ hx
            | succ t =>
              have h3 : ¬(true = true ∧ words - slot.words < 3) := by
                rintro ⟨-, h3⟩
                omega
              dsimp only
              rw [ite_eq_right h3]
              exact ih (Script.step slot rest) (words := words - slot.words - 3) (n := n)
                (t := t) (by omega) (by omega)
        · intro w b hz
          cases b with
          | false =>
            exact ih (rest w) (words := words - slot.words - 0) (n := n) (t := t)
              (by omega) (by omega)
          | true =>
            cases t with
            | zero =>
              refine .cap _ n fun x hx ↦ ?_
              dsimp only at hx
              split_ifs at hx with h3
              · simp at hx
              · exact runAux_reach _ _ _ hx
            | succ t =>
              have h3 : ¬(true = true ∧ words - slot.words < 3) := by
                rintro ⟨-, h3⟩
                omega
              dsimp only
              rw [ite_eq_right h3]
              exact ih (rest w) (words := words - slot.words - 3) (n := n) (t := t)
                (by omega) (by omega)

/-- **A tape of words.** On a tape paying for `n` trials of at most
`maxWords` words and for the three further words of `t` ambiguous
comparisons, the execution of a script is a physical execution of its plan
with `n` trials stopping at its `(t + 1)`-th ambiguous comparison. -/
theorem Script.reserve {k : ℕ} {p : Plan α k} (s : Script ε maxWords p) {words n t : ℕ}
    (h : n * maxWords + 3 * t ≤ words) : Reserve ε p n (t+1) (s.run words) :=
  s.runAux_reserve words le_rfl h

end
end SigabaNeo.Lattices.Trapdoor.MP12.Stream
