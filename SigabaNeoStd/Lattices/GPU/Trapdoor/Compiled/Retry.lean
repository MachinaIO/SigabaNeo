import SigabaNeoStd.Lattices.GPU.Trapdoor.Run

/-!
# The outer proposal loop of `sample_pre`

`sample_pre` in `cuda/sampler.cuh` launches one proposal at a time and reads its final
status word. It asks for another proposal only after status 4 (`retry`), keeps the proposal
after status 0 and stops with a failure after any other status. Statuses of attempts that the
loop never launches do not exist, so every hypothesis here speaks only about reached indices.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Retry
open SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {α β : Type} {n : ℕ}

/-- The host loop over the final status words. It returns the index of the kept proposal. -/
def loop : (n : ℕ) → (Fin n → ℕ) → Option (Fin n)
  | 0, _ => none
  | n+1, report =>
    if report 0 = 4 then (loop n (Fin.tail report)).map Fin.succ
    else if report 0 = 0 then some 0 else none

/-- One attempt agrees with its status word: accepted, final failure or retry. -/
def Matched (o : Option (Option α)) (x : α) (flag : ℕ) :=
  (o = some (some x) ∧ flag = 0) ∨ (o = some none ∧ flag = 1) ∨ (o = none ∧ flag = 4)

/-- The kept index was launched: every earlier status was a retry and its own status is 0. -/
theorem loop_reached {report : Fin n → ℕ} {i : Fin n} (hi : loop n report = some i) :
    (∀ j < i, report j = 4) ∧ report i = 0 := by
  induction n with
  | zero => exact i.elim0
  | succ n ih =>
    rw [loop] at hi
    split_ifs at hi with h4 h0
    · obtain ⟨k, hk, rfl⟩ := Option.map_eq_some_iff.mp hi
      obtain ⟨hlt, hz⟩ := ih hk
      refine ⟨fun j hj ↦ ?_, hz⟩
      induction j using Fin.cases with
      | zero => exact h4
      | succ j => exact hlt j (Fin.succ_lt_succ_iff.mp hj)
    · cases Option.some.inj hi
      exact ⟨fun j hj ↦ absurd hj (Fin.not_lt_zero j), h0⟩

/-- The status loop selects the value of the reference retry loop. The hypothesis is
required only at indices whose earlier statuses were all retries. -/
theorem loop_eq (f : β → Option (Option α)) (u : Fin n → β) (x : Fin n → α)
    (report : Fin n → ℕ)
    (observed : ∀ i, (∀ j < i, report j = 4) → Matched (f (u i)) (x i) (report i)) :
    (loop n report).map x = (Run.first f n u).join := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [loop, Run.first]
    rcases observed 0 (fun j hj ↦ absurd hj (Fin.not_lt_zero j)) with
      ⟨ho, hf⟩ | ⟨ho, hf⟩ | ⟨ho, hf⟩
    · simp [ho, hf]
    · simp [ho, hf]
    · rw [ho, ite_eq_left_of_eq_true _ _ (eq_true hf), Option.map_map]
      refine ih (Fin.tail u) (Fin.tail x) (Fin.tail report) fun i hi ↦ ?_
      refine observed i.succ fun j hj ↦ ?_
      induction j using Fin.cases with
      | zero => exact hf
      | succ j => exact hi j (Fin.succ_lt_succ_iff.mp hj)

variable {b w : ℕ} {a : Public w} {t : Secret w} (h : Generated b a t)

/-- The 128 proposals of `sample_pre` compute `Run.perturb`. -/
theorem perturb_eq (r : Run.Offline b w) (x : Fin 128 → Generated.Coordinates w)
    (report : Fin 128 → ℕ)
    (observed : ∀ i, (∀ j < i, report j = 4) →
      Matched (Run.proposal h (r i)) (x i) (report i)) :
    Run.perturb h r = (loop 128 report).map x :=
  (loop_eq (Run.proposal h) r x report observed).symm

/-- An accepted perturbation comes from a launched proposal with status 0. -/
theorem perturb_reached (r : Run.Offline b w) (x : Fin 128 → Generated.Coordinates w)
    (report : Fin 128 → ℕ)
    (observed : ∀ i, (∀ j < i, report j = 4) →
      Matched (Run.proposal h (r i)) (x i) (report i))
    {p : Generated.Coordinates w} (hp : Run.perturb h r = some p) :
    ∃ i, loop 128 report = some i ∧ x i = p ∧ (∀ j < i, report j = 4) ∧ report i = 0 ∧
      Run.proposal h (r i) = some (some p) := by
  rw [perturb_eq h r x report observed] at hp
  obtain ⟨i, hi, rfl⟩ := Option.map_eq_some_iff.mp hp
  obtain ⟨hlt, hz⟩ := loop_reached hi
  refine ⟨i, hi, rfl, hlt, hz, ?_⟩
  rcases observed i hlt with ⟨ho, _⟩ | ⟨_, hf⟩ | ⟨_, hf⟩
  · exact ho
  · omega
  · omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Retry
