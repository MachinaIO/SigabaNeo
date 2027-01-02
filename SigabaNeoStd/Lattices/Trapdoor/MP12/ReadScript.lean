import SigabaNeoStd.Lattices.Trapdoor.MP12.WordStream

/-!
# Executing adaptive trials on one fixed tape

The cursor advances by the actual prefix length. Only a tied request
consumes three extra words. A successful trial and a rejected trial
both resume at the first unused word. The proof splits a uniform
tape at those boundaries, also when a request cannot be served.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Stream

open Cslib.Probability
open scoped ENNReal
noncomputable section

variable {α β γ : Type} {ε : ℝ≥0∞} {maxWords : ℕ}

theorem map_pair [Fintype α] [Fintype β] [Nonempty α] [Nonempty β] (f : α → β → γ) :
    (PMF.uniformOfFintype (α × β)).map (Function.uncurry f) =
      (PMF.uniformOfFintype α).bind fun x ↦ (PMF.uniformOfFintype β).map (f x) := by
  rw [← PMF.uniformOfFintype_prod, PMF.map_bind]
  simp only [PMF.map_comp]
  rfl

def cut {n : ℕ} (k : ℕ) (h : k ≤ n) : Words64 n ≃ Words64 k × Words64 (n-k) :=
  ((finCongr (Nat.add_sub_of_le h).symm).arrowCongr (Equiv.refl _)).trans
    (Fin.appendEquiv k (n-k)).symm

theorem map_split {α β γ δ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] (e : α ≃ β × γ) (f : β → γ → δ) :
    (PMF.uniformOfFintype α).map (fun x ↦ f (e x).1 (e x).2) =
      (PMF.uniformOfFintype β).bind fun a ↦ (PMF.uniformOfFintype γ).map (f a) := by
  rw [← map_pair f, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp]
  rfl

def Request.resume (r : Request) (next : ∀ n, Option ℤ → Words64 n → Option α)
    {n : ℕ} (t : Words64 n) : Option α :=
  match r with
  | .now z => next n z t
  | .tie g =>
    if h : n < 3 then none else
      let p := cut 3 (not_lt.mp h) t
      next (n-3) (g p.1) p.2

theorem Request.resume_law (r : Request) (next : ∀ n, Option ℤ → Words64 n → Option α)
    (n : ℕ) :
    (PMF.uniformOfFintype (Words64 n)).map (r.resume next) =
      r.law.bind fun z ↦
        if z.2 = true ∧ n < 3 then PMF.pure none else
          (PMF.uniformOfFintype (Words64 (n - cond z.2 3 0))).map
            (next (n - cond z.2 3 0) z.1) := by
  cases r with
  | now z =>
    rw [show (now z).law = PMF.pure (z, false) from PMF.map_const _ _, PMF.pure_bind]
    rfl
  | tie g =>
    simp only [law, PMF.bind_map, Function.comp_def, result, true_and, Bool.cond_true]
    have he : (tie g).resume next (n := n) = fun t ↦
        if h : n < 3 then none else
          next (n-3) (g (cut 3 (not_lt.mp h) t).1) (cut 3 (not_lt.mp h) t).2 := by
      funext t
      rw [resume]
    rw [he]
    by_cases hn : n < 3
    · simp only [hn, ↓reduceDIte, ↓reduceIte, PMF.bind_const]
      exact PMF.map_const _ _
    · simp only [hn, ↓reduceDIte, ↓reduceIte]
      exact map_split (cut 3 (not_lt.mp hn)) (fun w ↦ next (n-3) (g w))

def Script.readAux : ℕ → {k : ℕ} → {p : Plan α k} → Script ε maxWords p →
    (n : ℕ) → Words64 n → Option α
  | _, _, _, .done x, _, _ => some x
  | 0, _, _, .step _ _, _, _ => none
  | fuel+1, _, _, .step slot rest, n, t =>
    if h : n < slot.words then none else
      let v := cut slot.words (not_lt.mp h) t
      (slot.read v.1).resume (fun m z ↦
        match z with
        | none => readAux fuel (.step slot rest) m
        | some j => readAux fuel (rest j) m) v.2

theorem Script.readAux_law (fuel : ℕ) {k : ℕ} {p : Plan α k} (s : Script ε maxWords p)
    (n : ℕ) :
    (PMF.uniformOfFintype (Words64 n)).map (readAux fuel s n) = s.runAux fuel n := by
  induction fuel generalizing k p s n with
  | zero =>
    cases s <;> exact PMF.map_const _ _
  | succ fuel ih =>
    cases s with
    | done x => exact PMF.map_const _ _
    | step slot rest =>
      rw [runAux_step_succ]
      by_cases h : n < slot.words
      · rw [ite_eq_left h]
        have he : readAux (fuel+1) (.step slot rest) n = fun _ ↦ none := by
          funext t
          rw [readAux, dite_eq_left h]
        rw [he]
        exact PMF.map_const _ _
      · let next := fun m (z : Option ℤ) ↦
          match z with
          | none => readAux fuel (.step slot rest) m
          | some j => readAux fuel (rest j) m
        have he : readAux (fuel+1) (.step slot rest) n = fun t ↦
            (slot.read (cut slot.words (not_lt.mp h) t).1).resume next
              (cut slot.words (not_lt.mp h) t).2 := by
          funext t
          rw [readAux, dite_eq_right h]
        rw [he, ite_eq_right h, map_split (cut slot.words (not_lt.mp h)) (fun w ↦ (slot.read w).resume next),
          Slot.μ, trialLaw, PMF.bind_bind]
        apply congrArg (PMF.bind _)
        funext w
        rw [Request.resume_law]
        apply congrArg (PMF.bind _)
        funext y
        obtain ⟨z, tie⟩ := y
        split
        · rfl
        · cases z <;> exact ih _ _

def Script.read {k : ℕ} {p : Plan α k} (s : Script ε maxWords p) (n : ℕ) :=
  readAux n s n

theorem Script.read_law {k : ℕ} {p : Plan α k} (s : Script ε maxWords p) (n : ℕ) :
    (PMF.uniformOfFintype (Words64 n)).map (s.read n) = s.run n := s.readAux_law _ _

end
end SigabaNeo.Lattices.Trapdoor.MP12.Stream
