import SigabaNeoStd.Lattices.GPU.Trapdoor.Trial
import SigabaNeoStd.Lattices.GPU.Trapdoor.Widths
import SigabaNeoStd.Lattices.Trapdoor.MP12.Bounded
import SigabaNeoStd.Lattices.Trapdoor.MP12.Product

/-!
# Shared trial budgets and independent batches

The white proposal uses 128 coefficients per batch. The redundant high
digits of a gadget column use the same stream as its remaining digits.
The product law keeps failures visible, even when another batch succeeds.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor

open Cslib Cslib.Probability SigabaNeo.Lattices.Trapdoor.MP12
open scoped ENNReal
noncomputable section

namespace Geometric

open SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {α : Type} {k n h : ℕ} {s : ℝ} {pmin : ℝ≥0∞}

/-- Take n accepted, centered scalars, then resume the same tape. -/
def batch (p : Scale s h) : (n : ℕ) → (ZV n → Plan α k) → Plan α (k+n)
  | 0, f => f 0
  | n+1, f => .step (@proposal s 0 h p.ne)
      fun z ↦ batch p n (fun y ↦ f (Fin.cons z y))

theorem batch_models (p : Scale s h) (ha : pmin ≤ rate s 0 h)
    {next : ZV n → Plan α k} {f : ZV n → PMF α}
    (hn : ∀ y, Models (1/2^180) pmin (next y) (f y)) :
    Models (1/2^180) pmin (batch p n next)
      ((vector fun _ : Fin n ↦ scalar p.width 0).bind f) := by
  induction n with
  | zero =>
    have he : (vector fun _ : Fin 0 ↦ scalar p.width 0) = PMF.pure 0 := by
      apply PMF.ext
      intro z
      rw [PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]
      simp [vector_apply]
    rw [he, PMF.pure_bind, batch]
    exact hn _
  | succ n ih =>
    let := p.ne
    rw [batch, vector_cons, PMF.bind_bind]
    apply proposal_step p ha
    intro z
    rw [PMF.bind_map]
    exact ih (fun y ↦ hn (Fin.cons z y))

theorem batch_reach (p : Scale s h) {next : ZV n → Plan α k} {x : α}
    (hx : (batch p n next).Reach x) :
    ∃ y, (∀ i, |(y i:ℝ)| ≤ 16 * h) ∧ (next y).Reach x := by
  induction n with
  | zero => exact ⟨0, fun i ↦ Fin.elim0 i, hx⟩
  | succ n ih =>
    rw [batch] at hx
    cases hx with
    | @step _ _ _ z _ hz hnext =>
      obtain ⟨y, hy, he⟩ := ih hnext
      refine ⟨Fin.cons z y, ?_, he⟩
      intro i
      cases i using Fin.cases with
      | zero =>
        let := p.ne
        simpa using proposal_support hz
      | succ j => simpa using hy j

/-- The complete batch, including the event that its 768 trials ran out. -/
def whiteBatch {b : ℕ} (hb : 2 ≤ b) : PMF (Option (ZV 128)) :=
  (batch (white_scale hb) 128 Plan.done).run 768

theorem whiteBatch_close {b : ℕ} (hb : 2 ≤ b) :
    CloseTo (whiteBatch hb) ((vector fun _ : Fin 128 ↦ scalar (white_scale hb).width 0).map some)
      (1/2^169) := by
  have H := batch_models (n := 128) (next := Plan.done) (f := PMF.pure)
    (white_scale hb) (rate_half (white_scale hb) (white_eq b) 0) Models.done
  rw [PMF.bind_pure] at H
  exact H.white_close

end Geometric

variable {n k a : ℕ} {α : Type}

/-- Fail the product if any of the independent components fails. -/
def together (p : Fin n → PMF (Option α)) : PMF (Option (Fin n → α)) :=
  (vector p).map collect

theorem together_close {p : Fin n → PMF (Option α)} {d : Fin n → PMF α} {δ : ℝ≥0∞}
    (hp : ∀ i, CloseTo (p i) ((d i).map some) δ) :
    CloseTo (together p) ((vector d).map some) (n * δ) := by
  have e := (vector_close hp).map collect
  rw [← vector_map d (fun _ ↦ some), PMF.map_comp] at e
  simpa only [Function.comp_def, collect_some, together] using e

theorem together_support {p : Fin n → PMF (Option α)} {y : Fin n → α}
    (hy : some y ∈ (together p).support) (i : Fin n) : some (y i) ∈ (p i).support := by
  obtain ⟨z, hz, he⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
  unfold collect at he
  split at he
  · cases he
    rw [Option.some_get]
    exact vector_support hz i
  · cases he

/-- Concatenating independent equal-width Gaussian batches changes only
the order of the coordinates. -/
theorem vector_blocks (e : Fin a × Fin n ≃ Fin k) (p : PMF ℤ) :
    (vector fun _ : Fin a ↦ vector fun _ : Fin n ↦ p).map (blocks e) =
      vector fun _ : Fin k ↦ p := by
  apply PMF.ext
  intro z
  obtain ⟨x, rfl⟩ := (blocks e).surjective z
  rw [PMF.map_apply_of_injective _ (blocks e).injective]
  simp only [vector_apply, ← Fintype.prod_prod_type']
  exact Fintype.prod_equiv e _ _ (fun i ↦ by
    change p (x i.1 i.2) = p (Function.uncurry x (e.symm (e i)))
    rw [Equiv.symm_apply_apply]
    rfl)

theorem blocks_apply (e : Fin a × Fin n ≃ Fin k) (x : Fin a → ZV n) (i : Fin k) :
    blocks e x i = x (e.symm i).1 (e.symm i).2 := rfl

end
end SigabaNeo.Lattices.GPU.Trapdoor
