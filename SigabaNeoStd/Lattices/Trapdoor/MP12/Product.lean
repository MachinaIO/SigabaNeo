import SigabaNeoStd.Lattices.Trapdoor.MP12.Vector
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-!
# Product laws for finite tapes and countably supported draws

A scalar implementation may have finite support in an infinite output type.
The distance bound is linear in the number of coordinates and applies before
reduction to a residue ring.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12

open scoped ENNReal
noncomputable section

open Cslib.Probability

variable {α β : Type} {n : ℕ}

theorem vector_cons (p : Fin (n+1) → PMF α) :
    vector p = (p 0).bind fun x ↦ (vector fun i : Fin n ↦ p i.succ).map (Fin.cons x) := by
  apply PMF.ext
  intro z
  obtain ⟨⟨x,y⟩,rfl⟩ := (Fin.consEquiv fun _ : Fin (n+1) ↦ α).surjective z
  simp only [Fin.consEquiv, Equiv.coe_fn_mk]
  rw [vector_apply, Fin.prod_univ_succ, Fin.cons_zero, PMF.bind_apply, tsum_eq_single x]
  · have hi : Function.Injective (@Fin.cons n (fun _ ↦ α) x) := by
      intro u v he
      exact congrArg Prod.snd ((Fin.consEquiv fun _ : Fin (n+1) ↦ α).injective
        (show (Fin.consEquiv _ (x,u)) = Fin.consEquiv _ (x,v) from he))
    rw [PMF.map_apply_of_injective _ hi, vector_apply]
    simp only [Fin.cons_succ]
  · intro a ha
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr, mul_zero]
    intro v
    rw [ite_eq_right]
    intro he
    exact ha (by simpa using (congrFun he 0).symm)

theorem vector_map (p : Fin n → PMF α) (f : Fin n → α → β) :
    (vector p).map (fun z i ↦ f i (z i)) = vector fun i ↦ (p i).map (f i) := by
  induction n with
  | zero =>
    rw [show (fun (z : Fin 0 → α) i ↦ f i (z i)) = Function.const _ (Fin.elim0 : Fin 0 → β)
      from funext fun _ ↦ Subsingleton.elim _ _, PMF.map_const]
    apply PMF.ext
    intro z
    rw [PMF.pure_apply, ite_eq_left (Subsingleton.elim _ _)]
    simp [vector_apply]
  | succ n ih =>
    rw [vector_cons, PMF.map_bind, vector_cons (fun i ↦ (p i).map (f i)), PMF.bind_map]
    congr 1
    funext x
    dsimp only [Function.comp_apply]
    rw [← ih, PMF.map_comp, PMF.map_comp]
    congr 1
    funext z j
    cases j using Fin.cases <;> simp

theorem vector_close {p q : Fin n → PMF α} {e : ℝ≥0∞} (h : ∀ i, CloseTo (p i) (q i) e) :
    CloseTo (vector p) (vector q) (n*e) := by
  induction n with
  | zero =>
    have he : p = q := Subsingleton.elim _ _
    rw [he, Nat.cast_zero, zero_mul]
    exact CloseTo.refl _
  | succ n ih =>
    rw [vector_cons, vector_cons q, Nat.cast_succ, add_mul, one_mul, add_comm _ e]
    let cat (x : α) : (Fin n → α) → Fin (n+1) → α := @Fin.cons n (fun _ ↦ α) x
    have ih' := ih (p := fun i ↦ p i.succ) (q := fun i ↦ q i.succ) (fun i ↦ h i.succ)
    have hp := (h 0).bind_left (fun x ↦ (vector fun i : Fin n ↦ p i.succ).map (cat x))
    have hq := CloseTo.bind_right (q 0)
      (f := fun x ↦ (vector fun i : Fin n ↦ p i.succ).map (cat x))
      (g := fun x ↦ (vector fun i : Fin n ↦ q i.succ).map (cat x))
      (ε := n*e) (fun x _ ↦ ih'.map (cat x))
    exact hp.trans hq

theorem vector_support {p : Fin n → PMF α} {z : Fin n → α} (hz : z ∈ (vector p).support)
    (i : Fin n) : z i ∈ (p i).support := by
  rw [PMF.mem_support_iff, vector_apply] at hz
  exact (PMF.mem_support_iff _ _).mpr fun e ↦ hz (Finset.prod_eq_zero (Finset.mem_univ i) e)

theorem vector_pi [Finite α] (p : Fin n → PMF α) : vector p = PMF.pi p :=
  PMF.ext fun x ↦ by rw [vector_apply, PMF.pi_apply]


end
end SigabaNeo.Lattices.Trapdoor.MP12
