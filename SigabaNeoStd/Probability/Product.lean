import CslibFrontier.Probability.Product
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Independent finite products and uniform laws

Reindexing, splitting a product into independent parts, and composing
uniform draws with changes of variables.
-/

namespace SigabaNeo.Probability

open Cslib.Probability

section
variable {R : Type} [Fintype R]

/-- Independent entries from `χ`. -/
noncomputable def iidLaw (χ : PMF R) (ι : Type) [Fintype ι] : PMF (ι → R) :=
  Cslib.Probability.PMF.pi fun _ : ι => χ

theorem mem_support_iidLaw {χ : PMF R} {ι : Type} [Fintype ι] {v : ι → R}
    (hv : v ∈ (iidLaw χ ι).support) (i : ι) : v i ∈ χ.support :=
  (Cslib.Probability.PMF.mem_support_pi_iff _ v).mp hv i

/-- Independent families of rows from `χ`. -/
noncomputable def iidFam (χ : PMF R) (κ ι : Type) [Fintype κ] [Fintype ι] : PMF (κ → ι → R) :=
  Cslib.Probability.PMF.pi fun _ : κ => iidLaw χ ι

theorem mem_support_iidFam {χ : PMF R} {κ ι : Type} [Fintype κ] [Fintype ι] {v : κ → ι → R}
    (hv : v ∈ (iidFam χ κ ι).support) (k : κ) (i : ι) : v k i ∈ χ.support :=
  mem_support_iidLaw ((Cslib.Probability.PMF.mem_support_pi_iff _ v).mp hv k) i

end

/-- Independent identically distributed coordinates are invariant under reindexing. -/
theorem pi_comp_equiv {ι κ α : Type} [Fintype ι] [Fintype κ] [Finite α] (d : PMF α)
    (e : κ ≃ ι) :
    (PMF.pi fun _ : ι => d).map (fun v => v ∘ e) = PMF.pi fun _ : κ => d := by
  classical
  ext w
  rw [PMF.map_apply, tsum_eq_single (w ∘ e.symm)]
  · rw [ite_eq_left (by funext k; simp), PMF.pi_apply, PMF.pi_apply]
    exact Fintype.prod_equiv e.symm _ _ (fun i => rfl)
  · intro v hv
    rw [ite_eq_right]
    intro h
    exact hv (by funext i; rw [h]; simp)

/-- Independent coordinates over a product are independent rows of independent coordinates. -/
theorem pi_curry {ι κ α : Type} [Fintype ι] [Fintype κ] [Finite α] (d : PMF α) :
    (PMF.pi fun _ : ι × κ => d).map (fun v i j => v (i, j)) =
      PMF.pi fun _ : ι => PMF.pi fun _ : κ => d := by
  classical
  ext w
  rw [PMF.map_apply, tsum_eq_single (fun ij => w ij.1 ij.2)]
  · rw [ite_eq_left rfl, PMF.pi_apply, PMF.pi_apply, Fintype.prod_prod_type]
    simp only [PMF.pi_apply]
  · intro v hv
    rw [ite_eq_right]
    intro h
    exact hv (by funext ij; rw [h])

/-- Independent coordinates over a sum: the two parts independently. -/
theorem pi_sum_eq {α β X : Type} [Fintype α] [Fintype β] [Finite X] (d : PMF X) :
    (PMF.pi fun _ : α ⊕ β => d) =
      (PMF.pi fun _ : α => d).bind fun a => (PMF.pi fun _ : β => d).map fun b => Sum.elim a b := by
  ext x
  rw [PMF.bind_apply, tsum_eq_single (x ∘ Sum.inl)]
  · rw [PMF.map_apply, tsum_eq_single (x ∘ Sum.inr)]
    · rw [ite_eq_left (by funext i; cases i <;> rfl), PMF.pi_apply, PMF.pi_apply, PMF.pi_apply,
        Fintype.prod_sum_type]
      rfl
    · intro b hb
      rw [ite_eq_right]
      intro h
      exact hb (funext fun j => by rw [h]; rfl)
  · intro a ha
    rw [PMF.map_apply, tsum_eq_zero_iff.mpr fun b => ite_eq_right fun h =>
      ha (funext fun i => by rw [h]; rfl), mul_zero]

theorem pi_sum_bind {α β γ X : Type} [Fintype α] [Fintype β] [Finite X] (d : PMF X)
    (g : (α ⊕ β → X) → PMF γ) :
    (PMF.pi fun _ : α ⊕ β => d).bind g =
      (PMF.pi fun _ : α => d).bind fun a => (PMF.pi fun _ : β => d).bind fun b => g (Sum.elim a b) := by
  rw [pi_sum_eq, PMF.bind_bind]
  simp only [PMF.bind_map, Function.comp_def]

/-- Independent coordinates over `Unit`: one draw. -/
theorem pi_unit_eq {X : Type} [Finite X] (d : PMF X) :
    (PMF.pi fun _ : Unit => d) = d.map fun x _ => x := by
  ext f
  rw [PMF.map_apply, tsum_eq_single (f ()), ite_eq_left (funext fun u => rfl), PMF.pi_apply]
  · simp
  · intro x hx
    rw [ite_eq_right]
    intro h
    exact hx (by rw [h])

theorem pi_unit_bind {γ X : Type} [Finite X] (d : PMF X) (g : (Unit → X) → PMF γ) :
    (PMF.pi fun _ : Unit => d).bind g = d.bind fun x => g fun _ => x := by
  rw [pi_unit_eq, PMF.bind_map]; rfl

/-- Independent coordinates over a product: independent rows. -/
theorem pi_prod_bind {ι κ γ X : Type} [Fintype ι] [Fintype κ] [Finite X] (d : PMF X)
    (g : (ι × κ → X) → PMF γ) :
    (PMF.pi fun _ : ι × κ => d).bind g =
      (PMF.pi fun _ : ι => PMF.pi fun _ : κ => d).bind fun f => g fun ij => f ij.1 ij.2 := by
  rw [← pi_curry, PMF.bind_map]; rfl

theorem bind_uniform_equiv {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (e : α ≃ β) (g : β → PMF γ) :
    (PMF.uniformOfFintype α).bind (fun a => g (e a)) = (PMF.uniformOfFintype β).bind g :=
  PMF.uniformOfFintype_bind_bijective e.bijective fun _ => rfl

theorem uniform_bind_add {α γ : Type} [Fintype α] [Nonempty α] [AddGroup α] (c : α)
    (g : α → PMF γ) :
    (PMF.uniformOfFintype α).bind (fun u => g (u + c)) = (PMF.uniformOfFintype α).bind g :=
  bind_uniform_equiv (Equiv.addRight c) g

/-- A uniform draw through a map that is a projection after a bijection. -/
theorem uniform_map_of_equiv_fst {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    [Fintype γ] [Nonempty γ] (e : α ≃ β × γ) (f : α → β) (hf : ∀ a, f a = (e a).1) :
    (PMF.uniformOfFintype α).map f = PMF.uniformOfFintype β := by
  rw [show f = Prod.fst ∘ e from funext hf, ← PMF.map_comp, PMF.uniformOfFintype_map_equiv,
    PMF.uniformOfFintype_prod_map_fst]

/-- The first row of a uniform pair of rows is uniform. -/
theorem uniform_fin2_row0 {R : Type} [Fintype R] [Nonempty R] :
    (PMF.uniformOfFintype (Fin 2 → R)).map (fun u => u 0) = PMF.uniformOfFintype R :=
  uniform_map_of_equiv_fst (piFinTwoEquiv fun _ => R) _ fun _ => rfl

/-- Uniform functions on a sum: the two blocks independently. -/
theorem uniform_sum_bind {α β γ δ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Fintype γ] [Nonempty γ] (g : (α ⊕ β → γ) → PMF δ) :
    (PMF.uniformOfFintype (α ⊕ β → γ)).bind g =
      (PMF.uniformOfFintype (α → γ)).bind fun f =>
        (PMF.uniformOfFintype (β → γ)).bind fun f' => g (Sum.elim f f') := by
  rw [← Cslib.Probability.PMF.pi_uniformOfFintype, pi_sum_eq, PMF.bind_bind,
    ← Cslib.Probability.PMF.pi_uniformOfFintype]
  refine congrArg (PMF.bind _) (funext fun f => ?_)
  rw [PMF.bind_map, ← Cslib.Probability.PMF.pi_uniformOfFintype]
  rfl

/-- Uniform pairs: the two components independently. -/
theorem uniform_prod_bind {α β γ : Type} [Fintype α] [Nonempty α] [Fintype β] [Nonempty β]
    (g : α × β → PMF γ) :
    (PMF.uniformOfFintype (α × β)).bind g =
      (PMF.uniformOfFintype α).bind fun a => (PMF.uniformOfFintype β).bind fun b => g (a, b) := by
  rw [← Cslib.Probability.PMF.uniformOfFintype_prod]
  simp only [PMF.bind_bind, PMF.bind_map]
  rfl

end SigabaNeo.Probability
