import SigabaNeoStd.Encode.ListIndex
import SigabaNeoStd.Probability.Coins
import SigabaNeoStd.Probability.Product

/-! # Independent draws listed in a finite enumeration -/

namespace SigabaNeo.Probability

open Cslib Cslib.Probability SigabaNeo.Encode

/-- **Independent coordinates, listed in the order of an enumeration.** -/
theorem pi_map_list {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α] (U : PMF α) (E : Enum ι) :
    (PMF.pi fun _ : ι => U).map (fun v => E.list.map v) =
      (PMF.pi fun _ : Fin E.list.length => U).map List.ofFn := by
  let e : Fin E.list.length ≃ ι := E.nodup.getEquivOfForallMemList E.list E.complete
  rw [← pi_comp_equiv U e, PMF.map_comp]
  congr 1
  funext v
  simp only [Function.comp_apply]
  rw [← ofFn_comp_get]
  rfl

/-- **Independent rows of independent coordinates, listed row after row.** -/
theorem pi_pi_map_list {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β] [Finite γ] (U : PMF γ)
    (Ea : Enum α) (Eb : Enum β) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => U).map
        (fun h => Ea.list.flatMap fun a => Eb.list.map (h a)) =
      (PMF.pi fun _ : α × β => U).map (fun v => (Ea.prod Eb).list.map v) := by
  rw [← pi_curry, PMF.map_comp]
  congr 1
  funext v
  simp only [Function.comp_apply, flatMap_product]
  rfl

/-! ### Lists of independent draws -/

section Lists

/-- `n` independent draws of `U`, listed in order. -/
noncomputable def lawL {α : Type} [Finite α] (U : PMF α) (n : ℕ) : PMF (List α) :=
  (PMF.pi fun _ : Fin n => U).map List.ofFn

/-- Independent coordinates listed along an enumeration of length `n`. -/
theorem lawL_enum {ι α : Type} [Fintype ι] [DecidableEq ι] [Finite α] (U : PMF α) (E : Enum ι)
    {n : ℕ} (hn : E.list.length = n) (f : (ι → α) → List α) (hf : ∀ v, f v = E.list.map v) :
    (PMF.pi fun _ : ι => U).map f = lawL U n := by
  subst hn
  rw [show f = fun v => E.list.map v from funext hf, pi_map_list]
  rfl

/-- One draw, as a list. -/
theorem lawL_one {α : Type} [Finite α] (U : PMF α) : U.map (fun a => [a]) = lawL U 1 := by
  conv_lhs => rw [← PMF.pi_map_eval (fun _ : Fin 1 => U) 0]
  rw [PMF.map_comp]
  rfl

/-- A family of rows is a family over pairs. -/
theorem map_pi_pi {α β γ δ : Type} [Fintype α] [Fintype β] [Finite γ] (U : PMF γ)
    (f : (α → β → γ) → δ) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => U).map f =
      (PMF.pi fun _ : α × β => U).map (fun v => f fun a b => v (a, b)) := by
  rw [← pi_curry, PMF.map_comp]
  rfl

/-- A family of matrices is a family over triples. -/
theorem map_pi_pi_pi {α β γ ε δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Finite ε]
    (U : PMF ε) (f : (α → β → γ → ε) → δ) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => PMF.pi fun _ : γ => U).map f =
      (PMF.pi fun _ : α × (β × γ) => U).map (fun v => f fun a b c => v (a, (b, c))) := by
  rw [← pi_curry (ι := β) (κ := γ), PMF.pi_map, ← pi_curry (ι := α) (κ := β × γ), PMF.map_comp,
    PMF.map_comp]
  rfl

/-- A family of families of matrices is a family over `((a, (b, c)), d)`. -/
theorem map_pi4 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Finite ε]
    (U : PMF ε) (f : (α → β → γ → δ → ε) → ζ) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => PMF.pi fun _ : γ => PMF.pi fun _ : δ => U).map f =
      (PMF.pi fun _ : (α × (β × γ)) × δ => U).map (fun v => f fun a b c d => v ((a, (b, c)), d)) := by
  rw [map_pi_pi_pi, map_pi_pi]

/-- Transport one draw through its map before continuing with the next draw.
Iterate this rule for any number of independent blocks. -/
theorem bind_map_congr {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → β}
    {F : α → PMF γ} {G : β → PMF γ} (h : p.map f = q)
    (k : ∀ a, F a = G (f a)) : p.bind F = q.bind G := by
  rw [← h, PMF.bind_map]
  exact congrArg (PMF.bind p) (funext k)

/-- Transport the final draw of a sequence through its output map. -/
theorem map_map_congr {α β γ : Type} {p : PMF α} {q : PMF β} {f : α → β}
    {F : α → γ} {G : β → γ} (h : p.map f = q)
    (k : ∀ a, F a = G (f a)) : p.map F = q.map G := by
  rw [← h, PMF.map_comp]
  exact congrArg (fun g => PMF.map g p) (funext k)

end Lists

theorem pi_curry3 {α β γ δ : Type} [Fintype α] [Fintype β] [Fintype γ] [Finite δ] (d : PMF δ) :
    (PMF.pi fun _ : α × β × γ => d).map (fun e a b c => e (a, b, c)) =
      (PMF.pi fun _ : α × β => PMF.pi fun _ : γ => d).map (fun e a b => e (a, b)) := by
  rw [pi_curry]
  have h := congrArg (PMF.map fun (g : α → β × γ → δ) a b c => g a (b, c))
    (pi_curry (ι := α) (κ := β × γ) d)
  rw [PMF.map_comp] at h
  refine h.trans ?_
  rw [← Cslib.Probability.PMF.pi_map (fun _ : α => PMF.pi fun _ : β × γ => d)
    (fun _ (h : β × γ → δ) b c => h (b, c)), pi_curry]

open SigabaNeo.CoinBlocks

/-- The independent list law of a sampler that consumes `k` bits per output. -/
theorem coins_map_list {α : Type} [Finite α] (n k : ℕ) (f : List Bool → α) :
    (coins (n * k)).map (fun cs => (List.range n).map fun r => f (block k cs r)) =
      lawL ((coins k).map f) n := by
  rw [lawL, ← coins_map_blocks, PMF.map_comp]
  congr 1
  funext cs
  exact (ofFn_eq_range n _).symm

/-- One block of `k` coins, mapped by `f`. -/
theorem coins_map_first_block {α : Type} [Finite α] (k : ℕ) (f : List Bool → α) :
    (coins (1 * k)).map (fun cs => f (block k cs 0)) = (coins k).map f := by
  have h := congrArg (PMF.map fun v : Fin 1 → α => v 0) (coins_map_blocks 1 k f)
  rw [PMF.map_comp, Cslib.Probability.PMF.pi_map_eval] at h
  exact h

end SigabaNeo.Probability
