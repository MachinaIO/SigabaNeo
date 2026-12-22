import PE.ExpLUT.Practical.Reliability.CalendarQueued

/-! Flattening a launch over two finite dimensions commutes with abort and with indexed publication. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Batch

variable {ι κ α : Type} [Fintype ι] [Fintype κ]

theorem gathered {f : ι → Option α} {x : ι → α} :
    gather f = some x ↔ ∀ i, f i = some (x i) := by
  refine ⟨GeneratedKey.gather_at f,?_⟩
  intro h
  rw [gather,dite_eq_left (show ∀ i, (f i).isSome by intro i; rw [h];rfl)]
  refine congrArg some ?_
  funext i
  exact Option.some.inj ((Option.some_get _).trans (h i))

theorem matrix (f : ι → κ → Option α) :
    (gather (fun a : ι × κ => f a.1 a.2)).map Function.curry =
      gather (fun i => gather (f i)) := by
  apply Option.ext
  intro u
  rw [Option.map_eq_some_iff,gathered]
  constructor
  · rintro ⟨v,h,rfl⟩ i
    exact gathered.mpr fun j => GeneratedKey.gather_at _ h (i,j)
  · intro h
    exact ⟨Function.uncurry u,gathered.mpr (fun x => GeneratedKey.gather_at _ (h x.1) x.2),rfl⟩

theorem apply_map (f : ι → Option α) {β : Type} (g : α → β) :
    gather (fun i => (f i).bind fun z => some (g z)) =
      gather (fun i => (f i).map g) := by
  refine congrArg gather (funext fun i => ?_)
  cases f i <;> rfl

theorem tile_refinement {m n : ℕ} {σ : Type} [DecidableEq ι]
    (op : ι → σ → Action σ α) (s : ι → σ) (fuel : ℕ)
    (xs : List ι) (h : ∀ i, i ∈ xs) (e : ι ≃ Fin m × Fin n) :
    tiled fuel op s xs =
      (gather (fun a : Fin m =>
        gather (fun b : Fin n => single (op (e.symm (a,b))) fuel (s (e.symm (a,b)))))).map
          fun y i => y (e i).1 (e i).2 := by
  rw [result _ _ _ _ h]
  apply Option.ext
  intro v
  rw [gathered,Option.map_eq_some_iff]
  constructor
  · intro hv
    exact ⟨fun i j => v (e.symm (i,j)),gathered.mpr fun i => gathered.mpr fun j => hv _,
      funext fun i => congrArg v (e.symm_apply_apply i)⟩
  · rintro ⟨y,hy,rfl⟩ i
    have ht := GeneratedKey.gather_at _ (GeneratedKey.gather_at _ hy (e i).1) (e i).2
    simp only [Prod.mk.eta,e.symm_apply_apply] at ht
    exact ht

#print axioms matrix
#print axioms tile_refinement
end Batch

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability
