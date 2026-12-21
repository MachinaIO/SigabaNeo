import PE.ExpLUT.Practical.PackedEval.API

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}
theorem pair_sum {M : Type} [AddCommMonoid M] (f : ℕ → ℕ → ℕ → M) :
    (∑ k : Fin 60, ∑ i : Fin 30, f (k.val/2) (k.val%2) i) =
    ∑ d : Fin 30, ∑ i : Fin 60, f d (i.val/30) (i.val%30) := by
  let lhs := fun x : Fin 30 × Fin 2 => ∑ i : Fin 30, f x.1 x.2 i
  have h : ∑ k : Fin 60, ∑ i : Fin 30, f (k.val/2) (k.val%2) i = ∑ x, lhs x := by
    exact Fintype.sum_equiv (finProdFinEquiv (m := 30) (n := 2)).symm _ _ (fun _ => rfl)
  rw [h,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Fintype.sum_prod_type (fun x : Fin 2 × Fin 30 => f d x.1 x.2)]
  exact (Fintype.sum_equiv (finProdFinEquiv (m := 2) (n := 30)).symm _ _ (fun _ => rfl)).symm

theorem sum_seq {M : Type} [AddCommMonoid M] (f : ℕ → M) (n : ℕ) :
    (∑ k : Fin n, f k) = ∑ k ∈ Finset.range n, f k :=
  Fin.sum_univ_eq_sum_range f n

theorem radix_sum {M : Type} [AddCommMonoid M] (f : ℕ → M) :
    (∑ h : Fin 16, ∑ l : Fin 16, f (l.val+16*h.val)) = ∑ e : Fin 256, f e := by
  rw [← Fintype.sum_prod_type (fun x : Fin 16 × Fin 16 => f (x.2.val+16*x.1.val))]
  exact Fintype.sum_equiv (finProdFinEquiv (m := 16) (n := 16)) _ _ (fun _ => rfl)

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval
