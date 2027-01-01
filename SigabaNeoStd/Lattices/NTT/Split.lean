import CslibFrontier.Foundations.Algebra.Negacyclic
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.GroupTheory.OrderOfElement

/-!
# Evaluation at a split negacyclic modulus

Evaluation is an equivalence, so uniform public polynomials have independent uniform
slots. Short polynomials do *not* have independent slots. Fixing their values in any
`r` slots and the last `N-r` coefficients determines the first `r` coefficients.
-/

namespace SigabaNeo.Lattices.NTT

open Cslib Matrix

variable {N q m d : ℕ} [Fact q.Prime]

/-- The roots may be listed in the order used by a particular NTT implementation. -/
structure Split (N q : ℕ) where
  root : Fin N → ZMod q
  inj : Function.Injective root
  eq : ∀ i, root i ^ N = -1

/-- The odd powers of a primitive `2N`-th root, in increasing order of the exponent. -/
def splitOfRoot {k : ℕ} (hN : N = 2 ^ k) (hq : q ≠ 2) (ψ : ZMod q) (h : ψ ^ N = -1) : Split N q where
  root i := ψ ^ (2 * i.val + 1)
  inj := by
    subst hN
    have hne : ¬ψ ^ 2 ^ k = 1 := by
      have : Fact (2 < q) := ⟨by
        have := (Fact.out : q.Prime).two_le
        omega⟩
      rw [h]
      exact ZMod.neg_one_ne_one
    have ho : orderOf ψ = 2 ^ (k + 1) :=
      orderOf_eq_prime_pow hne (by rw [pow_succ, pow_mul, h]; norm_num)
    intro i j e
    have := pow_injOn_Iio_orderOf (x := ψ) (x₁ := 2 * i.val + 1) (x₂ := 2 * j.val + 1)
      (by simp only [Set.mem_Iio, ho, pow_succ]; omega)
      (by simp only [Set.mem_Iio, ho, pow_succ]; omega) e
    exact Fin.ext (by omega)
  eq i := by rw [← pow_mul, mul_comm, pow_mul, h, Odd.neg_one_pow ⟨i.val, rfl⟩]

namespace Split

def eval (r : Split N q) (x : Negacyclic (ZMod q) N) : Fin N → ZMod q :=
  fun i ↦ ∑ j, r.root i ^ j.val * x.coeffs j

theorem injective (r : Split N q) : Function.Injective r.eval := by
  intro x y h
  apply Negacyclic.coeffs_injective
  apply sub_eq_zero.mp
  apply eq_zero_of_forall_index_sum_pow_mul_eq_zero r.inj
  intro j
  simp only [Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr (congrFun h j)

noncomputable def equiv (r : Split N q) : Negacyclic (ZMod q) N ≃ (Fin N → ZMod q) :=
  Equiv.ofBijective r.eval <| (Fintype.bijective_iff_injective_and_card _).mpr
    ⟨r.injective, Fintype.card_congr Negacyclic.coeffsEquiv⟩

theorem eval_mul [NeZero N] (r : Split N q) (x y : Negacyclic (ZMod q) N) (j : Fin N) :
    r.eval (x * y) j = r.eval x j * r.eval y j := by
  simp only [eval, Negacyclic.coeffs_mul, negacyclicMul, Matrix.mulVec, dotProduct,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_mul, ← Equiv.sum_comp (Equiv.addRight k)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change r.root j ^ (i + k).val * (rotMatrix x.coeffs (i + k) k * y.coeffs k) = _
  simp only [rotMatrix, Matrix.of_apply, Fin.val_add_eq_ite]
  split_ifs with h h' h'
  · omega
  · rw [show (⟨N + (i.val + k.val - N) - k.val, _⟩ : Fin N) = i by
          apply Fin.ext; simp; omega]
    have hpow : r.root j ^ (i.val + k.val - N) * (-1) =
        r.root j ^ i.val * r.root j ^ k.val := by
      rw [← r.eq j, ← pow_add, Nat.sub_add_cancel h, pow_add]
    calc _ = r.root j ^ (i.val + k.val - N) * (-1) * (x.coeffs i * y.coeffs k) := by ring
         _ = _ := by rw [hpow]; ring
  · rw [show (⟨i.val + k.val - k.val, _⟩ : Fin N) = i by apply Fin.ext; simp, pow_add]
    ring
  · omega

theorem eval_sum {ι : Type*} [Fintype ι] (r : Split N q) (x : ι → Negacyclic (ZMod q) N)
    (i : Fin N) : r.eval (∑ a, x a) i = ∑ a, r.eval (x a) i := by
  simp only [eval, Negacyclic.coeffs_sum, Finset.sum_apply, Finset.mul_sum]
  rw [Finset.sum_comm]

/-- Any square submatrix with the first `r` coefficient columns is Vandermonde. -/
theorem eq_of_eval_tail (r : Split N q) (s : Finset (Fin N)) (x y : Negacyclic (ZMod q) N)
    (hslots : ∀ j ∈ s, r.eval x j = r.eval y j)
    (htail : ∀ i : Fin N, s.card ≤ i.val → x.coeffs i = y.coeffs i) :
    x = y := by
  have hs : s.card ≤ N := by simpa using s.card_le_univ
  let a := s.equivFin.symm
  let f : Fin s.card → ZMod q := fun j ↦ r.root (a j)
  have hf : Function.Injective f := r.inj.comp (Subtype.val_injective.comp a.injective)
  let u : Fin s.card → ZMod q :=
    fun i ↦ x.coeffs (i.castLE hs) - y.coeffs (i.castLE hs)
  have hu : u = 0 := by
    apply eq_zero_of_forall_index_sum_pow_mul_eq_zero hf
    intro j
    let g (i : Fin N) := f j ^ i.val * (x.coeffs i - y.coeffs i)
    calc ∑ i : Fin s.card, f j ^ i.val * u i
        = ∑ i ∈ Finset.univ.filter (fun i : Fin N ↦ i.val < s.card), g i := by
          refine Finset.sum_bij' (fun i _ ↦ i.castLE hs)
            (fun i hi ↦ ⟨i.val, (Finset.mem_filter.mp hi).2⟩) ?_ ?_ ?_ ?_ ?_
          · intro i _; simp
          · intro i _; exact Finset.mem_univ _
          · intro i _; rfl
          · intro i _; rfl
          · intro i _; rfl
      _ = ∑ i, g i := by
          refine Finset.sum_subset (Finset.filter_subset _ _) fun i hi h ↦ ?_
          have hn : s.card ≤ i.val := by simpa using h
          simp [g, htail i hn]
      _ = 0 := by
          simp only [g, mul_sub, Finset.sum_sub_distrib]
          exact sub_eq_zero.mpr (hslots (a j) (a j).property)
  apply Negacyclic.coeffs_injective
  funext i
  by_cases hi : i.val < s.card
  · exact sub_eq_zero.mp (congrFun hu ⟨i.val, hi⟩)
  · exact htail i (le_of_not_gt hi)

end Split

end SigabaNeo.Lattices.NTT
