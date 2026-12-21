import PE.ExpLUT.Practical.Source.Gram
import PE.ExpLUT.Practical.Source.Flat

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

variable {I : Input p} {P : Profile p} {A : Data p} {d : ℕ} {e t : ℝ}
abbrev Top (p : Params) := Fin p.mBar → ℝ
abbrev Bot (p : Params) := Fin p.tau → ℝ
abbrev Rows (p : Params) := SpectralSampler.Row p → ℝ

def upperPart (P : Profile p) (A : Data p) (x : Top p) (k : Fin p.mBar) :=
  ∑ i, entry P A i k * x i

def lowerPart (P : Profile p) (A : Data p) (x : Top p) (y : Bot p) (k : Fin p.tau) :=
  bottomRoot P * y k + SpectralSampler.cross P * response A x k

def applyBlocks (P : Profile p) (A : Data p) (y : Coordinate p → ℝ) (u : Coordinate p) :=
  let x := fun i => y (.inl i,u.2)
  let z := fun k => y (.inr k,u.2)
  Sum.elim (upperPart P A x) (lowerPart P A x z) u.1

theorem back_pull (h : Flat I.T A) (ht : Table P d e) (y : Coordinate p → ℝ) :
    back I P (pull P y) = pull P (applyBlocks P A y) := by
  funext a j
  cases a with
  | inl i =>
    simp only [back, Sum.elim_inl, top, coeff_eq h ht, Complex.conj_ofReal,
      left, pull, applyBlocks, upperPart, Complex.ofReal_div, Complex.ofReal_sum,
      Complex.ofReal_mul, Finset.mul_sum, Finset.sum_div]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  | inr k =>
    simp only [back, Sum.elim_inr, bot, actual h ht, liftData, map_intCast,
      left, pull, applyBlocks, lowerPart, response, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_intCast,
      Finset.mul_sum, Finset.sum_div, add_div, mul_add, Finset.sum_add_distrib]
    congr 1
    · exact Finset.sum_congr rfl fun l _ => by ring
    · rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun i _ => by ring

def perm (p : Params) : Coordinate p ≃ Seed p :=
  (Equiv.prodCongr finSumFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem white_pull (P : Profile p) (x : Coordinate p → ℝ) (a : SpectralSampler.Row p) (k : Fin p.n) :
    whiteAdj P (pull P x) (perm p (a,k)) = rowGram P (fun i => x (a,i)) k := by
  have hp (b : SpectralSampler.Row p) (l : Fin p.n) :
      index b l = perm p (a,k) ↔ b = a ∧ l = k :=
    by change perm p (b,l) = perm p (a,k) ↔ _; rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
  have hf (b : SpectralSampler.Row p) (j : Fin p.n) :
      forward P (Pi.single (perm p (a,k)) 1) b j = if b = a then P.roots j k else 0 := by
    simp [forward, Pi.single_apply, hp, ite_and]
    split <;> simp_all [apply_ite Complex.ofReal,mul_ite]
  simp only [whiteAdj,pairSum,hf,mul_ite,mul_zero,apply_ite Complex.re,Complex.zero_re,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,rowGram,Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pull,ft]
  simp only [map_sum,Finset.sum_mul,Complex.re_sum, Finset.sum_div,
    map_mul,Complex.conj_ofReal,Complex.mul_re,Complex.mul_im,
    Complex.ofReal_re,Complex.ofReal_im]
  refine Finset.sum_congr rfl fun l _ => ?_
  ring

theorem transform_energy (h : Flat I.T A) (ht : Table P d e)
    (hs : p.n*e^2 ≤ t^2) (hp : 0 < t) (hu : t ≤ 1/1000) (y : Coordinate p → ℝ) :
    let z := applyBlocks P A y
    let w := (matrix I P)ᵀ *ᵥ y
    |w ⬝ᵥ w - z ⬝ᵥ z| ≤ 4.02*t*(z ⬝ᵥ z) := by
  dsimp only
  rw [transpose_eq, back_pull h ht]
  generalize applyBlocks P A y = z
  unfold dotProduct
  rw [← Equiv.sum_comp (perm p), Fintype.sum_prod_type, Fintype.sum_prod_type,
    ← Finset.sum_sub_distrib,Finset.mul_sum]
  simp only [white_pull]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ =>
    gram_norm ht hs hp hu (fun i => z (a,i)))

end
end AdvancedEncryption.ExpLUT.Practical.Source
