import PE.ExpLUT.Practical.Source.Certificate

/-! First-row expansion of the Hermitian spectral test over the complex numbers. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

noncomputable section
open LDL

def Nonnegative (A : LDL.Mat n) := ∀ x, 0 ≤ form A x

def tail (A : LDL.Mat (n+1)) : LDL.Mat n := fun i j => A i.succ j.succ
def row (A : LDL.Mat (n+1)) (x : LDL.Vec n) := ∑ j, A 0 j.succ*x j

def schur (A : LDL.Mat (n+1)) (d : ℝ) : LDL.Mat n :=
  fun i j => A i.succ j.succ - A i.succ 0*A 0 j.succ/d

theorem tail_herm {A : LDL.Mat (n+1)} (ha : Herm A) : Herm (tail A) :=
  fun i j => ha i.succ j.succ

theorem schur_herm {A : LDL.Mat (n+1)} (ha : Herm A) (d : ℝ) : Herm (schur A d) := by
  intro i j
  simp only [schur,map_sub,map_div₀,map_mul,Complex.conj_ofReal]
  rw [← ha,← ha,← ha,mul_comm (A 0 j.succ)]

theorem diag {A : LDL.Mat n} (ha : Herm A) (i : Fin n) : ((A i i).re : ℂ) = A i i := by
  have h := congrArg Complex.im (ha i i)
  simp only [Complex.conj_im] at h
  exact Complex.ext rfl (by rw [Complex.ofReal_im];linarith)

theorem corner {A : LDL.Mat (n+1)} (ha : Herm A) (z : ℂ) :
    (conj z * A 0 0 * z).re = (A 0 0).re * ‖z‖^2 := by
  have e : conj z * A 0 0 * z = ((A 0 0).re:ℂ)*(z*conj z) := by
    rw [diag ha 0]
    ring
  rw [e,Complex.mul_conj,← Complex.ofReal_mul, Complex.ofReal_re,Complex.normSq_eq_norm_sq]

theorem split {A : LDL.Mat (n+1)} (ha : Herm A) (z : ℂ) (x : LDL.Vec n) :
    form A (Fin.cons z x) =
      (A 0 0).re*‖z‖^2 + 2*(conj z * row A x).re + form (tail A) x := by
  have he : (∑ i, conj (x i)*A i.succ 0*z) = conj (conj z*row A x) := by
    rw [row,map_mul,map_sum,starRingEnd_self_apply,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← ha]
    ring
  have hf : (∑ i, conj z*A 0 i.succ*x i) = conj z*row A x := by
    rw [row,Finset.mul_sum]
    simp only [mul_assoc]
  simp only [form,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,Finset.sum_add_distrib,tail]
  rw [he,hf]
  simp only [Complex.add_re,Complex.conj_re,corner ha]
  ring

theorem reduction {A : LDL.Mat (n+1)} (ha : Herm A) (x : LDL.Vec n) (d : ℝ) :
    form (schur A d) x = form (tail A) x - ‖row A x‖^2 / d := by
  have e : (∑ i, ∑ j, conj (x i)*(A i.succ 0*A 0 j.succ/(d:ℂ))*x j) =
      row A x * conj (row A x) / d := by
    rw [mul_comm (row A x),row,map_sum,Finset.sum_mul,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [map_mul,← ha,Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro j _
    ring
  simp only [form,schur,tail,mul_sub,sub_mul,Finset.sum_sub_distrib]
  rw [e,Complex.mul_conj,← Complex.ofReal_div,Complex.sub_re,Complex.ofReal_re,
    Complex.normSq_eq_norm_sq]

#print axioms split
#print axioms reduction
end

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
