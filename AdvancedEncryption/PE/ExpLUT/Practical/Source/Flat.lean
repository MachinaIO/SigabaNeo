import PE.ExpLUT.Practical.Source.Fourier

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

abbrev Data (p : Params) := Fin p.tau → Fin p.mBar → ℤ
def liftData (A : Data p) (k : Fin p.tau) (a : Fin p.mBar) : ℂ := A k a

def Flat (T : Trap p) (A : Data p) := ∀ a k i,
  (T a k i).valMinAbs = if i.val = 0 then A k a else 0

/-- A finite certificate can use the stronger sum-of-squares test below. -/
def Allowed (T : Trap p) (s : ℝ) := ∃ A, Flat T A ∧ LDL.SpectralBound (liftData A) s

theorem frob_test {T : Trap p} {A : Data p} {s : ℝ} (h : Flat T A)
    (hs : ∑ k, ∑ i, (A k i:ℝ)^2 ≤ s^2) : Allowed T s := by
  refine ⟨A, h, fun x => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hs (by unfold LDL.energy; positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun k _ => ?_
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans ?_
  simp only [norm_mul,Complex.norm_conj]
  refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun i => ‖liftData A k i‖) (fun i => ‖x i‖)).trans ?_
  simp only [liftData, ← Complex.ofReal_intCast, Complex.norm_real,Real.norm_eq_abs,sq_abs,LDL.energy]
  exact le_rfl

theorem zero_allowed (p : Params) (s : ℝ) : Allowed (0 : Trap p) s := by
  apply frob_test (A := 0)
  · intro a k i
    change (0 : ZMod p.q).valMinAbs = _
    simp
  · simpa using sq_nonneg s

theorem quantize_int (f : ℕ) (x : ℤ) : quantize f (x:ℝ) = x := by
  have eq : (x:ℝ)*2^f = ((x*2^f:ℤ):ℝ) := by push_cast; rfl
  unfold quantize trunc decode
  rw [eq]
  split
  · rw [Int.floor_intCast]; push_cast; field_simp
  · rw [← Int.cast_neg,Int.floor_intCast,neg_neg]; push_cast; field_simp

theorem qzero (f : ℕ) : quantize f 0 = 0 := by simpa using quantize_int f 0

variable {I : Input p} {P : Profile p} {A : Data p} {d : ℕ} {e : ℝ}

theorem actual (h : Flat I.T A) (ht : Table P d e) (j : Fin p.n) :
    block I P j = liftData A := by
  unfold Flat at h
  let z : Fin p.n := ⟨0,by rw [ht.size]; positivity⟩
  funext k a
  unfold block embed
  rw [Finset.sum_eq_single z]
  · simp only [h, ht.zero j z rfl, show z.val = 0 from rfl, ite_true, Complex.ofReal_intCast,
      one_mul, LDL.roundC, Complex.intCast_re, Complex.intCast_im, quantize_int, qzero]
    apply Complex.ext <;> simp [liftData]
  · intro i _ hi
    have hv : i.val ≠ 0 := fun h => hi (Fin.ext h)
    simp [h,hv,LDL.roundC,qzero]
    rfl
  · simp

theorem rotation (h : Flat I.T A) (a : Fin p.mBar) (k : Fin p.tau) (i j : Fin p.n) :
    Cslib.rotMatrix (fun l => ((I.T a k l).valMinAbs:ℝ)) i j =
      if i = j then (A k a:ℝ) else 0 := by
  unfold Flat at h
  simp only [Cslib.rotMatrix, Matrix.of_apply, h]
  split <;> split_ifs <;> first | simp | omega
  all_goals exfalso; omega

def response (A : Data p) (x : Fin p.mBar → ℝ) (k : Fin p.tau) :=
  ∑ i, (A k i:ℝ)*x i

theorem output (h : Flat I.T A) (y : Coordinate p → ℝ) (k : Fin p.tau) (j : Fin p.n) :
    ((operator I.T)ᵀ *ᵥ y) (k,j) =
      response A (fun i => y (.inl i,j)) k + y (.inr k,j) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [operator, BoxGaussian.entry, rotation h, ite_mul, response,ite_and]

theorem response_bound {s : ℝ} (h : LDL.SpectralBound (liftData A) s)
    (x : Fin p.mBar → ℝ) :
    ∑ k, (response A x k)^2 ≤ s^2 * (x ⬝ᵥ x) := by
  have hl (k) : ∑ i, conj (liftData A k i) * (x i : ℂ) = (response A x k:ℂ) := by
    simp [response,liftData]
  simpa only [hl,LDL.energy,Complex.norm_real,Real.norm_eq_abs,sq_abs,
    dotProduct, ← sq] using h (fun i => (x i:ℂ))

def RealVal (z : ℂ) := z.im = 0

theorem real_mirror {n : ℕ} {M : LDL.Mat n} (h : ∀ i j, RealVal (M i j)) :
    ∀ i j, RealVal (LDL.mirror M i j) := by
  unfold RealVal at *
  intro i j; unfold LDL.mirror; split_ifs <;> simp [h]

theorem real_factor {n : ℕ} (f : ℕ) (M : LDL.Mat n) (h : ∀ i j, RealVal (M i j)) :
    ∀ i j, RealVal ((LDL.factor f M).L i j) := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    unfold RealVal at h
    have hc (i) : (LDL.column f M i).im = 0 := by
      cases i using Fin.cases <;> simp [LDL.column,LDL.roundC,Complex.div_im,h,qzero]
    have ht : ∀ i j, RealVal (LDL.trailing f M i j) := by
      apply real_mirror
      intro i j
      simp [RealVal,h,LDL.update,LDL.times,LDL.roundC,hc,qzero,Complex.mul_im]
    intro i j
    cases i using Fin.cases
    · simpa [LDL.factor,LDL.prepend,RealVal] using hc j
    · cases j using Fin.cases <;> simp [LDL.factor,LDL.prepend,ih _ ht]
      exact Complex.zero_im

def factorAt (P : Profile p) (A : Data p) :=
  LDL.factor (bits P) (LDL.assemble (bits P) (base P) (alpha P) (liftData A))

def entry (P : Profile p) (A : Data p) (i k : Fin p.mBar) :=
  (LDL.scaled (bits P) ((factorAt P A).D k) ((factorAt P A).L k i)).re

theorem entry_eq (P : Profile p) (A : Data p) (i k : Fin p.mBar) :
    LDL.scaled (bits P) ((factorAt P A).D k) ((factorAt P A).L k i) = (entry P A i k:ℂ) := by
  have hf : ∀ k i, RealVal ((factorAt P A).L k i) := by
    apply real_factor
    apply real_mirror
    intro u v
    simp only [RealVal,Complex.sub_im,LDL.roundC,Complex.mul_im,Complex.ofReal_im,
      Complex.im_sum,LDL.times, liftData, Complex.intCast_im,Complex.conj_im,neg_zero,
      zero_mul,mul_zero,qzero,add_zero,Finset.sum_const_zero]
    split <;> simp
  unfold RealVal at hf
  apply Complex.ext
  · rfl
  · simp [LDL.scaled, LDL.roundC,Complex.mul_im,hf,qzero]

theorem coeff_eq (h : Flat I.T A) (ht : Table P d e) (j : Fin p.n) (i k : Fin p.mBar) :
    coeff I P j i k = (entry P A i k:ℂ) := by
  unfold coeff offline
  rw [actual h ht]
  exact entry_eq _ _ _ _

end
end AdvancedEncryption.ExpLUT.Practical.Source
