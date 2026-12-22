import PE.ExpLUT.Practical.FastTransform.Bridge

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

variable (d : ℕ) (I : Input p) (P : Profile p)
def blockMap : Spectrum p →ₗ[ℝ] Spectrum p where
  toFun w a j := match a with
    | .inr k => w (.inr k) j * (bottomRoot P : ℂ)
    | .inl i => (∑ k, slots d I.T j k i * w (.inr k) j) * (SpectralSampler.cross P : ℂ) +
        ∑ k, lowerQ d I P j i k * w (.inl k) j
  map_add' x y := by
    funext a j
    cases a <;> simp [mul_add, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' r x := by
    funext a j
    cases a <;> simp only [Pi.smul_apply, RingHom.id_apply, Complex.real_smul, mul_add,
      Finset.mul_sum, ← mul_assoc, Finset.sum_mul];
      simp only [mul_comm _ (r:ℂ), mul_assoc, ← Finset.mul_sum]

def fullMap := (inverse (ps P d)).comp ((blockMap d I P).comp (forward (pf P d)))

def linearMapQ : Transform p := Matrix.of fun i j => fullMap d I P (Pi.single j 1) i

theorem matrix_applyQ (x : Seed p → ℝ) : linearMapQ d I P *ᵥ x = fullMap d I P x := by
  have hx : (∑ j, x j • (Pi.single j 1 : Seed p → ℝ)) = x := by
    ext i; simp [Finset.sum_apply, Pi.single_apply]
  conv => rhs; rw [← hx, map_sum]
  ext i
  simp [linearMapQ, Matrix.mulVec, dotProduct, Finset.sum_apply, mul_comm]

theorem perUnit_applyQ (z : Seed p → ℤ) :
    perUnit (linearMapQ d I P) *ᵥ realVec z = fullMap d I P (input z) := by
  rw [perUnit, smul_mulVec, ← mulVec_smul, matrix_applyQ, input]

def upperPull (u : Spectrum p) (j : Fin p.n) (k : Fin p.mBar) :=
  ∑ a, conj (lowerQ d I P j a k) * left u j a

def lowerPull (u : Spectrum p) (j : Fin p.n) (k : Fin p.tau) :=
  (bottomRoot P : ℂ) * u (.inr k) j + (SpectralSampler.cross P : ℂ) *
    ∑ a, conj (slots d I.T j k a) * left u j a

def slotAdj (u : Spectrum p) : Spectrum p :=
  Sum.elim (fun k j => upperPull d I P u j k) (fun k j => lowerPull d I P u j k)

theorem blocks_dotQ (u w : Spectrum p) :
    pairSum u (blockMap d I P w) = pairSum (slotAdj d I P u) w := by
  unfold pairSum
  apply Finset.sum_congr rfl
  intro j _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp only [blockMap, LinearMap.coe_mk, AddHom.coe_mk, slotAdj, Sum.elim_inl, Sum.elim_inr,
    upperPull, left, lowerPull, map_add, map_mul, map_sum, starRingEnd_self_apply, Complex.conj_ofReal,
    add_mul, mul_add, Finset.mul_sum, Finset.sum_mul, Complex.add_re, Complex.re_sum,
    Finset.sum_add_distrib]
  conv => lhs; rw [add_comm (∑ _ : Fin p.mBar, _), add_assoc]; rhs; rw [add_comm]
  congr 1
  · rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro k _
    apply Finset.sum_congr rfl
    intro a _
    congr 1
    ring
  · congr 1
    · exact Finset.sum_congr rfl fun k _ => by congr 1; ring
    · rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      apply Finset.sum_congr rfl
      intro a _
      congr 1
      ring

theorem transpose_eqQ (y : Coordinate p → ℝ) :
    (linearMapQ d I P)ᵀ *ᵥ y = whiteAdj (pf P d) (slotAdj d I P (pull (ps P d) y)) := by
  funext k
  have e := inverse_dot (ps P d) y (blockMap d I P (forward (pf P d) (Pi.single k 1)))
  rw [blocks_dotQ] at e
  rw [whiteAdj, ← e]
  change ((linearMapQ d I P)ᵀ *ᵥ y) k = y ⬝ᵥ fullMap d I P (Pi.single k 1)
  rw [← matrix_applyQ, dotProduct_mulVec, ← mulVec_transpose, dotProduct_single, mul_one]

theorem top_energyQ (u : Spectrum p) (j : Fin p.n) :
    LDL.energy (upperPull d I P u j) =
      LDL.form (LDL.gram (64) (factorsQ d I P j)) (left u j) := by
  unfold LDL.form LDL.gram
  change _ = (∑ a, ∑ b, conj (left u j a) * (∑ k, lowerQ d I P j a k * conj (lowerQ d I P j b k)) * left u j b).re
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [show (∑ a, ∑ b, ∑ k, conj (left u j a) *
      (lowerQ d I P j a k * conj (lowerQ d I P j b k)) * left u j b) =
      ∑ k, ∑ a, ∑ b, conj (left u j a) *
      (lowerQ d I P j a k * conj (lowerQ d I P j b k)) * left u j b by
        rw [Finset.sum_comm (f := fun k a => ∑ b, conj (left u j a) *
          (lowerQ d I P j a k * conj (lowerQ d I P j b k)) * left u j b)]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm, Complex.re_sum]
  apply Finset.sum_congr rfl
  intro k _
  rw [← Complex.normSq_eq_norm_sq, ← Complex.ofReal_re (Complex.normSq _), ← Complex.mul_conj]
  unfold upperPull
  rw [map_sum, mul_comm, Finset.sum_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, map_mul, starRingEnd_self_apply]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem back_rawQ (y : Coordinate p → ℝ) :
    slotAdj d I P (ftRows (S p d) y) = (p.n:ℂ) • slotAdj d I P (pull (ps P d) y) := by
  have h (a j) : ftRows (S p d) y a j = (p.n:ℂ)*pull (ps P d) y a j := by
    have hn : (p.n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt j.isLt))
    simp only [ftRows,ft,pull,ps,Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  funext a j
  cases a <;> simp only [slotAdj,Sum.elim_inl,Sum.elim_inr,upperPull,lowerPull,left,h,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_add] <;> simp only [mul_left_comm _ (p.n:ℂ)]

theorem transpose_rawQ (y : Coordinate p → ℝ) :
    whiteAdj (pf P d) (slotAdj d I P (ftRows (S p d) y)) = (p.n:ℝ) • ((linearMapQ d I P)ᵀ *ᵥ y) := by
  rw [transpose_eqQ,back_rawQ]
  funext k
  simp only [whiteAdj,pairSum,Pi.smul_apply,smul_eq_mul,map_mul,map_natCast,
    mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]

theorem scaled_diffQ (y : Coordinate p → ℝ) (a : ℝ) :
    (p.n:ℝ)^2 * |((linearMapQ d I P)ᵀ *ᵥ y) ⬝ᵥ ((linearMapQ d I P)ᵀ *ᵥ y) - a| =
    |whiteAdj (pf P d) (slotAdj d I P (ftRows (S p d) y)) ⬝ᵥ whiteAdj (pf P d) (slotAdj d I P (ftRows (S p d) y)) -
      p.n*(p.n*a)| := by
  rw [transpose_rawQ,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    ← mul_sub,← mul_sub,abs_mul,abs_mul,Nat.abs_cast,sq,mul_assoc]

end
end AdvancedEncryption.ExpLUT.Practical.FastTransform
