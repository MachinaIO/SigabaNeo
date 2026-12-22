import PE.ExpLUT.Practical.PreimageSampling
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-! Discrete perturbations in the centered residue box. The matrix parameter
is the shape of the Gaussian density, before normalization on this box.
It need not equal the second moment of the discrete distribution. -/
namespace AdvancedEncryption.ExpLUT.Practical.BoxGaussian
open PreimageSampling
open scoped ENNReal
noncomputable section
variable {p : Params}

abbrev Shape (p : Params) := Matrix (Coordinate p) (Coordinate p) ℝ
abbrev Digit (p : Params) := Fin p.tau × Fin p.n

/-- Coefficient matrix of [T; I] using the same negacyclic convention as stack. -/
def entry (T : Trap p) (i : Coordinate p) (j : Digit p) : ℝ :=
  match i.1 with
  | .inl a => Cslib.rotMatrix (fun k => ((T a j.1 k).valMinAbs : ℝ)) i.2 j.2
  | .inr a => if (a, i.2) = j then 1 else 0

def gram (T : Trap p) (i j : Coordinate p) : ℝ :=
  ∑ k, entry T i k * entry T j k

/-- b is the spherical variance and g the gadget variance. -/
def shape (T : Trap p) (b g : ℝ) : Shape p :=
  Matrix.of fun i j => (if i = j then b else 0) - g * gram T i j

/-- Eliminating the bottom block of the pre-rounding shape leaves the
coefficient g + g²/(b-g) used in the spectral LDL factorization. -/
theorem schur (T : Trap p) (b g : ℝ) (a c : Fin p.mBar) (u v : Fin p.n) :
    let i : Coordinate p := (.inl a, u)
    let j : Coordinate p := (.inl c, v)
    shape T b g i j -
        (∑ k : Digit p, shape T b g i (.inr k.1, k.2) *
          shape T b g (.inr k.1, k.2) j) / (b-g) =
      shape T b (g + g^2/(b-g)) i j := by
  dsimp only
  have cross (a : Fin p.mBar) (u : Fin p.n) (k : Digit p) :
      shape T b g (.inl a, u) (.inr k.1, k.2) = -g * entry T (.inl a, u) k ∧
      shape T b g (.inr k.1, k.2) (.inl a, u) = -g * entry T (.inl a, u) k := by
    simp [shape, gram, entry, mul_ite, ite_mul]
  simp_rw [(cross a u _).1, (cross c v _).2, mul_mul_mul_comm (-g) _ (-g),
    ← Finset.mul_sum]
  simp only [shape, Matrix.of_apply, gram]
  ring

/-- Independent rounding restores r² on the diagonal. The comparison in
Analytic is against the law *after* this rounding. -/
theorem add_rounding (T : Trap p) (s r g : ℝ) :
    shape T (s^2-r^2) g + Matrix.diagonal (fun _ => r^2) = shape T (s^2) g := by
  ext i j
  by_cases h : i = j <;> simp [shape, h]
  ring

def lift (x : Column p) (i : Coordinate p) : ℝ :=
  ((Sum.elim x.1 x.2 i.1 i.2).valMinAbs : ℝ)

def weight (Q : Shape p) (x : Column p) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(∑ i, ∑ j, lift x i * Q⁻¹ i j * lift x j) / 2))

/-- All coefficients are small individually, yet a whole row can have
too much energy for the chosen Gaussian width. -/
def constantTrap (p : Params) : Trap p := fun _ _ _ => ((24 : ℕ) : ZMod p.q)

theorem constant_gram (hq : 24 ≤ p.q / 2) (a : Fin p.mBar) (i : Fin p.n) :
    gram (constantTrap p) (.inl a, i) (.inl a, i) =
      (p.tau : ℝ) * p.n * 24^2 := by
  have val (k : Digit p) :
      entry (constantTrap p) (.inl a, i) k * entry (constantTrap p) (.inl a, i) k =
      24^2 := by
    simp only [entry, constantTrap, Cslib.rotMatrix, Matrix.of_apply,
      ZMod.valMinAbs_natCast_of_le_half hq]
    split <;> norm_num
  unfold gram
  simp_rw [val]
  simp [Digit]

theorem obstruction (σ : ℚ) (hq : 24 ≤ p.q / 2) (ha : 0 < p.mBar) (hn : 0 < p.n)
    (he : (p.sigma : ℝ)^2 < (σ : ℝ)^2 * ((p.tau : ℝ) * p.n * 24^2))
    (b g : ℝ) (hb : b ≤ (p.sigma : ℝ)^2) (hg : (σ : ℝ)^2 ≤ g) :
    ¬(shape (constantTrap p) b g).PosSemidef := by
  intro h
  let i : Coordinate p := (.inl ⟨0, ha⟩, ⟨0, hn⟩)
  have hd : 0 ≤ shape (constantTrap p) b g i i := h.diag_nonneg
  simp only [shape, Matrix.of_apply, ite_true, i, constant_gram hq] at hd
  exact (not_lt.mpr (sub_nonneg.mp hd)) (hb.trans_lt (he.trans_le
    (mul_le_mul_of_nonneg_right hg (by positivity))))

variable [NeZero p.q]

def gaussian (Q : Shape p) : PMF (Column p) :=
  PMF.normalize (weight Q)
    (ne_of_gt ((ENNReal.ofReal_pos.mpr (Real.exp_pos _)).trans_le
      (le_tsum (weight Q) 0)))
    (by rw [tsum_fintype]; exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top)

/-- The fallback is a unit Gaussian only to make the profile total on invalid
inputs. No perturbation guarantee is asserted for an indefinite shape. -/
def reference (σ : ℚ) (T : Trap p) : PMF (Column p) := by
  classical
  let Q := shape T ((p.sigma : ℝ)^2) ((σ : ℝ)^2)
  exact gaussian (if Q.PosDef then Q else 1)

theorem reference_eq (σ : ℚ) (T : Trap p)
    (h : (shape T ((p.sigma : ℝ)^2) ((σ : ℝ)^2)).PosDef) :
    reference σ T = gaussian (shape T ((p.sigma : ℝ)^2) ((σ : ℝ)^2)) := by
  simp [reference, h]

theorem support (σ : ℚ) (T : Trap p) (x : Column p) :
    x ∈ (reference σ T).support := by
  unfold reference gaussian
  apply (PMF.mem_support_normalize_iff _ _ _).mpr
  exact (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'

end
end AdvancedEncryption.ExpLUT.Practical.BoxGaussian
