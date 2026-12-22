import PE.ExpLUT.Practical.Convolution.Transfer

/-! The negacyclic lift and both reductions use the project's exact coordinate ordering. -/
namespace AdvancedEncryption.ExpLUT.Practical.Convolution
open Matrix SigabaNeo.Lattices
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 1500000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open Cslib Cslib.Probability PreimageSampling SpectralSampler
open BoxGaussian (Digit)
variable {p : Params}

def operator (T : Trap p) : Matrix (Coordinate p) (Digit p) ℝ := Matrix.of (BoxGaussian.entry T)

theorem cov_eq (T : Trap p) (b g : ℝ) :
    cov (operator T) b g = BoxGaussian.shape T b g := by
  ext i j
  simp [cov, operator, BoxGaussian.shape, BoxGaussian.gram, Matrix.mul_apply, Matrix.one_apply,
    mul_ite]

def liftStack (T : Trap p) (z : Digit p → ℤ) (i : Coordinate p) : ℤ :=
  match i.1 with
  | .inl a => ∑ j : Fin p.tau, ∑ k : Fin p.n,
      rotMatrix (fun l => (T a j l).valMinAbs) i.2 k * z (j,k)
  | .inr a => z (a,i.2)

theorem lift_real (T : Trap p) (z : Digit p → ℤ) :
    realVec (liftStack T z) = operator T *ᵥ realVec z := by
  funext idx
  rcases idx with ⟨a | a,i⟩
  · simp [realVec, operator, liftStack, BoxGaussian.entry, rotMatrix, Matrix.mulVec, dotProduct,
      Digit, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp
  · simp [realVec, operator, liftStack, BoxGaussian.entry, Matrix.mulVec, dotProduct, ite_mul]

def projectCol (x : Coordinate p → ℤ) : Column p := pack (fun i => (x i : ZMod p.q))

def projectDigit (z : Digit p → ℤ) : Digits p := fun j k => (z (j,k) : ZMod p.q)

theorem lift_mod (T : Trap p) (z : Digit p → ℤ) (x : Coordinate p → ℤ) :
    projectCol (x + liftStack T z) = projectCol x + stack T (projectDigit z) := by
  apply Prod.ext
  · funext a i
    simp only [projectCol, pack, Pi.add_apply, liftStack, Int.cast_add, Int.cast_sum, Int.cast_mul,
      Prod.fst_add, stack, Finset.sum_apply, ← rotMatrix_mulVec, Matrix.mulVec, dotProduct,
      projectDigit, rotMatrix, Matrix.of_apply]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.sum_congr rfl
    intro k _
    split <;> simp
  · funext j k
    simp [projectCol, pack, liftStack, stack, projectDigit]

theorem project_mix (T : Trap p) (π : PMF (Coordinate p → ℤ)) (γ : PMF (Digit p → ℤ)) :
    (mix (liftStack T) π γ).map projectCol =
      convolution T (π.map projectCol) (γ.map projectDigit) := by
  simp only [mix, convolution, PMF.map_bind, PMF.bind_map, PMF.map_comp, Function.comp_def, lift_mod]

variable [NeZero p.q]

theorem project_target (hs : 0 < p.sigma) :
    (sphereLaw (Coordinate p) hs).map projectCol = targetBase p := by
  rw [targetBase, ← sphereLaw_mod hs, PMF.map_comp]
  rfl

theorem project_gadget (I : Input p) (P : Profile p) :
    (sphereLaw (Digit p) P.gadgetPos).map projectDigit = gadgetBase (scheme I P) := by
  let f : (Digit p → ZMod p.q) → Digits p := fun u j k => u (j,k)
  have hi : Function.Injective f := by
    intro u v h
    funext ⟨j,k⟩
    exact congrFun (congrFun h j) k
  rw [show projectDigit (p := p) = f ∘ (fun z i => (z i : ZMod p.q)) from rfl,
    ← PMF.map_comp, sphereLaw_mod]
  ext z
  let u : Digit p → ZMod p.q := fun i => z i.1 i.2
  change ((PMF.pi (fun _ : Digit p => noise p.q P.gadgetStd)).map f) (f u) = _
  rw [PMF.map_apply_of_injective _ hi]
  simp only [PMF.pi_apply, gadgetBase, scheme, Fintype.prod_prod_type, u]

end
end AdvancedEncryption.ExpLUT.Practical.Convolution
