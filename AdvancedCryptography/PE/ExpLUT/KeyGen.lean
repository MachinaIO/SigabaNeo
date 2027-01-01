import SigabaNeoStd.Lattices.Homomorphic.GadgetVec
import PE.ExpLUT.Scheme
import PE.ExpLUT.Noise

/-!
# Coordinates of the public key equation

The columns of `M_F` split into the short part and one gadget block per
row. The setup relation on `B` lifts to the stacked trapdoor in
`MP12.Trapdoor`. The executable key law is in `MP12.Gaussian`.
-/

namespace AdvancedCryptography.ExpLUT

open Matrix

variable {R : Type*} [CommRing R] {S : Setting R} {Wb J Pos : Type*} [Fintype Wb] [Fintype J]
 

/-- The short coordinates of a key: the `Ā` columns of the blocks `β_i`, the blocks `η_{i,k}`
and the last `2τ` columns. -/
abbrev PIdx (Wb J : Type*) (τ W : ℕ) := (Fin W × Wb) ⊕ (Fin W × J × Col τ) ⊕ Col τ

/-- The gadget coordinates: the last `τ` columns of the blocks `β_i`. -/
abbrev ZIdx (τ W : ℕ) := Fin W × Fin τ

/-- The key of a short part `x` and gadget coordinates `z`. -/
def assemble (x : PIdx Wb J S.τ S.E.W → R) (z : ZIdx S.τ S.E.W → R) : KCol Wb J S.τ S.E.W → R
  | .inl (i, .inl w) => x (.inl (i, w))
  | .inl (i, .inr c) => z (i, c)
  | .inr q => x (.inr q)

omit [Fintype Wb] [Fintype J] in
theorem assemble_add (x x' : PIdx Wb J S.τ S.E.W → R) (z z' : ZIdx S.τ S.E.W → R) :
    assemble (x + x') (z + z') = assemble x z + assemble x' z' := by
  funext c; rcases c with ⟨i, w | c⟩ | q <;> rfl

omit [Fintype Wb] [Fintype J] in
theorem assemble_split (x : PIdx Wb J S.τ S.E.W → R) (z : ZIdx S.τ S.E.W → R) :
    assemble x z = assemble x 0 + assemble 0 z := by
  rw [← assemble_add, add_zero, zero_add]

/-- The public map on the short part: `x ↦ M_F (x, 0)`. -/
def pubShort (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos) :
    (PIdx Wb J S.τ S.E.W → R) →+ (Fin S.E.W → R) where
  toFun x := keyMat M mpk F *ᵥ assemble x 0
  map_zero' := by
    rw [show assemble (0 : PIdx Wb J S.τ S.E.W → R) (0 : ZIdx S.τ S.E.W → R) = 0 from
      funext fun c => by rcases c with ⟨i, w | c⟩ | q <;> rfl, Matrix.mulVec_zero]
  map_add' x y := by
    rw [show assemble (x + y) 0 = assemble x 0 + assemble y 0 by
      rw [← assemble_add, add_zero], Matrix.mulVec_add]

/-- The public map on the gadget coordinates: `z ↦ M_F (0, z)`. -/
def pubZ (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos) (z : ZIdx S.τ S.E.W → R) :
    Fin S.E.W → R :=
  keyMat M mpk F *ᵥ assemble 0 z

/-- The gadget `I_W ⊗ g` on the gadget coordinates. -/
def gadZ (z : ZIdx S.τ S.E.W → R) : Fin S.E.W → R := S.D.composeVec z

/-- The binary decomposition `(I_W ⊗ g)⁻¹`. -/
def gadDec (y : Fin S.E.W → R) : ZIdx S.τ S.E.W → R := S.D.decomposeVec y

theorem gadZ_gadDec (y : Fin S.E.W → R) : gadZ (gadDec y) = y :=
  S.D.compose_decompose y

/-- `M_F (x, z) = pubShort x + pubZ z`. -/
theorem keyMat_mulVec_assemble (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos)
    (x : PIdx Wb J S.τ S.E.W → R) (z : ZIdx S.τ S.E.W → R) :
    keyMat M mpk F *ᵥ assemble x z = pubShort M mpk F x + pubZ M mpk F z := by
  rw [assemble_split, Matrix.mulVec_add]; rfl

/-- A trapdoor of `M_F` for the gadget coordinates: `pubShort (T z) + G z = M_F (0, z)`. -/
def GoodTrap (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos)
    (T : (ZIdx S.τ S.E.W → R) → PIdx Wb J S.τ S.E.W → R) : Prop :=
  ∀ z, pubShort M mpk F (T z) + gadZ z = pubZ M mpk F z

/-! ### The real trapdoor -/

/-- `B⁽¹⁾ = [Ā | g − Ā T]`: the TrapGen trapdoor `T` of the first row of `B`. -/
def TrapOK (mpk : MPK S Wb J Pos) (T : Matrix Wb (Fin S.τ) R) : Prop :=
  ∀ c, mpk.B 0 (.inr c) = S.D.g c - ∑ w, mpk.B 0 (.inl w) * T w c

omit [Fintype J] in
theorem trapOK_setup (r : SetupCoins S Wb J Pos) : TrapOK (setup r).1 (setup r).2.T := by
  intro c; rfl

/-- **The real trapdoor** `blockdiag σ_i(T)`: `z ↦ −(σ_i(T) z_i)_i` on the `Ā` columns. -/
def realTrap (T : Matrix Wb (Fin S.τ) R) (z : ZIdx S.τ S.E.W → R) : PIdx Wb J S.τ S.E.W → R
  | .inl (i, w) => -∑ c, S.E.σ (S.idx i) (T w c) * z (i, c)
  | .inr _ => 0

/-- **The real trapdoor is a trapdoor** (Lemma 6). -/
theorem realTrap_good (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos)
    (T : Matrix Wb (Fin S.τ) R) (hT : TrapOK mpk T) : GoodTrap M mpk F (realTrap T) := by
  intro z
  funext i'
  simp only [pubShort, pubZ, gadZ, SigabaNeo.Lattices.GadgetDigits.composeVec, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Pi.add_apply,
    Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type, assemble, realTrap,
    keyMat, Matrix.of_apply, Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero, ite_mul,
    zero_mul]
  simp only [ite_self, Finset.sum_const_zero, zero_add, add_zero, Finset.sum_ite_irrel,
    Finset.sum_ite_eq, Finset.mem_univ, if_true]
  have key : ∀ x, S.E.σ (S.idx i') (mpk.B 0 (Sum.inr x)) =
      S.D.g x - ∑ w, S.E.σ (S.idx i') (mpk.B 0 (Sum.inl w)) * S.E.σ (S.idx i') (T w x) := by
    intro x; rw [hT x, map_sub, map_sum, S.σ_g]; simp only [map_mul]
  refine Eq.trans ?_ (Finset.sum_congr rfl fun x _ => congrArg (· * z (i', x)) (key x)).symm
  simp only [sub_mul, Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum, mul_neg,
    Finset.sum_neg_distrib, mul_assoc]
  conv_rhs => rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin S.τ)))]
  ring

end AdvancedCryptography.ExpLUT
