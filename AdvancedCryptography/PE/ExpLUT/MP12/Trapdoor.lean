import PE.ExpLUT.SimTrapRev

/-!
# Linear gadget trapdoors of `M_F` for the perturbation sampler

The perturbation sampler of Micciancio–Peikert (Eurocrypt 2012) needs a **matrix** `X` over the
ring with `M_F X = I_W ⊗ g` (`IsTrap`). A key is then `p + X z` for a perturbation `p` on all the
columns of `M_F` and the binary gadget preimage `z` with `(I_W ⊗ g) z = d₁ δ₁ − M_F p`
(`validKey_of_isTrap`). Two such matrices are built here, on the same columns `KCol` and with the
same gadget `gadMat`:

* **the real one** `realX T` from the TrapGen trapdoor `T` of `B⁽¹⁾ = [Ā | g − Ā T]`: the blocks
  `σ_i(T)` on the `Ā` columns of `β_i`, the identity on the gadget columns of `β_i` and zero
  elsewhere (`isTrap_realX`);
* **the simulated one** `simXFull` from `R̂_F` (Lemma 11): the matrix `simX` on the short columns
  and **zero** on the gadget columns of the `β_i` (`isTrap_simXFull`). Its product with a vector
  is the backward pass of `PE.ExpLUT.SimTrapRev` (`simXFull_mulVec_rev`).

Both have entries bounded by the same number (`matBnd_realX`, `matBnd_simXFull`,
`matBnd_realX_common`): `xBound S B = (D · + 1)^[b] max(B, 1)` for `‖R̂_F‖ ≤ B` and a trapdoor
`T` with entries of norm at most `1`, and `xBound S B + 1 ≤ D^b (max(B, 1) + 1)`
(`xBound_add_one_le`).
-/

namespace AdvancedCryptography.ExpLUT.MP12

open SigabaNeo.Lattices Matrix

variable {R : Type*} [CommRing R] {S : Setting R} {Wb J Pos : Type*} [Fintype Wb] [Fintype J]

/-! ### Trapdoors -/

variable (S) in
/-- The gadget `I_W ⊗ g` as a matrix on the gadget coordinates. -/
def gadMat : Matrix (Fin S.E.W) (ZIdx S.τ S.E.W) R :=
  Matrix.of fun i ic => if i = ic.1 then S.D.g ic.2 else 0

omit [Fintype Wb] [Fintype J] in
theorem gadMat_mulVec (z : ZIdx S.τ S.E.W → R) : gadMat S *ᵥ z = gadZ z := by
  funext i
  simp only [Matrix.mulVec, dotProduct, gadMat, Matrix.of_apply, gadZ, Fintype.sum_prod_type,
    ite_mul, zero_mul]
  rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp

/-- **A gadget trapdoor of `M_F`**: `M_F X = I_W ⊗ g`. -/
def IsTrap (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos)
    (X : Matrix (KCol Wb J S.τ S.E.W) (ZIdx S.τ S.E.W) R) : Prop :=
  keyMat M mpk F * X = gadMat S

/-- **Keys of the perturbation sampler are valid**: for every perturbation `p` and every `z` with
`(I_W ⊗ g) z = d₁ δ₁ − M_F p`, the key `p + X z` satisfies `M_F k = d₁ δ₁`. No norm or
distribution hypothesis is used. -/
theorem validKey_of_isTrap {M : HelperMap S J} {mpk : MPK S Wb J Pos} {F : BP Pos}
    {X : Matrix (KCol Wb J S.τ S.E.W) (ZIdx S.τ S.E.W) R} (hX : IsTrap M mpk F X)
    (p : KCol Wb J S.τ S.E.W → R) (z : ZIdx S.τ S.E.W → R)
    (hz : gadZ z = keyTarget mpk - keyMat M mpk F *ᵥ p) : ValidKey M mpk F (p + X *ᵥ z) := by
  unfold ValidKey
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hX, gadMat_mulVec, hz, add_sub_cancel]

/-- The syndrome of `X z` is the gadget syndrome of `z`. -/
theorem keyMat_mulVec_trap {M : HelperMap S J} {mpk : MPK S Wb J Pos} {F : BP Pos}
    {X : Matrix (KCol Wb J S.τ S.E.W) (ZIdx S.τ S.E.W) R} (hX : IsTrap M mpk F X)
    (z : ZIdx S.τ S.E.W → R) : keyMat M mpk F *ᵥ (X *ᵥ z) = gadZ z := by
  rw [Matrix.mulVec_mulVec, hX, gadMat_mulVec]

/-! ### The real trapdoor -/

/-- **The real trapdoor matrix**: `σ_i(T)` on the `Ā` columns of the block `β_i`, the identity on
its gadget columns, zero on the blocks `η_{i,k}` and on the last `2τ` columns. -/
def realX (T : Matrix Wb (Fin S.τ) R) : Matrix (KCol Wb J S.τ S.E.W) (ZIdx S.τ S.E.W) R :=
  Matrix.of fun k ic => match k with
    | .inl (i, .inl w) => if i = ic.1 then S.E.σ (S.idx i) (T w ic.2) else 0
    | .inl (i, .inr c) => if i = ic.1 ∧ c = ic.2 then 1 else 0
    | .inr _ => 0

omit [Fintype Wb] [Fintype J] in
/-- `X_real z = (−realTrap z, z)`, with the identity block on gadget coordinates. -/
theorem realX_mulVec (T : Matrix Wb (Fin S.τ) R) (z : ZIdx S.τ S.E.W → R) :
    realX (J := J) T *ᵥ z = assemble (-realTrap T z) z := by
  funext k
  rcases k with ⟨i, w | c⟩ | q
  · simp only [Matrix.mulVec, dotProduct, realX, Matrix.of_apply, assemble, Pi.neg_apply,
      realTrap, neg_neg, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [Matrix.mulVec, dotProduct, realX, Matrix.of_apply, assemble,
      Fintype.sum_prod_type, ite_mul, zero_mul, one_mul]
    rw [Finset.sum_eq_single i (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp
  · simp only [Matrix.mulVec, dotProduct, realX, Matrix.of_apply, assemble, Pi.neg_apply,
      realTrap, neg_zero, zero_mul, Finset.sum_const_zero]

/-- **The real trapdoor**: `M_F X_real = I_W ⊗ g` for `B⁽¹⁾ = [Ā | g − Ā T]`. -/
theorem isTrap_realX (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos)
    (T : Matrix Wb (Fin S.τ) R) (hT : TrapOK mpk T) : IsTrap M mpk F (realX T) := by
  apply Matrix.mulVec_injective
  funext z
  rw [← Matrix.mulVec_mulVec, realX_mulVec, keyMat_mulVec_assemble, map_neg, gadMat_mulVec,
    ← realTrap_good M mpk F T hT z]
  abel

/-- The real trapdoor of `Setup`. -/
theorem isTrap_realX_setup (M : HelperMap S J) (r : SetupCoins S Wb J Pos) (F : BP Pos) :
    IsTrap M (setup r).1 F (realX (setup r).2.T) :=
  isTrap_realX M _ F _ (trapOK_setup r)

/-! ### The simulated trapdoor -/

section Sim

variable [DecidableEq J]

/-- **The simulated trapdoor matrix** of Lemma 11 on all the columns of `M_F`: `simX` on the short
columns and zero on the gadget columns of the blocks `β_i`. -/
def simXFull (M : HelperMap S J) (H1 : J → Col S.τ → R) (AF : Matrix (Fin 2) (Col S.τ) R)
    (Rh : SimMat Wb J S) : Matrix (KCol Wb J S.τ S.E.W) (ZIdx S.τ S.E.W) R :=
  Matrix.of fun k ic => assemble (fun p => simX M H1 AF Rh p ic) 0 k

omit [Fintype Wb] [Fintype J] in
theorem simXFull_mulVec (M : HelperMap S J) (H1 : J → Col S.τ → R)
    (AF : Matrix (Fin 2) (Col S.τ) R) (Rh : SimMat Wb J S) (z : ZIdx S.τ S.E.W → R) :
    simXFull M H1 AF Rh *ᵥ z = assemble (simX M H1 AF Rh *ᵥ z) 0 := by
  funext k
  rcases k with ⟨i, w | c⟩ | q <;>
    simp [Matrix.mulVec, dotProduct, simXFull, assemble]

/-- **The simulated trapdoor** (Lemma 11): `M_F X_sim = I_W ⊗ g`, for `F(x*) = 1` and `R̂_F` with
`δ₁ᵀ ⊗ A_F⁽¹⁾ − δ₁ᵀ ⊗ G⁽¹⁾ = L R̂_F`. -/
theorem isTrap_simXFull (M : HelperMap S J) (mpk : MPK S Wb J Pos) (F : BP Pos)
    {Rh : SimMat Wb J S}
    (h : SimForm M (abarOf mpk) (h1Of mpk) S.row0 S.row0 (keyPK M mpk F) 1 Rh) :
    IsTrap M mpk F (simXFull M (h1Of mpk) (keyPK M mpk F) Rh) := by
  ext i' ic
  have := congrFun (pubShort_simX M mpk F h ic) i'
  simpa [pubShort, Matrix.mulVec, dotProduct, Matrix.mul_apply, simXFull, gadMat] using this

/-- **`X_sim z` without the matrices `V_i`**: `X_sim z = (pOf(−R̂ w − e, w), 0)` for the backward
pass `(w, e) = revW b (liftU z)` of `PE.ExpLUT.SimTrapRev`, applied to the gadget sample itself. -/
theorem simXFull_mulVec_rev (M : HelperMap S J) (H1 : J → Col S.τ → R)
    (AF : Matrix (Fin 2) (Col S.τ) R) (Rh : SimMat Wb J S) (z : ZIdx S.τ S.E.W → R) :
    simXFull M H1 AF Rh *ᵥ z =
      assemble (pOf (-(Rh *ᵥ (revW (Wb := Wb) M H1 S.b le_rfl (liftU z)).1) -
          (revW M H1 S.b le_rfl (liftU z)).2)
        (revW (Wb := Wb) M H1 S.b le_rfl (liftU z)).1) 0 := by
  rw [simXFull_mulVec, simX_mulVec]

end Sim

/-! ### Entry bounds -/

section Bounds

variable {N : NormSpec S}

omit [Fintype Wb] [Fintype J] in
/-- **The entries of the real trapdoor**: at most `max(B_T, 1)`. -/
theorem matBnd_realX (h1 : N.nrm 1 ≤ 1) (T : Matrix Wb (Fin S.τ) R) {BT : ℕ}
    (hT : ∀ w c, N.nrm (T w c) ≤ BT) : MatBnd N (realX (J := J) T) (max BT 1) := by
  intro k ic
  rcases k with ⟨i, w | c⟩ | q
  · simp only [realX, Matrix.of_apply]
    split_ifs
    · exact ((N.nrm_σ _ _ (S.idx_odd _)).trans (hT _ _)).trans (le_max_left _ _)
    · simp [N.nrm_zero]
  · simp only [realX, Matrix.of_apply]
    split_ifs
    · exact h1.trans (le_max_right _ _)
    · simp [N.nrm_zero]
  · simp [realX, N.nrm_zero]

variable (S) in
/-- **The common entry bound**: `(D · + 1)^[b] max(B, 1)` for `‖R̂_F‖ ≤ B`. -/
def xBound (B : ℕ) : ℕ := (vBound S)^[S.b] (max B 1)

omit [Fintype Wb] [Fintype J] in
theorem one_le_xBound (B : ℕ) : 1 ≤ xBound S B := by
  unfold xBound
  have key : ∀ t, 1 ≤ (vBound S)^[t] (max B 1) := by
    intro t
    induction t with
    | zero => exact le_max_right _ _
    | succ t _ => rw [Function.iterate_succ_apply']; exact Nat.le_add_left _ _
  exact key _

omit [Fintype Wb] [Fintype J] in
/-- Closed form: `xBound S B + 1 ≤ D^b (max(B, 1) + 1)` for `D ≥ 2`. -/
theorem xBound_add_one_le (hD : 2 ≤ S.gfac) (B : ℕ) :
    xBound S B + 1 ≤ S.gfac ^ S.b * (max B 1 + 1) :=
  vBound_iterate_le hD _ _

omit [Fintype Wb] [Fintype J] in
theorem xBound_mono (B B' : ℕ) (h : B ≤ B') : xBound S B ≤ xBound S B' := by
  unfold xBound
  have key : ∀ t, (vBound S)^[t] (max B 1) ≤ (vBound S)^[t] (max B' 1) := by
    intro t
    induction t with
    | zero => exact max_le_max h le_rfl
    | succ t ih =>
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ ih) _
  exact key _

omit [Fintype Wb] [Fintype J] in
/-- **The entries of the simulated trapdoor**: at most `xBound S B`. -/
theorem matBnd_simXFull [DecidableEq J] (M : HelperMap S J) (H1 : J → Col S.τ → R)
    (h1 : N.nrm 1 ≤ 1) (hD : 1 ≤ S.gfac) (AF : Matrix (Fin 2) (Col S.τ) R) {Rh : SimMat Wb J S}
    {B : ℕ} (hR : MatBnd N Rh B) : MatBnd N (simXFull M H1 AF Rh) (xBound S B) := by
  intro k ic
  rcases k with ⟨i, w | c⟩ | q
  · exact matBnd_simX M H1 h1 hD AF hR (.inl (i, w)) ic
  · simp [simXFull, assemble, N.nrm_zero]
  · exact matBnd_simX M H1 h1 hD AF hR (.inr q) ic

omit [Fintype Wb] [Fintype J] in
/-- **The same bound for the real trapdoor**: a trapdoor `T` with entries of norm at most `1`
(binary) gives a matrix within the bound `xBound S B` of the simulated one, for every `B`. -/
theorem matBnd_realX_common (h1 : N.nrm 1 ≤ 1) (T : Matrix Wb (Fin S.τ) R)
    (hT : ∀ w c, N.nrm (T w c) ≤ 1) (B : ℕ) : MatBnd N (realX (J := J) T) (xBound S B) :=
  matBnd_mono (matBnd_realX h1 T hT) (by simpa using one_le_xBound (S := S) B)

end Bounds

end AdvancedCryptography.ExpLUT.MP12
