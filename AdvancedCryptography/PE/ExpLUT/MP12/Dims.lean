import PE.ExpLUT.MP12.Keys
import PE.ExpLUT.MP12.Gaussian
import PE.ExpLUT.Bounds.Correct

/-!
# Bounds on the two trapdoor matrices of ExpLUT

The real and simulated matrices have entries bounded by `2^shiftBits`.
The shape bounds control the total scalar sampling error and the size
of the correction using binary gadget digits.
-/

namespace AdvancedCryptography.ExpLUT.MP12

open SigabaNeo.Probability.PowerBounds
open Cslib SigabaNeo.Lattices SigabaNeo.Lattices.Trapdoor.MP12 Matrix Dim Bounds Samplers

variable (S κ : ℕ)

/-! ### The common entry bound -/

/-- **The common entry bound is at most `2^{shiftBits}`**, for programs of at most `κ` steps. -/
theorem xBound_le {T : ℕ} (hT : T ≤ κ) :
    xBound (setting (dims S κ)) ((stepBound (setting (dims S κ)) 1 1 1)^[T] 1) ≤
      2 ^ shiftBits S κ := by
  have hs := sim_shift_le S κ hT
  set B := (stepBound (setting (dims S κ)) 1 1 1)^[T] 1
  have h := xBound_add_one_le (S := setting (dims S κ)) (two_le_gfac _) B
  have hpos : 1 ≤ (setting (dims S κ)).E.W * (setting (dims S κ)).τ * (setting (dims S κ)).E.n :=
    Nat.mul_pos (Nat.mul_pos (one_le_W (dims S κ)) (dims S κ).K_pos) (dims S κ).N_pos
  have hm : max B 1 + 1 ≤ B + 2 := by omega
  calc xBound (setting (dims S κ)) B
      ≤ (setting (dims S κ)).gfac ^ (setting (dims S κ)).b * (B + 2) :=
        le_trans (by omega) (h.trans (Nat.mul_le_mul_left _ hm))
    _ ≤ (setting (dims S κ)).E.W * (setting (dims S κ)).τ * (setting (dims S κ)).E.n *
          ((setting (dims S κ)).gfac ^ (setting (dims S κ)).b * (B + 2)) :=
        Nat.le_mul_of_pos_left _ hpos
    _ ≤ _ := hs

/-- **The real trapdoor matrix** of a binary `T` has entries within `2^{shiftBits}`. -/
theorem cnorm_realX_le
    (T : Matrix (Wb (dims S κ)) (Fin (setting (dims S κ)).τ) (Rg (dims S κ)))
    (hT : ∀ w c, cnorm (T w c) ≤ 1) (k : KColt (dims S κ)) (ic : ZI (dims S κ)) :
    cnorm (realX (J := Jh (dims S κ)) T k ic) ≤ 2 ^ shiftBits S κ :=
  (matBnd_realX_common (N := normD (dims S κ)) (cnorm_one_le _) T hT
    ((stepBound (setting (dims S κ)) 1 1 1)^[0] 1) k ic).trans (xBound_le S κ (Nat.zero_le κ))

/-- **The simulated trapdoor matrix** has entries within `2^{shiftBits}`, for binary programming
and a program of at most `κ` steps. -/
theorem cnorm_simXFull_le (mpk : MPKt (dims S κ) κ) (ct : CTt (dims S κ) κ) (F : BP (Pos κ))
    (hT : F.T ≤ κ) (x : Pos κ → ℕ)
    (zr : PrI (setting (dims S κ)) (Pos κ) → Wb (dims S κ) → Bool) (k : KColt (dims S κ))
    (ic : ZI (dims S κ)) :
    cnorm (simXFull (helperMap (dims S κ)) (h1Of mpk) (keyPK (helperMap (dims S κ)) mpk F)
      (simKey (helperMap (dims S κ)) mpk F ct x (progOf zr)) k ic) ≤ 2 ^ shiftBits S κ := by
  have h1 := cnorm_one_le (dims S κ)
  have hD := two_le_gfac (dims S κ)
  have hR := matBnd_simKey (N := normD (dims S κ)) (helperMap (dims S κ)) h1 (by omega) mpk F ct
    x (progBnd_progOf (normD (dims S κ)) h1 zr)
  exact (matBnd_simXFull (N := normD (dims S κ)) (helperMap (dims S κ)) _ h1 (by omega) _ hR
    k ic).trans (xBound_le S κ hT)

/-! ### The shape -/

theorem flatRows_ZI (D : Dims) : flatRows (ZI D) D.N = 2 ^ D.b * D.K * D.N := by
  rw [flatRows, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
    Fintype.card_fin]
  rfl

theorem flatRows_KI_le : flatRows (KColt (dims S κ)) (dims S κ).N ≤ 2 ^ (9 * E S κ) := by
  rw [flatRows, Fintype.card_prod, Fintype.card_fin]
  exact pmono (pmul (card_KCol_le S κ) (N_le S κ)) (by omega)

theorem flatRows_ZI_le : flatRows (ZI (dims S κ)) (dims S κ).N ≤ 2 ^ (5 * E S κ) := by
  rw [flatRows_ZI]
  exact pmono (pmul (pmul (W_le S κ) (K_le S κ)) (N_le S κ)) (by omega)

end AdvancedCryptography.ExpLUT.MP12
