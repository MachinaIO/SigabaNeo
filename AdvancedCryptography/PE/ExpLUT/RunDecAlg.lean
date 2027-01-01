import PE.ExpLUT.Dims
import SigabaNeoStd.Circuit.RingOps.Component
import PE.ExpLUT.Scheme
import PE.ExpLUT.Canonical

/-!
# Algebraic bridges between the Component ring functions and the setting

For generic dimensions `D : Dims`, the ring functions of the Components (`SigabaNeoStd.Circuit.RingOps.Component`: `gad`,
`binaryDigit`, `sigmaE`, `lutc`, `rcoefs`, `decodeZMod`) agree with the abstract operations of the
setting `setting D` (`PE.ExpLUT.Dims`): the gadget `G` and its decomposition `G⁻¹`, the digits of
a matrix, the automorphisms `σ_{g^j}` (in particular the basis automorphisms `kf`, `ki`), the table
coefficients `α_{g^j,L}`, `v_{g^j,L}` (and `BP.coefs`), and decoding.

The ring `Rg D = ℤ_{2^K − 1}[X]/(X^N + 1)` is definitionally `RR D.N D.K`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.RingOps
open SigabaNeo SigabaNeo.Lattices Dim Cslib Matrix

variable (D : Dims)

/-- `Rg D` is `RR D.N D.K`. -/
theorem Rg_eq_RR : Rg D = RR D.N D.K := rfl

/-- The gadget entry of the Components is the gadget entry of the setting. -/
theorem gad_eq (i : Fin D.K) : gad D.N D.K i = (setting D).D.g i := rfl

/-- `G⁻¹` of the setting is the binary decomposition of the entries. -/
theorem ginv_eq_binaryDigit (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (r : Fin 2)
    (i : Fin D.K) (c : Col D.K) :
    (setting D).ginv A (r, i) c = binaryDigit (A r c) i :=
  ginv_apply (S := setting D) A (r, i) c

/-- The digits of a matrix are binary digits of its entries. -/
theorem digits_eq (C : Matrix (Fin 2) (Col (setting D).τ) (Rg D)) (t : Dig (setting D).τ) :
    digits (setting D) C t = binaryDigit (C t.1 t.2.1) t.2.2 := rfl

/-- The gadget matrix of the setting. -/
theorem G_eq (a : Fin 2) (c : Col D.K) :
    (setting D).G a c = if a = c.1 then gad D.N D.K c.2 else 0 :=
  G_apply (S := setting D) a c

/-- `σ_{g^j}` of the setting is `sigmaE` with `W = 2^b`. -/
theorem sigma_idx (j : ℕ) (x : Rg D) :
    (setting D).E.σ ((setting D).idx j) x = sigmaE D.N D.K (2 ^ D.b) j x := by
  show autσ D.N (gGen D.N (2 ^ D.b) ^ j) x = aut D.N (gGen D.N (2 ^ D.b) ^ j) x
  exact autσ_of_odd (odd_gGen_pow D.W_dvd j) x

/-- The basis automorphism `g_t = g^{2^t}`. -/
theorem sigma_kf (t : ℕ) (x : Rg D) :
    (setting D).E.σ ((setting D).kf t) x = sigmaE D.N D.K (2 ^ D.b) (2 ^ t) x :=
  sigma_idx D (2 ^ t) x

/-- The inverse basis automorphism `g^{W − 2^t}`. -/
theorem sigma_ki (t : ℕ) (x : Rg D) :
    (setting D).E.σ ((setting D).ki t) x = sigmaE D.N D.K (2 ^ D.b) (2 ^ D.b - 2 ^ t) x :=
  sigma_idx D (2 ^ D.b - 2 ^ t) x

/-- `lutCoef` of the setting at `g^j` is `lutc`. -/
theorem lutCoef_eq (c : ℕ → Rg D) (j : ℕ) :
    (setting D).E.lutCoef c ((setting D).idx j) = lutc D.N D.K D.b c j := by
  unfold ExpRing.lutCoef ExpRing.lutCoefOf lutc
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [sigma_idx]
  rfl

/-- The coefficients `α_{g^j,L}` are `lutc` of the monomials `X^{L(i)}`. -/
theorem alphaCoef_eq (L : ℕ → ℕ) (j : ℕ) :
    alphaCoef (S := setting D) L j = lutc D.N D.K D.b (fun i => monoX D.N ^ L i) j :=
  lutCoef_eq D _ j

/-- The coefficients `v_{g^j,L}` are `lutc` of the constants `L(i)`. -/
theorem vCoef_eq (L : ℕ → ℕ) (j : ℕ) :
    vCoef (S := setting D) L j = lutc D.N D.K D.b (fun i => ((L i : ℕ) : RR D.N D.K)) j :=
  lutCoef_eq D _ j

/-- The table coefficients of a branching program. -/
theorem coefs_eq {Pos : Type*} (F : BP Pos) (i j : ℕ) :
    F.coefs (setting D) i j =
      if i + 1 < F.T then lutc D.N D.K D.b (fun u => monoX D.N ^ F.table i u) j
      else lutc D.N D.K D.b (fun u => ((F.table i u : ℕ) : RR D.N D.K)) j := by
  unfold BP.coefs
  split_ifs
  · exact alphaCoef_eq D _ j
  · exact vCoef_eq D _ j

/-- The constant coefficient read back from the canonical coefficients. -/
theorem rcoefs_getD_zero (v : Rg D) :
    (rcoefs D.N D.K v).getD 0 0 = (v.coeffs ⟨0, D.N_pos⟩).val := by
  have hq : (v.coeffs ⟨0, D.N_pos⟩).val < 2 ^ D.K := (ZMod.val_lt _).trans_le D.q_le
  simp only [rcoefs, List.getD_eq_getElem?_getD, List.getElem?_ofFn, D.N_pos]
  exact Nat.mod_eq_of_lt hq

/-- **Decoding**: `Decode` of the canonical coefficients is `decodeBit`. -/
theorem decode_rcoefs (v : Rg D) :
    decodeZMod (modQ D.K) ((((rcoefs D.N D.K v).getD 0 0 : ℕ)) : ZMod (modQ D.K)) =
      decodeBit D.N_pos v := by
  rw [rcoefs_getD_zero, ZMod.natCast_zmod_val]
  rfl

end AdvancedCryptography.ExpLUT.Arch
