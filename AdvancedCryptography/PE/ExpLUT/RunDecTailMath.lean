import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.RunDecState

/-!
# The dot product of decryption, as computed by the circuit

The sum that `finalLoop` and `decTail` accumulate, written over positions in the words
(`tail_tB`, `tail_tE`, `tail_tI`), equals the dot product `(y_F − κ_F) ⬝ᵥ k_F` of `decryptRaw`
(`tail_math`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Encode
open SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim

noncomputable section

variable (D : Dims)

/-- The `B` block of exponent `i`: `Σ_a σ_i(ct_a − mpk_{BC + a}) key_{i BC + a}`. -/
def tail_tB (cv mv kv : ℕ → RR D.N D.K) (i : ℕ) : RR D.N D.K :=
  ∑ a ∈ Finset.range (BC D),
    sigmaE D.N D.K (2 ^ D.b) i (cv a - mv (BC D + a)) * kv (i * BC D + a)

/-- The helper block `(i, k)`: `Σ_a (σ_i(h_{k,a} − H_{k,1,a}) + g_a) key_{kE + …}`. -/
def tail_tE (cv mv kv gv : ℕ → RR D.N D.K) (i k : ℕ) : RR D.N D.K :=
  ∑ a ∈ Finset.range (C2 D),
    (sigmaE D.N D.K (2 ^ D.b) i (cv (ch D + k * C2 D + a) - mv (oH D + C2 D + k * M4 D + a)) +
      gv a) * kv (kE D + i * (J2 D * C2 D) + k * C2 D + a)

/-- All the blocks of exponent `i`. -/
def tail_tI (cv mv kv gv : ℕ → RR D.N D.K) (i : ℕ) : RR D.N D.K :=
  tail_tB D cv mv kv i + ∑ k ∈ Finset.range (J2 D), tail_tE D cv mv kv gv i k

theorem tail_sigma (i : ℕ) (x : Rg D) :
    sigmaE D.N D.K (2 ^ D.b) i x = (setting D).E.σ ((setting D).idx i) x := (sigma_idx D i x).symm

theorem tail_math {κ : ℕ} (mpk : MPKt D κ) (k : Keyt D) (ct : CTt D κ) (F : BP (Pos κ))
    (cv mv kv gv ccv Av : ℕ → RR D.N D.K)
    (hcv : ∀ p < nCT D κ, cv p = (ctList ct).getD p 0)
    (hmv : ∀ p < nMPK D κ, mv p = (mpkList mpk).getD p 0)
    (hkv : ∀ p < nKey D, kv p = (keyList k).getD p 0)
    (hg : ∀ c : Col D.K, gv (colIdx c) = (setting D).G 1 c)
    (hcc : ∀ c : Col D.K, ccv (colIdx c) = evalCiphertext (helperMap D) mpk F ct c)
    (hA : ∀ c : Col D.K, Av (C2 D + colIdx c) = keyPK (helperMap D) mpk F 1 c) :
    (cv (ccm D κ) - mv (od D κ + 1)) -
      ((∑ i ∈ Finset.range (2 ^ D.b), tail_tI D cv mv kv gv i) +
        ∑ a ∈ Finset.range (C2 D), (ccv a - Av (C2 D + a)) * kv (kL D + a)) =
      decryptRaw (helperMap D) mpk F k ct := by
  have hCT : nCT D κ = ch D + J2 D * C2 D + (D.b * CD D + κ * C2 D + κ * CD D + C2 D) + 1 := by
    simp only [nCT, ch, BC, J2, C2, CD]; ring
  have hccm : ccm D κ = ch D + J2 D * C2 D + (D.b * CD D + κ * C2 D + κ * CD D + C2 D) := by
    simp only [ccm, cc0, cci, ccb, cca]; ring
  have hMPK : nMPK D κ = oH D + J2 D * M4 D + (κ * C2 D + M4 D + κ * AD D + D.b * AD D) + 2 := by
    simp only [nMPK, oH, BC, J2, M4, C2, AD]; ring
  have hod : od D κ = oH D + J2 D * M4 D + (κ * C2 D + M4 D + κ * AD D + D.b * AD D) := by
    simp only [od, oAaut, oAin, oA0, oa]; ring
  have hKey : nKey D = kL D + C2 D := by
    simp only [nKey, kL, kE, BC, J2, C2]
  have hkE : kL D = kE D + 2 ^ D.b * (J2 D * C2 D) := by rw [kL, Nat.mul_assoc (2 ^ D.b) (J2 D)]
  have hkB : kE D = 2 ^ D.b * BC D := rfl
  have hoH : oH D = 2 * BC D := rfl
  have hch : ch D = BC D := rfl
  unfold decryptRaw
  rw [hcv _ (by omega), getD_ctList_cm, hmv _ (by omega), getD_mpkList_d1]
  congr 1
  unfold dotProduct
  simp only [Fintype.sum_sum_type]
  unfold tail_tI
  rw [Finset.sum_add_distrib, add_assoc]
  congr 1
  · rw [Finset.sum_range, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i => ?_
    unfold tail_tB
    symm
    refine sum_bcol_eq_range (D := D) _ _ fun c => ?_
    have h1 := bIdx_lt c
    have h2 : (i : ℕ) * BC D + bIdx c < 2 ^ D.b * BC D := mul_add_lt_mul i.isLt h1
    have hB : (mpkList mpk).getD (BC D + bIdx c) 0 = mpk.B 1 c := by
      simpa using getD_mpkList_B mpk 1 c
    simp only [Pi.sub_apply, decRow, decConst]
    rw [hcv _ (by omega), getD_ctList_b, hmv _ (by omega), hB, hkv _ (by omega),
      getD_keyList_B, tail_sigma, map_sub]
    rfl
  congr 1
  · rw [Finset.sum_range, Fintype.sum_prod_type]
    refine Fintype.sum_congr _ _ fun i => ?_
    rw [Fintype.sum_prod_type]
    symm
    refine sum_jh_eq_range (D := D) _ _ fun j => ?_
    unfold tail_tE
    symm
    refine sum_col_eq_range (D := D) _ _ fun c => ?_
    have h1 := mul_add_lt_mul (jIdx_lt j) (show colIdx c < C2 D from colIdx_lt c)
    have h1' := mul_add_lt_mul (jIdx_lt j) (show 1 * C2 D + colIdx c < M4 D by
      have := colIdx_lt c; simp only [M4, C2] at this ⊢; omega)
    have h2 := mul_add_lt_mul i.isLt h1
    have hH : (mpkList mpk).getD (oH D + C2 D + jIdx j * M4 D + colIdx c) 0 = mpk.H j 1 c := by
      have := getD_mpkList_H mpk j 1 c
      simp only [Fin.val_one] at this
      rw [← this]; congr 1; ring
    simp only [Pi.sub_apply, decRow, decConst]
    rw [hcv _ (by omega), getD_ctList_h, hmv _ (by omega), hH, hkv _ (by omega),
      getD_keyList_E, hg, tail_sigma, map_sub]
    ring_nf
    rfl
  · symm
    refine sum_col_eq_range (D := D) _ _ fun c => ?_
    have h1 : colIdx c < C2 D := colIdx_lt c
    simp only [Pi.sub_apply, decRow, decConst]
    rw [hcc, hA, hkv _ (by omega), getD_keyList_L]
    rfl

end

end AdvancedCryptography.ExpLUT.Arch
