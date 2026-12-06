import PE.Impl.RingBTVW.Params.FamilyNoise
import PE.Impl.RingBTVW.Params.Conf

/-! # Actual Ring-BTVW laws for the growing configuration -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Lattices Matrix AdvancedEncryption.RingBTVW.Fresh Cslib
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram AdvancedEncryption.PE.Gates
open AdvancedEncryption.PE.Gates.BPCircuit AdvancedEncryption.PE.Gates.BPWord
open scoped ENNReal

variable (n : ℕ)

private abbrev Coeffs := Coef (columns n) (TrapCol (digits n)) (degree n)
private abbrev halfWidth := 2 ^ (boxBits n - 1)
private abbrev shift := 2 ^ shiftBits n
abbrev radius := halfWidth n - 1 - shift n

theorem box_fits : 2^(boxBits n) ≤ 2^(modulusBits n) := by
  apply Nat.pow_le_pow_right (by decide)
  rw [modulusBits_eq]; unfold boxBits; norm_num; omega

theorem box_pos : 1 ≤ boxBits n := by
  unfold boxBits; have := pow_pos (scale_pos n) 2; omega

private theorem box_margin : shiftBits n + 3 ≤ boxBits n - 1 := by
  unfold shiftBits boxBits
  have : 0 < (scale n)^2 := pow_pos (scale_pos n) _
  omega

private theorem shift_margin : 2 * shift n + 2 ≤ halfWidth n := by
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (box_margin n))
  rw [pow_add]; change 2 * shift n + 2 ≤ shift n * 8
  have : 0 < shift n := by apply Nat.two_pow_pos
  omega

private def firstColumn : Col (digits n) := (0, ⟨0, Nat.succ_pos _⟩)

private noncomputable abbrev decomp (u : Rg (degree n) (modulusBits n)) : Col (digits n) → Rg (degree n) (modulusBits n) :=
  fun c => (Sdw (N := degree n) (digit_capacity n)).Γ₁.ginv (Matrix.of fun _ _ => u) c (firstColumn n)

/-- The algorithmic parameters passed to Setup, KeyGen, Enc and Dec. -/
noncomputable def config : Conf (degree n) (modulusBits n) (digits n) where
  hN := Nat.two_pow_pos _
  d := columns n
  χc := ModuleLWE.coeffLaw _ (.cbd 16)
  mχ := 32
  hχ := BitLaw.cbd 16
  w := floodBits n
  mB := Fintype.card (Coeffs n) * boxBits n
  emb := keyEmb _ (box_fits n) _ rfl
  Small := keyBall _ _ _ _ (radius n)
  dec := decomp n
  L := bpLen

private noncomputable def inner := keyBall (2 ^ modulusBits n) (columns n) (TrapCol (digits n))
  (degree n) (halfWidth n - 1 - 2 * shift n)

theorem abort_le_index :
    ((((config n).Big.card - (inner n).card : ℕ) : ℝ≥0∞) / (config n).Big.card) ≤
      ((2 : ℝ≥0∞)^n)⁻¹ := by
  have h4 := Params.Gen.four_τ_le (shiftBits n)
  exact abort_le (d := columns n) (Wt := TrapCol (digits n)) (N := degree n)
    (boxBits n) (shift n) n (box_fits n) (box_pos n) _ rfl
    (h4.trans (Nat.pow_le_pow_right (by decide) ((box_margin n).trans (Nat.sub_le ..)))) (abort_prod n)

theorem decomp_ok (u : Rg (degree n) (modulusBits n)) :
    gadgetMap (S := Sdw (N := degree n) (digit_capacity n)) ((config n).dec u) = u := by
  have h := congrFun (congrFun ((Sdw (N := degree n) (digit_capacity n)).Γ₁.mul_ginv
    (Matrix.of fun _ _ => u)) 0) (firstColumn n)
  simp only [Matrix.mul_apply, Matrix.of_apply] at h
  exact h

theorem decomp_short (u : Rg (degree n) (modulusBits n)) (i : Col (digits n)) :
    cnorm ((config n).dec u i) ≤ 1 :=
  cnorm_gadgetOf_binary_ginv_le (digit_capacity n).le (fun _ : Fin 1 => (0 : Fin 2)) (fun _ _ _ => Subsingleton.elim ..) (Matrix.of fun _ _ => u) i (firstColumn n)

theorem error_short : ∀ e ∈ (config n).χc.support, zabs e ≤ 16 := by
  intro e he
  change e ∈ (ModuleLWE.coeffLaw (2 ^ modulusBits n) (.cbd 16)).support at he
  simp only [ModuleLWE.coeffLaw, PMF.mem_support_map_iff] at he
  obtain ⟨ab, -, rfl⟩ := he
  rw [← Int.cast_sub]
  apply (zabs_intCast_le _).trans
  have h1 := Finset.card_le_univ (Finset.univ.filter fun i => ab.1 i)
  have h2 := Finset.card_le_univ (Finset.univ.filter fun i => ab.2 i)
  simp only [Fintype.card_fin] at h1 h2
  omega

theorem shifted_into_big {v T : KeyShort (Fin (columns n)) (TrapCol (digits n))
      (Rg (degree n) (modulusBits n))} (hv : v ∈ (config n).Small)
    (hT : ∀ i, zabs (keyEquiv T i) ≤ shift n) : v + T ∈ (config n).Big :=
  keyBall_subset_big (boxBits n) (box_fits n) (box_pos n) _ rfl
    (keyBall_mono (Params.box_arith _ _ (shift_margin n)).2.1 (add_mem_keyBall hv hT))

theorem realTrap_short (v : PK (digit_capacity n) (config n) × SKey (digit_capacity n) (config n))
    (hv : v ∈ (setupM (digit_capacity n) (config n)).support)
    (B : Matrix (Fin 1) (Col (digits n)) (Rg (degree n) (modulusBits n))) (u : Rg (degree n) (modulusBits n)) :
    ∀ i, zabs (keyEquiv (realTrap (Wd := Fin (columns n)) (S := Sdw (N := degree n) (digit_capacity n))
      (trapMat v.2.2.1 v.2.2.2) B ((config n).dec u)) i) ≤ shift n := by
  obtain ⟨he, ht⟩ := setup_trapdoor_short _ _ (error_short n) v hv
  obtain ⟨-, h⟩ := cnorm_realTrap_le _ (config n) (by norm_num) v.2.2.1 v.2.2.2 he ht B _
    (decomp_short n u)
  refine zabs_keyEquiv_le (fun i => ?_) (fun i => (h i).trans (real_shift n))
  show cnorm ((0 : Fin (columns n) → Rg (degree n) (modulusBits n)) i) ≤ shift n
  simp [cnorm_zero]

/-- For every valid authorized program every emitted message bit decrypts with failure ≤ 2^-n. -/
theorem decrypts (x : PUniv.Attr) (C : List Bool) (hC : ValidC C) (hev : output (tablesOf C) x = false)
    (b : Bool) :
    1 - ((2 : ℝ)^n)⁻¹ ≤ (((setupM (digit_capacity n) (config n)).bind fun v =>
      (keyM (digit_capacity n) (config n) v.2 C).bind fun sk =>
        (encM (digit_capacity n) (config n) v.1 x b).map fun ct =>
          decM (digit_capacity n) (config n) sk C ct) [b]).toReal := by
  have hb := Params.box_arith _ _ (shift_margin n)
  apply scheme_bound (digit_capacity n) (config n) (Nat.two_pow_pos _) (decomp_ok n)
    (2^floodBits n) (radius n) (inner n) _ _ _ (abort_le_index n) _ _ _ _ x C hC hev b
  · exact (keyBall_mono hb.1).trans (keyBall_subset_big _ (box_fits n) (box_pos n) _ rfl)
  · intro v hv C _ y hy u
    exact shifted_into_big n hy (realTrap_short n v hv _ u)
  · intro v hv C _ y hy u
    exact keyBall_mono hb.2.2.1 (sub_mem_keyBall hy (realTrap_short n v hv _ u))
  · intro y hy
    exact cnorm_of_mem_keyBall hy
  · intro u i
    exact (decomp_short n u i).trans hb.2.2.2.1
  · apply coins_short _ _ (error_short n)
    exact (show 16 = 2^4 by decide).le.trans (Nat.pow_le_pow_right (by decide)
      (by change 4 ≤ 768 * scale n; have := scale_pos n; omega))
  · intro C _
    apply noise_ok n _ ((depth_bpPred _).trans (by decide))
    exact (Nat.sub_le ..).trans ((Nat.sub_le ..).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

end AdvancedEncryption.RingBTVW.Family
