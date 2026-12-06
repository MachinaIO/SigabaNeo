import PE.Impl.RingBTVW.Params.FamilyConf
import PE.Impl.RingBTVW.Params.Stat
import PE.Impl.RingBTVW.SimKeyGame

/-! # Statistical losses in the growing Ring-BTVW hybrids -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Lattices Matrix AdvancedEncryption.RingBTVW.Fresh Cslib Cslib.Probability
open AdvancedEncryption.PE
open AdvancedEncryption.RingBTVW.Concrete (pow_mul_le)
open scoped ENNReal

variable (n : ℕ)

private noncomputable abbrev S := Sdw (N := degree n) (digit_capacity n)
private noncomputable abbrev c := config n

private theorem jc_le : Fintype.card (JC (S n)) ≤ 2^(130*scale n) := by
  have hs := scale_pos n
  have hd := digits_le n
  have hcube : 8*(digits n)^3 ≤ 2^(3 + 28*scale n*3) := by
    rw [pow_add, pow_mul]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hd _)
  exact Params.card_JC_le (digit_capacity n) (by decide : 128 ≤ 2^7) hcube (degree_le n) (by omega)

private theorem hc_le : Fintype.card (HC (S n)) ≤ 2^(131*scale n) := by
  have hs := scale_pos n
  apply le_trans (Params.card_HC_le (digit_capacity n) (jc_le n) ?_)
    (Nat.pow_le_pow_right (by decide) (show 130*scale n + 1 ≤ 131*scale n by omega))
  apply le_trans _ (Nat.pow_le_pow_right (by decide) (show 28*scale n + 8 ≤ 130*scale n by omega))
  rw [pow_add]
  change 128*(2*digits n) ≤ 2^(28*scale n) * 256
  have := digits_le n
  omega

private theorem card_ring : Fintype.card (Rg (degree n) (modulusBits n)) = 2^(modulusBits n * degree n) := by
  rw [Fintype.card_congr Negacyclic.coeffsEquiv, Fintype.card_fun, Fintype.card_fin, ZMod.card, ← pow_mul]

theorem delta_one : delta1 (S n) (Fin (c n).d) ≤ ((2 : ℝ≥0∞)^(368*scale n))⁻¹ := by
  rw [← Params.ofReal_inv_two_pow, delta1]
  apply ENNReal.ofReal_le_ofReal
  have hc : (Fintype.card (Fin 1 → Rg (degree n) (modulusBits n)) : ℝ) =
      (2 : ℝ)^(modulusBits n * degree n) := by
    rw [Fintype.card_fun, card_ring, Fintype.card_fin, pow_one]; push_cast; rfl
  rw [hc, Fintype.card_fin]
  apply Params.lhl_le_gen (jc_le n) (s := 500*scale n)
  · change _ ≤ columns n
    have := hash_entropy n
    omega
  · omega

theorem delta_six : delta6 (S n) (Fin (c n).d) ≤ ((2 : ℝ≥0∞)^(368*scale n))⁻¹ := by
  rw [← Params.ofReal_inv_two_pow, delta6]
  apply ENNReal.ofReal_le_ofReal
  have hc : (Fintype.card (Fin 2 → Rg (degree n) (modulusBits n)) : ℝ) =
      (2 : ℝ)^(2*(modulusBits n * degree n)) := by
    rw [Fintype.card_fun, card_ring, Fintype.card_fin, ← pow_mul, mul_comm _ 2]; push_cast; rfl
  rw [hc, Fintype.card_fin]
  exact Params.lhl_le_gen (hc_le n) (s := 500*scale n) (by change 2*_ + 2*(500*scale n) ≤ columns n; have := hash_entropy n; omega) (by omega)

theorem flood : ∀ rest ∈ (lawRestC (digit_capacity n) (c n)).support,
    ∀ w : JC (S n) → (Fin (c n).d → Bool),
      CloseTo ((lawEc (digit_capacity n) (c n)).map fun e j => e j + rest.2.1 * wMat w j)
        (lawEc (digit_capacity n) (c n)) (((2 : ℝ≥0∞)^(490*scale n))⁻¹) := by
  intro rest hrest w
  have he : rnorm rest.2.1 ≤ 16 := by
    simp only [lawRestC, lawRestNF, PMF.monad_bind_eq_bind, PMF.monad_pure_eq_pure,
      PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hrest
    obtain ⟨σ, -, u₀, -, e₀, he₀, ea, -, ez, -, Rm, -, e', -, rfl⟩ := hrest
    exact rowLaw_short (fun a ha => polyOf_short (error_short n) ha) he₀
  have : NeZero (2^(c n).w) := ⟨by positivity⟩
  apply CloseTo.mono (flood_hyp (S := S n) (2^(c n).w) 16 rest.2.1 he w)
  rw [← Params.ofReal_inv_two_pow]
  apply ENNReal.ofReal_le_ofReal
  have hA := pow_mul_le (pow_mul_le (jc_le n) (degree_le n))
    (pow_mul_le (pow_mul_le (columns_le n) (degree_le n)) (le_refl (2^4)))
  have hb := Params.rpow_div_le hA (b := 490*scale n) (w := floodBits n)
    (by unfold floodBits; have := scale_pos n; omega)
  rw [Fintype.card_fin]
  push_cast at hb ⊢
  exact hb

/-- Real and simulated key generation stay inside the sampled box for all permitted programs. -/
theorem realCovered : RealCovered (digit_capacity n) (config n) := by
  intro v hv C _
  obtain ⟨ht, -⟩ := msk_trapdoor _ v hv
  exact ⟨realTrap_spec _ _ v.1 _ ht _, fun y hy u =>
    shifted_into_big n hy (realTrap_short n v hv _ u)⟩

theorem simCovered : SimCovered (digit_capacity n) (config n) := by
  intro d hv C _ _ y hy u
  apply shifted_into_big n hy
  obtain ⟨h₁, h₂⟩ := cnorm_simTrap_le_depth (Wt := TrapCol (digits n)) (digit_capacity n)
    d.Rm (attrBits d.x) d.W d.Ψ d.mpk.Bj (predC C) hv.2.2.1 hv.2.2.2 ((config n).dec u)
    (decomp_short n u) (D := 1054) ((AdvancedEncryption.PE.Gates.BPCircuit.depth_bpPred _).trans (by decide))
  exact zabs_keyEquiv_le (fun i => (h₁ i).trans (sim_shift n le_rfl))
    (fun i => (h₂ i).trans (sim_shift n le_rfl))

end AdvancedEncryption.RingBTVW.Family
