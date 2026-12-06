import PE.Impl.RingBTVW.Params.FamilyConf
import PE.Impl.RingBTVW.ImplP
import PE.Impl.RingBTVW.Prog.CfX
import PE.Impl.RingBTVW.Prog.WfB2SCoinFree
import PE.Impl.RingBTVW.Prog.WfSpecBridge
import PE.Impl.RingBTVW.Prog.KeyCfgP
import PE.Impl.RingBTVW.Prog.SetupEncCost

/-! # Compiled Ring-BTVW machines at each family index -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.Algo SigabaNeo.Tape
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Algo AdvancedEncryption.PE
open SigabaNeo.Encode

variable (n : ℕ)

theorem modulus_ge_six : 6 ≤ modulusBits n :=
  (by decide : 6 ≤ 2^27).trans (Nat.pow_le_pow_right (by decide) (by omega))

instance : NeZero (config n).d := ⟨(Nat.two_pow_pos _).ne'⟩

/-- The actual centered-binomial tape sampler at this modulus width. -/
def sampler : ChiSampler (config n) where
  P := cbdP 16 6 (modulusBits n)
  law := law_cbdP 16 6 _ (by decide) (modulus_ge_six n) (by decide)
  wf := wf_cbdP ..
  pres6 := preserves_cbdP _ _ _ ⟨by decide, by decide, by decide, by decide⟩
  B := bCbd 16 6 (modulusBits n)
  atb := atbb_cbdP _ _ _

noncomputable def keyCfg : KeyCfg :=
  ⟨boxBits n, (config n).mB, toBits (modulusBits n) (radius n)⟩

theorem keyCfg_valid : (keyCfg n).Valid (digit_capacity n) (config n) where
  h0 := Nat.succ_pos _
  hK0 := Nat.two_pow_pos _
  hB := box_fits n
  hm := by rw [nCoef_eq_card]; rfl
  hBig := by
    exact (univ_map_keyEmbE_eq (d := columns n) (Wt := TrapCol (digits n)) (N := degree n)
      (boxBits n) (box_fits n) (config n).mB (by rw [nCoef_eq_card]; rfl) rfl).symm
  hsl := length_toBits ..
  hSmall := by
    change _ = keyBall _ _ _ _ (val (toBits _ _))
    rw [val_toBits, Nat.mod_eq_of_lt]
    · rfl
    · apply lt_of_le_of_lt (Nat.sub_le ..)
      apply lt_of_le_of_lt (Nat.sub_le ..)
      exact lt_of_lt_of_le (Nat.pow_lt_pow_right (by decide) (by have := box_pos n; omega)) (box_fits n)
  hdec := rfl

private theorem d_ge_three : 3 ≤ (config n).d :=
  (by decide : 3 ≤ 2^65).trans (Nat.pow_le_pow_right (by decide) (by omega))

private theorem key_stash : lenT (degree n) (modulusBits n) (digits n) + 1 ≤ lenZ (config n) := by
  change rowL _ _ _ + degree n * modulusBits n + 1 ≤ (columns n - 1) * rowL _ _ _
  have hQ := Nat.mul_pos (Nat.two_pow_pos (36+4*roundLog n)) (Nat.two_pow_pos (27+2*roundLog n))
  change 0 < degree n * modulusBits n at hQ
  have hr : degree n * modulusBits n + 1 ≤ rowL (degree n) (modulusBits n) (digits n) := by
    unfold rowL digits
    nlinarith
  have hd : 2 ≤ columns n - 1 := by have := d_ge_three n; change 3 ≤ columns n at this; omega
  have := Nat.mul_le_mul_right (rowL (degree n) (modulusBits n) (digits n)) hd
  omega

private theorem dec_stash : lenKA (digit_capacity n) (config n) + degree n * modulusBits n + 1 ≤
    lenZ (config n) := by
  have ha : (Encode.Enum.list (α := (Sdw (N := degree n) (digit_capacity n)).Attr)).length = nA := Algo.len_fin _
  simp only [lenKA, lenZ, rowL, lPsi, fixLen, fencLen, Encode.Enum.length_prod,
    Algo.len_fin, Algo.len_col, Algo.len_trapCol, ha]
  simp only [show (config n).d = columns n from rfl, show nA = 128 from rfl]
  have hQ : 0 < degree n * modulusBits n := Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have hdk : 522 * digits n + 6 ≤ 2 * (columns n - 1) := by
    rw [digits, modulusBits_eq, columns_eq]
    have h₁ : (scale n)^2 ≤ (scale n)^6 := Nat.pow_le_pow_right (scale_pos n) (by decide)
    have h₂ := pow_pos (scale_pos n) 2
    omega
  have hk : 2 ≤ digits n := by unfold digits; have := modulus_ge_six n; omega
  generalize degree n * modulusBits n = Q at *
  have hd : 0 < columns n := Nat.two_pow_pos _
  obtain ⟨D, hD⟩ : ∃ D, columns n = D+1 := ⟨columns n-1, by omega⟩
  rw [hD, Nat.add_sub_cancel] at hdk ⊢
  have h₁ : 4 * D * Q ≤ 2 * digits n * D * Q := by
    have := Nat.mul_le_mul_right (D*Q) (show 4 ≤ 2*digits n by omega)
    nlinarith
  have h₂ := Nat.mul_le_mul_right Q (show 2*D + 522*digits n + 6 ≤ 4*D by omega)
  nlinarith

noncomputable abbrev stream := wfB2S (digit_capacity n) (config n) (2^50) 512

theorem stream_spec : WfSpecS (digit_capacity n) (config n) (stream n) 512 :=
  wfSpecS_of_wfSpecR (wfSpecR_wfB2S _ _ (2^50) 512 (Nat.two_pow_pos _) (Nat.two_pow_pos _))
    (by decide) le_rfl

noncomputable def machines : Machines (digit_capacity n) (config n) :=
  machinesP _ _ (sampler n)
    (bfSpec_bfX (d_ge_three n) (key_stash n) (stream_spec n))
    (cfSpec_cfX (d_ge_three n) (dec_stash n) (stream_spec n) (coinFree_wfB2S _ _ _ _))
    (keyCfg n) (keyCfg_valid n) (by have := modulus_ge_six n; omega)

noncomputable def implementation : Impl PE.sig := impl (digit_capacity n) (config n) (machines n)

end AdvancedEncryption.RingBTVW.Family
