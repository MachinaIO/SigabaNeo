import PE.ExpLUT.RunKeyGenC2Lemmas

noncomputable section

/-!
# The key of the perturbation sampler (`keyMidC2`, the loop)

For every exponent `i < W`, the gadget coordinates `z_i` are added to the gadget coordinates of the
block `β_i` and the shift `σ_i(T) z_i` to its short coordinates: after the loop, `key` holds
`p + X z` for the real trapdoor matrix `X` (`gk_last`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-! ### The nodes -/

/-- The body of the loop. -/
def body1 : Node := .seq [
  .call ⟨RAdd, RAdd.tm⟩ ["K", "N", "K"] [{ buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } }, { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } }] [{ buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } }],
  .call ⟨Aut, Aut.tm⟩ ["Tn", "N", "K", "W", "i", 0] [{ buf := "tr", idx := { base := 0, terms := [] } }] [{ buf := "sT", idx := { base := 0, terms := [] } }],
  .call ⟨MatMulT, MatMulT.tm⟩ ["mb", "K", 1, "N", "K"] [{ buf := "sT", idx := { base := 0, terms := [] } }, { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["mb", "N", "K"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }, { buf := "sB", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]]

/-- The output nodes. -/
def unp1 : Node :=
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }]
def unp2 : Node :=
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }]
def frameN : Node :=
  .call ⟨Frame, Frame.tm⟩ ["Lsk"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }]

theorem keyMidC2_eq :
    keyMidC2 = [.loop "i" "W" body1, unp1, unp2, frameN] := rfl

theorem safeAll_append_right {impl : Implementation} {κ : ℕ} {env : String → ℕ} :
    ∀ (l1 l2 : List Node), SafeAll impl κ (l1 ++ l2) env → SafeAll impl κ l2 env
  | [], _, h => h
  | _ :: l1, l2, h => safeAll_append_right l1 l2 h.2

theorem safe_C2 (S κ : ℕ) : SafeAll (explutCircuit S) κ keyMidC2 (envG S κ) := by
  have h := safe_keyMid S κ
  rw [keyMid_split] at h
  exact safeAll_append_right _ _ h

/-! ### Sizes -/

section Sizes

variable (S κ : ℕ)

theorem hBC : envG S κ "BC" = (dims S κ).mb + (dims S κ).K := by rw [env_BC, envD_mb, envD_K]
theorem hTn : envG S κ "Tn" = (dims S κ).mb * (dims S κ).K := by rw [env_Tn, envD_mb, envD_K]
theorem hKC : envG S κ "KC" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) +
    2 ^ (dims S κ).b * (2 * (dims S κ).b) * (2 * (dims S κ).K) + 2 * (dims S κ).K := by
  rw [envD_KC]; rfl

end Sizes

/-! ### The key after the loop -/

section Generic

variable (D : Dims)

/-- The key buffer after `k` rounds of the loop: blocks below `k` from `k1`, the rest from `k0`. -/
noncomputable def Gk (k1 k0 : Keyt D) (k r : ℕ) : Rg D :=
  if r < k * (D.mb + D.K) then keyF D k1 r else keyF D k0 r

/-- The key of the perturbation `p` with the gadget coordinates `z`: `p + X z`. -/
noncomputable def kOf (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Keyt D) : Keyt D :=
  p + assemble (-realTrap T z) z

/-- The key buffer after the first node of round `k`: `z_k` added to the gadget coordinates of
the block `β_k`. -/
noncomputable def Gz (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Keyt D) (k : ℕ) : ℕ → Rg D :=
  patch (Gk D (kOf D T z p) p k) (k * (D.mb + D.K) + D.mb) D.K
    (fun c => Gk D (kOf D T z p) p k (k * (D.mb + D.K) + D.mb + c) + zF D z (k * D.K + c))

/-- **One round of the loop, on the functions.** -/
theorem gk_step (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Keyt D) {k : ℕ} (hk : k < 2 ^ D.b) (sB : ℕ → Rg D)
    (hsB : ∀ w < D.mb, sB w = ∑ c ∈ Finset.range D.K,
      sigmaE D.N D.K (2 ^ D.b) k (trF D T (w * D.K + c)) * zF D z (k * D.K + c))
    (r : ℕ) :
    patch (Gz D T z p k) (k * (D.mb + D.K)) D.mb
      (fun w => Gz D T z p k (k * (D.mb + D.K) + w) + sB w) r =
      Gk D (kOf D T z p) p (k + 1) r := by
  have hB1 : (k + 1) * (D.mb + D.K) = k * (D.mb + D.K) + D.mb + D.K := by ring
  unfold Gz
  by_cases h1 : r < k * (D.mb + D.K)
  · rw [patch_out _ _ (Or.inl h1), patch_out _ _ (Or.inl (by omega))]
    unfold Gk; rw [if_pos h1, if_pos (by omega)]
  by_cases h2 : r < k * (D.mb + D.K) + D.mb
  · obtain ⟨w, rfl⟩ : ∃ w, r = k * (D.mb + D.K) + w := ⟨r - k * (D.mb + D.K), by omega⟩
    have hw : w < D.mb := by omega
    rw [patch_in _ _ (by omega) (by omega), Nat.add_sub_cancel_left,
      patch_out _ _ (Or.inl (by omega)), hsB w hw]
    unfold Gk
    rw [if_neg h1, if_pos (by omega), keyF_short D (kOf D T z p) hk hw, keyF_short D p hk hw]
    show _ = p _ + - -(∑ c : Fin (setting D).τ,
      (setting D).E.σ ((setting D).idx (⟨k, hk⟩ : Fin (2 ^ D.b))) (T ⟨w, hw⟩ c) * z (⟨k, hk⟩, c))
    rw [neg_neg]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [trF_eq D T hw c.isLt, zF_eq D z hk c.isLt, σ_idx_eq]
    rfl
  by_cases h3 : r < k * (D.mb + D.K) + D.mb + D.K
  · obtain ⟨c, rfl⟩ : ∃ c, r = k * (D.mb + D.K) + D.mb + c :=
      ⟨r - (k * (D.mb + D.K) + D.mb), by omega⟩
    have hc : c < D.K := by omega
    rw [patch_out _ _ (Or.inr (by omega)), patch_in _ _ (by omega) (by omega),
      Nat.add_sub_cancel_left]
    unfold Gk
    rw [if_neg (by omega), if_pos (by omega), keyF_gad D (kOf D T z p) hk hc, keyF_gad D p hk hc,
      zF_eq D z hk hc]
    rfl
  · rw [patch_out _ _ (Or.inr (by omega)), patch_out _ _ (Or.inr (by omega))]
    unfold Gk; rw [if_neg h1, if_neg (by omega)]

theorem gk_zero (k1 k0 : Keyt D) (r : ℕ) : Gk D k1 k0 0 r = keyF D k0 r := by
  unfold Gk; rw [if_neg (by omega)]

/-- **After the loop**, the key buffer holds `p + X z`. -/
theorem gk_last (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Keyt D) (r : ℕ) :
    Gk D (kOf D T z p) p (2 ^ D.b) r = keyF D (kOf D T z p) r := by
  unfold Gk
  split_ifs with h
  · rfl
  · obtain ⟨q, rfl⟩ : ∃ q, r = 2 ^ D.b * (D.mb + D.K) + q := ⟨r - 2 ^ D.b * (D.mb + D.K), by omega⟩
    refine (keyF_tail_congr D _ _ (fun q => ?_) q).symm
    show p (.inr q) + -(realTrap T z (.inr q)) = p (.inr q)
    simp [realTrap]

end Generic

end AdvancedCryptography.ExpLUT.Arch.KGC2
