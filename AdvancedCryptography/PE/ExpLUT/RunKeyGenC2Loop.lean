import PE.ExpLUT.RunKeyGenC2Lemmas

noncomputable section

/-!
# The key of box rejection (`keyMidC2`, the first loop)

For every exponent `i < W`, the gadget coordinates `z_i` are copied into the block `β_i` and the
shift `σ_i(T) z_i` is added to its short coordinates: after the loop, `key` holds
`assemble x z` with `x = p − T z` for the real trapdoor `T` (`loop1`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-! ### The nodes -/

/-- The body of the first loop. -/
def body1 : Node := .seq [
  .copy { buf := "key", idx := { base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } } { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } } (.mul "K" "N"),
  .call ⟨Aut, Aut.tm⟩ ["Tn", "N", "K", "W", "i", 0] [{ buf := "tr", idx := { base := 0, terms := [] } }] [{ buf := "sT", idx := { base := 0, terms := [] } }],
  .call ⟨MatMulT, MatMulT.tm⟩ ["mb", "K", 1, "N", "K"] [{ buf := "sT", idx := { base := 0, terms := [] } }, { buf := "zk", idx := { base := 0, terms := [("i", (.mul "K" "N"))] } }] [{ buf := "sB", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["mb", "N", "K"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }, { buf := "sB", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]]

/-- The test of the last columns. -/
def inboxE : Node :=
  .call ⟨InBox, InBox.tm⟩ [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := (.mul "kE" "N"), terms := [] } }] [{ buf := "bok", idx := { base := 0, terms := [] } }]

/-- The body of the second loop. -/
def body2 : Node := .seq [
  .call ⟨InBox, InBox.tm⟩ ["mb", "N", "K", "bxB", "shB"] [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }] [{ buf := "tok", idx := { base := 0, terms := [] } }],
  .select { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } } { buf := "bok", idx := { base := 0, terms := [] } } { buf := "tok", idx := { base := 0, terms := [] } }]

/-- The output nodes. -/
def maskN : Node :=
  .call ⟨Mask, Mask.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "bok", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "key", idx := { base := 0, terms := [] } }]
def unp1 : Node :=
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "P" "N"), "K"] [{ buf := "mpk", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := 0, terms := [] } }]
def unp2 : Node :=
  .call ⟨Unpack, Unpack.tm⟩ [(.mul "KC" "N"), "K"] [{ buf := "key", idx := { base := 0, terms := [] } }] [{ buf := "wS", idx := { base := "Lmpk", terms := [] } }]
def frameN : Node :=
  .call ⟨Frame, Frame.tm⟩ ["Lsk"] [{ buf := "wS", idx := { base := 0, terms := [] } }] [{ buf := "kout", idx := { base := 0, terms := [] } }]

theorem keyMidC2_eq :
    keyMidC2 = [.loop "i" "W" body1, inboxE, .loop "i" "W" body2, maskN, unp1, unp2, frameN] := rfl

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
theorem hkE : envG S κ "kE" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) := by
  rw [env_kE, envD_W, hBC]
theorem hKC : envG S κ "KC" = 2 ^ (dims S κ).b * ((dims S κ).mb + (dims S κ).K) +
    2 ^ (dims S κ).b * (2 * (dims S κ).b) * (2 * (dims S κ).K) + 2 * (dims S κ).K := by
  rw [envD_KC]; rfl
theorem hnE : envG S κ "W" * envG S κ "J2" * envG S κ "C2" + envG S κ "C2" =
    2 ^ (dims S κ).b * (2 * (dims S κ).b) * (2 * (dims S κ).K) + 2 * (dims S κ).K := by
  rw [envD_W, env_J2, env_C2, envD_b, envD_K]

end Sizes

/-! ### The key after the first loop -/

section Generic

variable (D : Dims)

/-- The key buffer after `k` rounds of the first loop: blocks below `k` from `k1`, the rest
from `k0`. -/
noncomputable def Gk (k1 k0 : Keyt D) (k r : ℕ) : Rg D :=
  if r < k * (D.mb + D.K) then keyF D k1 r else keyF D k0 r

/-- **One round of the first loop, on the functions.** -/
theorem gk_step (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Samplers.PI D → Rg D) {k : ℕ} (hk : k < 2 ^ D.b) (sB : ℕ → Rg D)
    (hsB : ∀ w < D.mb, sB w = ∑ c ∈ Finset.range D.K,
      sigmaE D.N D.K (2 ^ D.b) k (trF D T (w * D.K + c)) * zF D z (k * D.K + c))
    (r : ℕ) :
    patch (patch (Gk D (assemble (p - realTrap T z) z) (assemble p 0) k)
        (k * (D.mb + D.K) + D.mb) D.K (fun c => zF D z (k * D.K + c)))
      (k * (D.mb + D.K)) D.mb
      (fun w => patch (Gk D (assemble (p - realTrap T z) z) (assemble p 0) k)
        (k * (D.mb + D.K) + D.mb) D.K (fun c => zF D z (k * D.K + c))
          (k * (D.mb + D.K) + w) + sB w) r =
      Gk D (assemble (p - realTrap T z) z) (assemble p 0) (k + 1) r := by
  have hB1 : (k + 1) * (D.mb + D.K) = k * (D.mb + D.K) + D.mb + D.K := by ring
  by_cases h1 : r < k * (D.mb + D.K)
  · rw [patch_out _ _ (Or.inl h1), patch_out _ _ (Or.inl (by omega))]
    unfold Gk; rw [if_pos h1, if_pos (by omega)]
  by_cases h2 : r < k * (D.mb + D.K) + D.mb
  · obtain ⟨w, rfl⟩ : ∃ w, r = k * (D.mb + D.K) + w := ⟨r - k * (D.mb + D.K), by omega⟩
    have hw : w < D.mb := by omega
    rw [patch_in _ _ (by omega) (by omega), Nat.add_sub_cancel_left,
      patch_out _ _ (Or.inl (by omega)), hsB w hw]
    unfold Gk
    rw [if_neg h1, if_pos (by omega), keyF_short D (assemble (p - realTrap T z) z) hk hw,
      keyF_short D (assemble p 0) hk hw]
    simp only [assemble, Pi.sub_apply, realTrap, sub_neg_eq_add]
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
    rw [if_pos (by omega)]
    exact (zF_eq D z hk hc).trans (keyF_gad D (assemble (p - realTrap T z) z) hk hc).symm
  · rw [patch_out _ _ (Or.inr (by omega)), patch_out _ _ (Or.inr (by omega))]
    unfold Gk; rw [if_neg h1, if_neg (by omega)]

theorem gk_zero (k1 k0 : Keyt D) (r : ℕ) : Gk D k1 k0 0 r = keyF D k0 r := by
  unfold Gk; rw [if_neg (by omega)]

/-- **After the first loop**, the key buffer holds `assemble x z`. -/
theorem gk_last (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) (z : Samplers.ZI D → Rg D)
    (p : Samplers.PI D → Rg D) (r : ℕ) :
    Gk D (assemble (p - realTrap T z) z) (assemble p 0) (2 ^ D.b) r =
      keyF D (assemble (p - realTrap T z) z) r := by
  unfold Gk
  split_ifs with h
  · rfl
  · obtain ⟨q, rfl⟩ : ∃ q, r = 2 ^ D.b * (D.mb + D.K) + q := ⟨r - 2 ^ D.b * (D.mb + D.K), by omega⟩
    refine (keyF_tail_congr D _ _ (fun q => ?_) q).symm
    show p (.inr q) - realTrap T z (.inr q) = p (.inr q)
    simp [realTrap]

end Generic

end AdvancedCryptography.ExpLUT.Arch.KGC2
