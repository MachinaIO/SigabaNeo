import PE.ExpLUT.RunKeyGenC1Loop2

noncomputable section

/-!
# Part C1 of `keyGen`: the shifted target and its decomposition

`keyMidC1` computes `M_F (p, 0)` row by row (`loop1`, `loop2`, then the last columns at row `0`),
subtracts it from `d₁ δ₁` and decomposes the result into `zk` (`partC1`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

namespace KGC1

/-! ### The last nodes -/

def t1 : Node :=
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kL" "N"), terms := [] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }]
def t2 : Node :=
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }]
def t3 : Node :=
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "zero", idx := { base := 0, terms := [] } } (.mul "W" "N")
def t4 : Node :=
  .copy { buf := "tg", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "od" "N"), terms := [] } } "N"
def t5 : Node :=
  .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }, { buf := "yk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }]
def t6 : Node :=
  .call ⟨GDec, GDec.tm⟩ ["W", "N", "K"] [{ buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "zk", idx := { base := 0, terms := [] } }]

theorem keyMidC1_eq : keyMidC1 =
    [.loop "i" "W" (.seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])]), .loop "t" "b" body2,
      t1, t2, t3, t4, t5, t6] := rfl

/-! ### The decomposition of the shifted target -/

/-- **The value of `zk`**: the binary digits of `d₁ δ₁ − M_F (p, 0)`. -/
theorem final_val (D : Dims) {κ : ℕ} (mpk : MPKt D κ) (F : BP (Pos κ)) (p : Samplers.PI D → Rg D)
    (tgv : ℕ → RD D)
    (htg : ∀ r < 2 ^ D.b, tgv r = (if r = 0 then mpk.d 0 else 0) - Yfin D mpk F p r)
    {q : ℕ} (hq : q < 2 ^ D.b * D.K) :
    binaryDigit (tgv (q / D.K)) (q % D.K) =
      zF D (Samplers.decK D (keyTarget mpk - pubShort (helperMap D) mpk F p)) q := by
  have hK := D.K_pos
  have hi : q / D.K < 2 ^ D.b := (Nat.div_lt_iff_lt_mul hK).mpr hq
  unfold zF
  rw [dif_pos hq]
  show _ = (setting D).D.d ((keyTarget mpk - pubShort (helperMap D) mpk F p)
    ⟨q / D.K, (Nat.div_lt_iff_lt_mul (by have := D.K_pos; omega)).mpr hq⟩) ⟨q % D.K, Nat.mod_lt _ D.K_pos⟩
  rw [Pi.sub_apply, pubShort_eq, htg _ hi]
  have e : ((keyTarget mpk : Fin (setting D).E.W → Rg D)
      ⟨q / D.K, (Nat.div_lt_iff_lt_mul (by have := D.K_pos; omega)).mpr hq⟩) =
      if q / D.K = 0 then mpk.d 0 else 0 := by
    unfold keyTarget Setting.row0
    simp only [Fin.mk.injEq]
  rw [e]
  rfl

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (D : Dims) (he : EnvOK S κ D) (msk : MSKt D κ) (F : BP (Pos κ))
  (p : Samplers.PI D → Rg D) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc he in
/-- **Part C1 over abstract dimensions.** -/
theorem c1_gen (s : Store) (hfits : Fits (explutCircuit S) κ (envG S κ) s)
    (hmpk : HasR D.N D.K s "mpk" (envG S κ "P") (mpkF D msk.mpk))
    (htr : HasR D.N D.K s "tr" (envG S κ "Tn") (trF D msk.T))
    (hA : HasR D.N D.K s "Acur" (envG S κ "M4") (matF D (keyPK (helperMap D) msk.mpk F)))
    (hg0 : HasR D.N D.K s "g0" (envG S κ "C2") (g0F D))
    (hkey : HasR D.N D.K s "key" (envG S κ "KC") (keyF D (assemble p 0)))
    (hz : HasR D.N D.K s "zero" (envG S κ "M4" + envG S κ "W") 0)
    (hyk : ∃ g, HasR D.N D.K s "yk" (envG S κ "W") g)
    (hgk : ∃ g, HasR D.N D.K s "gk" (envG S κ "W") g)
    (htg : ∃ g, HasR D.N D.K s "tg" (envG S κ "W") g)
    (hsB : ∃ g, HasR D.N D.K s "sB" (envG S κ "BC") g)
    (hsT : ∃ g, HasR D.N D.K s "sT" (envG S κ "Tn") g) :
    Good NF (fun s' => (Fits (explutCircuit S) κ (envG S κ) s' ∧
      HasR D.N D.K s' "mpk" (envG S κ "P") (mpkF D msk.mpk) ∧
      HasR D.N D.K s' "tr" (envG S κ "Tn") (trF D msk.T) ∧
      HasR D.N D.K s' "key" (envG S κ "KC") (keyF D (assemble p 0)) ∧
      HasR D.N D.K s' "zk" (envG S κ "W" * envG S κ "K")
        (zF D (Samplers.decK D (keyTarget msk.mpk - pubShort (helperMap D) msk.mpk F p))) ∧
      (∃ g, HasR D.N D.K s' "sB" (envG S κ "BC") g) ∧
      (∃ g, HasR D.N D.K s' "sT" (envG S κ "Tn") g)) ∧ s'.lookup "vok" = s.lookup "vok")
      (Node.runAll (explutCircuit S) κ H keyMidC1 (envG S κ) s) := by
  have hsafe := safe_C1 S κ
  rw [keyMidC1_eq] at hsafe
  obtain ⟨hL1, hL2, h1, h2, h3, h4, h5, h6, -⟩ := hsafe
  have hK0 : 0 < D.K := Dims.K_pos _
  have hWp : 0 < 2 ^ D.b := by positivity
  obtain ⟨gy, hy⟩ := hyk
  rw [keyMidC1_eq]
  simp only [Node.runAll_cons, Node.runAll_nil]
  refine good_bind NF (loop1 S κ D he msk p H NF hc s hmpk hkey hL1 s
    ⟨hfits, fun _ _ => rfl, ⟨gy, hy, fun r hr => absurd hr (Nat.not_lt_zero _)⟩, hsB, hgk, htg⟩)
    fun s1 hs1 => ?_
  obtain ⟨hf1, hfr1, ⟨g1, hg1, hg1v⟩, hsB1, hgk1, htg1⟩ := hs1
  refine good_bind NF (loop2 S κ D he msk p H NF hc s hg0 hkey hL2 s1
    ⟨hf1, hfr1, ⟨g1, hg1, fun r hr => by rw [hg1v r hr, Finset.sum_range_zero, sub_zero]⟩,
      hgk1, htg1, hsB1⟩) fun s2 hs2 => ?_
  obtain ⟨hf2, hfr2, ⟨g2, hg2, hg2v⟩, -, ⟨gt2, ht2⟩, hsB2⟩ := hs2
  -- `t1`: the last columns at row `0`
  obtain ⟨a1, ha1, hz1⟩ := fits_lookup _ κ hf2 (bufsf_r1 S)
  have hA2 := hasR_fr hfr2 (by decide) hA
  have hkey2 := hasR_fr hfr2 (by decide) hkey
  refine good_bind NF (call_full' _ κ H NF hc h1 hf2 ha1 (N := D.N) (K := D.K) (mm := 1)
    (by rw [hz1]; ev he <;> ring) (by ev he) [2 * D.K, 1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_VecMat, rdRef_hasR hA2 (o := 0) (by ev he) (by rw [he.M4]; omega),
        rdRef_hasR hkey2 (o := 2 ^ D.b * (D.mb + D.K) + 2 ^ D.b * (2 * D.b * (2 * D.K)))
          (by ev he <;> ring) (le_of_eq (by rw [he.KC]; unfold nKey; ring)),
        meaning_VecMat hK0])) fun s3 hs3 => ?_
  obtain ⟨hf3, hk3, hr3⟩ := hs3
  -- `t2`: added to row `0`
  have hy3 := hasR_frame hk3 (by decide) hg2
  refine good_bind NF (call_hasR' _ κ H NF hc h2 hf3 hy3 (N := D.N) (K := D.K) (o := 0) (mm := 1)
    (by ev he) (by rw [he.W]; omega) [1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_RAdd, rdRef_hasR hy3 (o := 0) (by ev he) (by rw [he.W]; omega),
        rdRef_hasR hr3 (o := 0) (by ev he) (by omega), meaning_RAdd hK0])) fun s4 hs4 => ?_
  obtain ⟨hf4, hk4, hy4⟩ := hs4
  -- `t3`, `t4`: the target `d₁ δ₁`
  have ht4 := hasR_frame hk4 (by decide) (hasR_frame hk3 (by decide) ht2)
  have hz4 := hasR_frame hk4 (by decide) (hasR_frame hk3 (by decide) (hasR_fr hfr2 (by decide) hz))
  refine good_bind NF (copy_hasR _ κ H NF hc h3 hf4 ht4 hz4 (N := D.N) (K := D.K) (o := 0) (o' := 0)
    (mm := 2 ^ D.b) (by ev he) (by ev he) (by ev he) (by rw [he.W]; omega)
    (by rw [he.W]; omega)) fun s5 hs5 => ?_
  obtain ⟨hf5, hk5, ht5⟩ := hs5
  have hmpk5 := hasR_frame hk5 (by decide) (hasR_frame hk4 (by decide) (hasR_frame hk3 (by decide)
    (hasR_fr hfr2 (by decide) hmpk)))
  refine good_bind NF (copy_hasR _ κ H NF hc h4 hf5 ht5 hmpk5 (N := D.N) (K := D.K) (o := 0)
    (o' := nMPK D κ - 2) (mm := 1) (by ev he) (by ev he) (by ev he <;> ring) (by rw [he.W]; omega)
    (by rw [he.P]; unfold nMPK; omega)) fun s6 hs6 => ?_
  obtain ⟨hf6, hk6, ht6⟩ := hs6
  -- `t5`: the shifted target
  have hy6 := hasR_frame hk6 (by decide) (hasR_frame hk5 (by decide) hy4)
  refine good_bind NF (call_hasR' _ κ H NF hc h5 hf6 ht6 (N := D.N) (K := D.K) (o := 0)
    (mm := 2 ^ D.b) (by ev he) (by rw [he.W]; omega) [2 ^ D.b, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_RSub, rdRef_hasR ht6 (o := 0) (by ev he) (by rw [he.W]; omega),
        rdRef_hasR hy6 (o := 0) (by ev he) (by rw [he.W]; omega), meaning_RSub hK0])) fun s7 hs7 => ?_
  obtain ⟨hf7, hk7, ht7⟩ := hs7
  -- `t6`: its decomposition
  obtain ⟨a8, ha8, hz8⟩ := fits_lookup _ κ hf7 (bufsf_zk S)
  refine good_bind NF (call_full' _ κ H NF hc h6 hf7 ha8 (N := D.N) (K := D.K) (mm := 2 ^ D.b * D.K)
    (by rw [hz8]; ev he) (by ev he) [2 ^ D.b, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_GDec, rdRef_hasR ht7 (o := 0) (by ev he) (by rw [he.W]; omega),
        meaning_GDec hK0])) fun s8 hs8 => ?_
  obtain ⟨hf8, hk8, hzk⟩ := hs8
  rw [LawfulFailure.pure_eq]
  have fr8 : Fr s s8 := fr_step (by decide) (fr_step (by decide) (fr_step (by decide)
    (fr_step (by decide) (fr_step (by decide) (fr_step (by decide) hfr2 hk3) hk4) hk5) hk6) hk7) hk8
  refine good_pure NF ⟨⟨hf8, hasR_fr fr8 (by decide) hmpk, hasR_fr fr8 (by decide) htr,
    hasR_fr fr8 (by decide) hkey, ?_, ?_, hsT.imp fun _ h => hasR_fr fr8 (by decide) h⟩,
    fr8 "vok" (by decide)⟩
  · rw [he.W, he.K]
    refine hasR_congr hzk fun q hq => ?_
    simp only [Nat.zero_add]
    refine final_val D msk.mpk F p _ (fun r hr => ?_) hq
    simp only [patch_all _ _ _ hr]
    by_cases h0 : r = 0
    · subst h0
      rw [patch_in _ _ le_rfl (by omega), patch_in _ _ le_rfl (by omega), Nat.sub_self,
        Nat.add_zero, mpkF_d, hg2v 0 hr, if_pos rfl, Yfin, if_pos rfl, Y1]
      simp only [Nat.add_zero, Nat.mul_one]
      have hL : (∑ a ∈ Finset.range (2 * D.K), matF D (keyPK (helperMap D) msk.mpk F) a *
          keyF D (assemble p 0) (2 ^ D.b * (D.mb + D.K) + 2 ^ D.b * (2 * D.b * (2 * D.K)) + a) :
            RD D) = Lt D msk.mpk F p := by
        unfold Lt
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Nat.add_assoc]
        rfl
      rw [hL]
    · rw [patch_out _ _ (Or.inr (show 0 + 1 ≤ r by omega)), patch_all _ _ _ hr,
        patch_out _ _ (Or.inr (show 0 + 1 ≤ r by omega)), hg2v r hr, if_neg h0, Yfin, if_neg h0, Y1]
      simp only [Pi.zero_apply]
      ring
  · exact ⟨_, hasR_frame hk8 (by decide) (hasR_frame hk7 (by decide) (hasR_frame hk6 (by decide)
      (hasR_frame hk5 (by decide) (hasR_frame hk4 (by decide) (hasR_frame hk3 (by decide)
        hsB2.choose_spec)))))⟩

end Run

end KGC1

/-- **Part C1 of `keyGen`**: `keyMidC1` writes the decomposition `dec (d₁ δ₁ − M_F (p, 0))` into
`zk`. -/
theorem partC1 (S κ : ℕ) : PartC1 S κ := by
  intro msk F p m _ _ _ _ H NF hc s hs
  obtain ⟨hf, hmpk, htr, hA, hg0, hkey, hz, hyk, hgk, htg, hsB, hsT⟩ := hs
  exact KGC1.c1_gen S κ (dims S κ) (KGC1.envOK S κ) msk F p H NF hc s hf hmpk htr hA hg0 hkey hz
    hyk hgk htg hsB hsT

end AdvancedCryptography.ExpLUT.Arch
