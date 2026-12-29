import PE.ExpLUT.RunKeyGenA10

/-!
# Part A of `keyGen`: the evaluation of `A_F`

`keyMidA` computes the ring element `1`, the unit vectors `e₁₀`, `e₀₁`, the first row of the
gadget `g0`, copies `A₀` into `Acur`, and runs the `κ` steps of the evaluation: at the end `Acur`
holds `A_F = evalPKAt F pp κ` (`partA`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

theorem keyMidA_eq : keyMidA = [
    .call ⟨MonoMul, MonoMul.tm⟩ ["N", "K", 1, 0] [{ buf := "zbit", idx := { base := 0, terms := [] } }] [{ buf := "one", idx := { base := 0, terms := [] } }],
    .copy { buf := "e10", idx := { base := 0, terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
    .copy { buf := "e01", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
    .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "one", idx := { base := 0, terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "g0", idx := { base := 0, terms := [] } }],
    .copy { buf := "Acur", idx := { base := 0, terms := [] } } { buf := "mpk", idx := { base := (.mul "oA0" "N"), terms := [] } } (.mul "M4" "N"),
    .loop "i" .kappa stepBody] := rfl

theorem safeAll_append_left {impl : Implementation} {κ : ℕ} {env : String → ℕ} :
    ∀ (l1 l2 : List Node), SafeAll impl κ (l1 ++ l2) env → SafeAll impl κ l1 env
  | [], _, _ => trivial
  | _ :: l1, l2, h => ⟨h.1, safeAll_append_left l1 l2 h.2⟩

theorem safe_A (S κ : ℕ) : SafeAll (explutCircuit S) κ keyMidA (envG S κ) := by
  have h := safe_keyMid S κ
  rw [keyMid_split] at h
  exact safeAll_append_left _ _ (safeAll_append_left _ _ (safeAll_append_left _ _ h))

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) {κ : ℕ} (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} (mpk : MPKt D κ) (L : List ℕ)

include hc in
/-- **`keyMidA`**, for any environment with the sizes of the dimensions. -/
theorem partA_gen (F : BP (Pos κ)) (hT : F.T = κ) (hread : ∀ i < κ, (F.read i : ℕ) = i)
    (hL : ∀ i < κ, ∀ u < 2 ^ D.b, L.getD (i * 2 ^ D.b + u) 0 = F.table i u)
    {env : String → ℕ} (he : EnvA D κ env) {s : Store}
    (hsafe : SafeAll (explutCircuit S) κ keyMidA env) (hs : Fits (explutCircuit S) κ env s)
    (hmpk : HasR D.N D.K s "mpk" (oAaut' D κ + D.b * (16 * D.K ^ 3) + 2) (mpkF D mpk))
    (htab : s.lookup "tab" = some L.toArray) (hmode : s.lookup "mode" = some (modeL κ).toArray)
    (hzbit : s.lookup "zbit" = some #[0])
    (he10 : HasR D.N D.K s "e10" 2 0) (he01 : HasR D.N D.K s "e01" 2 0)
    (hzero : HasR D.N D.K s "zero" (4 * D.K + 2 ^ D.b) 0)
    (hAr : ∃ g, HasR D.N D.K s "Ar" (2 ^ D.b * (4 * D.K)) g)
    (haG : ∃ g, HasR D.N D.K s "aG" (4 * D.K) g) :
    Good NF (fun s' => Fits (explutCircuit S) κ env s' ∧
        HasR D.N D.K s' "Acur" (4 * D.K) (matF D (evalPKAt F (evalPub (helperMap D) mpk) κ)) ∧
        HasR D.N D.K s' "g0" (2 * D.K) (g0F D) ∧ Fr s s')
      (Node.runAll (explutCircuit S) κ H keyMidA env s) := by
  rw [keyMidA_eq]
  obtain ⟨h0, h1, h2, h3, h4, h5, -⟩ := hsafe
  have hK := D.K_pos
  rw [Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h0 hs
    (sz_full hs (nm := "one") rfl (by simp only [Size.eval, he.N, Nat.one_mul])) (r0_idx κ env "one")
    (Y_mono he s (x := r0 "zbit") (by unfold rdRef; rw [r0_idx]; erw [hzbit]; rfl)))
    fun s1 ⟨hs1, hk1, hone1⟩ => ?_
  rw [Node.runAll_cons]
  refine good_bind NF (copy_patch _ κ H NF hc h1 hs1 hone1 (o1 := 0)
    (by rw [Nat.zero_mul]; exact r0_idx κ env _) (hasR_of_eq he10 (hk1 _ (by decide))) (o2 := 0)
    (by rw [Nat.zero_mul]; exact r0_idx κ env _) (k := 1) (by simp only [Size.eval, he.N, Nat.one_mul])
    le_rfl (by omega))
    fun s2 ⟨hs2, hk2, he10'⟩ => ?_
  rw [Node.runAll_cons]
  refine good_bind NF (copy_patch _ κ H NF hc h2 hs2 (hasR_of_eq hone1 (hk2 _ (by decide))) (o1 := 0)
    (by rw [Nat.zero_mul]; exact r0_idx κ env _)
    (hasR_of_eq he01 ((hk2 _ (by decide)).trans (hk1 _ (by decide)))) (o2 := 1)
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, he.N, Nat.one_mul])
    (k := 1) (by simp only [Size.eval, he.N, Nat.one_mul]) le_rfl le_rfl)
    fun s3 ⟨hs3, hk3, he01'⟩ => ?_
  have he10F : HasR D.N D.K s3 "e10" 2 e10F :=
    hasR_congr (hasR_of_eq he10' (hk3 _ (by decide))) fun r hr => by
      interval_cases r <;> simp [patch, e10F]
  have he01F : HasR D.N D.K s3 "e01" 2 e01F :=
    hasR_congr he01' fun r hr => by
      interval_cases r <;> simp [patch, e01F]
  rw [Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h3 hs3
    (sz_full hs3 (nm := "g0") rfl (by simp only [Size.eval, he.C2, he.N])) (r0_idx κ env "g0")
    (Y_scaleG he s3 (x := r0 "one") (hasR_of_eq hone1 ((hk3 _ (by decide)).trans (hk2 _ (by decide))))
      (o := 0) (by rw [Nat.zero_mul]; exact r0_idx κ env _) le_rfl he10F (r0_idx κ env "e10") le_rfl
      e10F (fun _ _ => rfl)))
    fun s4 ⟨hs4, hk4, hg04⟩ => ?_
  have hk14 : ∀ c, c ≠ "one" → c ≠ "e10" → c ≠ "e01" → c ≠ "g0" → s4.lookup c = s.lookup c :=
    fun c c1 c2 c3 c4 => (hk4 c c4).trans ((hk3 c c3).trans ((hk2 c c2).trans (hk1 c c1)))
  rw [Node.runAll_cons]
  refine good_bind NF (copy_full _ κ H NF hc h4 hs4
    (hasR_of_eq hmpk (hk14 _ (by decide) (by decide) (by decide) (by decide))) (o1 := oA0' D κ)
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, he.oA0, he.N])
    (sz_full hs4 (nm := "Acur") rfl (by simp only [Size.eval, he.M4, he.N])) (r0_idx κ env "Acur")
    (k := 4 * D.K) (by simp only [Size.eval, he.M4, he.N])
    (by have h' := Nat.zero_le (κ * (16 * D.K ^ 3) + D.b * (16 * D.K ^ 3))
        simp only [oAaut', oAin']; linarith))
    fun s5 ⟨hs5, hk5, hA5⟩ => ?_
  rw [Node.runAll_cons]
  simp only [Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have hk15 : ∀ c, c ≠ "one" → c ≠ "e10" → c ≠ "e01" → c ≠ "g0" → c ≠ "Acur" →
      s5.lookup c = s.lookup c :=
    fun c c1 c2 c3 c4 c5 => (hk5 c c5).trans (hk14 c c1 c2 c3 c4)
  have hb5 : Base mpk L s5 :=
    ⟨hasR_of_eq hmpk (hk15 _ (by decide) (by decide) (by decide) (by decide) (by decide)),
      (hk15 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans htab,
      (hk15 _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans hmode,
      hasR_of_eq he10F ((hk5 _ (by decide)).trans (hk4 _ (by decide))),
      hasR_of_eq he01F ((hk5 _ (by decide)).trans (hk4 _ (by decide))),
      hasR_of_eq hzero (hk15 _ (by decide) (by decide) (by decide) (by decide) (by decide)),
      hasR_of_eq (hasR_congr hg04 fun q hq => g0_entry hq) (hk5 _ (by decide))⟩
  have hfr5 : Fr s s5 :=
    fr_keep (fr_keep (fr_keep (fr_keep (fr_keep (fun _ _ => rfl) (by decide) hk1) (by decide) hk2)
      (by decide) hk3) (by decide) hk4) (by decide) hk5
  have hA5' : HasR D.N D.K s5 "Acur" (4 * D.K) (matF D (evalPKAt F (evalPub (helperMap D) mpk) 0)) :=
    hasR_congr hA5 fun q hq => mpkF_A0 mpk hq
  obtain ⟨hni, hsafe5⟩ := h5
  have hl := good_loop (explutCircuit S) κ H NF (i := "i") (n := .kappa) (b := stepBody) (env := env)
    (s := s5)
    (fun i s' => Fits (explutCircuit S) κ env s' ∧ Base mpk L s' ∧ Fr s s' ∧
      HasR D.N D.K s' "Acur" (4 * D.K) (matF D (evalPKAt F (evalPub (helperMap D) mpk) i)) ∧
      (∃ g, HasR D.N D.K s' "Ar" (2 ^ D.b * (4 * D.K)) g) ∧
      (∃ g, HasR D.N D.K s' "aG" (4 * D.K) g)) ?_
    ⟨hs5, hb5, hfr5, hA5',
      hAr.imp fun g h => hasR_of_eq h (hk15 _ (by decide) (by decide) (by decide) (by decide) (by decide)),
      haG.imp fun g h => hasR_of_eq h (hk15 _ (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  · refine good_mono NF ?_ hl
    rintro s' ⟨hs', hb', hfr', hA', -, -⟩
    exact ⟨hs', hA', hb'.2.2.2.2.2.2, hfr'⟩
  · intro i hi s' ⟨hs', hb', hfr', hA', hAr', haG'⟩
    have hik : i < κ := hi
    refine good_mono NF ?_ (step_run S H NF hc mpk L F hT (envA_bind he (Or.inl rfl) i)
      (bv_self _ _ _) hik (hread i hik) (hL i hik) (hsafe5 i hi) ((fits_bindVar _ κ i hni s').mpr hs')
      hb' hfr' hA' hAr' haG')
    rintro s'' ⟨hs'', hb'', hfr'', hA'', hAr'', haG''⟩
    exact ⟨(fits_bindVar _ κ i hni s'').mp hs'', hb'', hfr'', hA'', hAr'', haG''⟩

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim KGA

/-- **Part A**: `keyMidA` evaluates `A_F`. -/
theorem partA (S κ : ℕ) : PartA S κ := by
  intro mpk F hT hread _ m _ _ _ _ H NF hc s hpre
  obtain ⟨hs, hmpk, htab, hmode, hzbit, he10, he01, hzero, hAr, haG⟩ := hpre
  have he := envA_base S κ
  rw [he.P] at hmpk
  rw [he.M4, he.W] at hzero
  rw [he.M4] at haG
  rw [he.W, he.M4] at hAr
  refine good_mono NF ?_ (partA_gen S H NF hc mpk (tabL S κ F) F hT hread
    (fun i hi u hu => getD_tabL S κ F hi hu) he (safe_A S κ) hs hmpk htab hmode hzbit he10 he01 hzero
    hAr haG)
  rintro s' ⟨hs', hA', hg0', hfr'⟩
  refine ⟨hs', ?_, ?_, hfr'⟩
  · rw [he.M4]; exact hA'
  · rw [he.C2]; exact hg0'

end AdvancedCryptography.ExpLUT.Arch
