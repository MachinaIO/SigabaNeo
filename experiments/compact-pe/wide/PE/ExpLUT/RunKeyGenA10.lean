import PE.ExpLUT.RunKeyGenA9

/-!
# Part A of `keyGen`: one step of the evaluation

`Acur` goes from `evalPKAt i` to `evalPKAt (i + 1)` (`step_run`): `Mul` with `A^in_i`, the rounds,
and the table.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

theorem evalPKAt_succ {D : Dims} {κ : ℕ} (mpk : MPKt D κ) (F : BP (Pos κ)) {i : ℕ} (hik : i < κ)
    (hread : (F.read i : ℕ) = i) :
    evalPKAt F (evalPub (helperMap D) mpk) (i + 1) =
      ∑ j ∈ Finset.range (2 ^ D.b), smulPK (setting D) (F.coefs (setting D) i j)
        (roundsPK (evalPub (helperMap D) mpk).aut
          (mulPK (setting D) (evalPKAt F (evalPub (helperMap D) mpk) i) (mpk.Ain ⟨i, hik⟩)) D.b j) := by
  have hr : F.read i = ⟨i, hik⟩ := Fin.ext hread
  show lutPK (evalPub (helperMap D) mpk).aut (F.coefs (setting D) i)
    (mulPK (setting D) (evalPKAt F (evalPub (helperMap D) mpk) i) (mpk.Ain (F.read i))) = _
  rw [hr]
  rfl

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) {κ : ℕ} (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} (mpk : MPKt D κ) (L : List ℕ)

include hc in
/-- **One step of the evaluation**. -/
theorem step_run (F : BP (Pos κ)) (hT : F.T = κ) {env : String → ℕ} (he : EnvA D κ env) {i : ℕ}
    (hi : env "i" = i) (hik : i < κ) (hread : (F.read i : ℕ) = i)
    (hL : ∀ u < 2 ^ D.b, L.getD (i * 2 ^ D.b + u) 0 = F.table i u) {s0 s : Store}
    (hsafe : Safe (explutCircuit S) κ stepBody env) (hs : Fits (explutCircuit S) κ env s)
    (hb : Base mpk L s) (hfr : Fr s0 s)
    (hA : HasR D.N D.K s "Acur" (4 * D.K) (matF D (evalPKAt F (evalPub (helperMap D) mpk) i)))
    (hAr : ∃ g, HasR D.N D.K s "Ar" (2 ^ D.b * (4 * D.K)) g)
    (haG : ∃ g, HasR D.N D.K s "aG" (4 * D.K) g) :
    Good NF (fun s' => Fits (explutCircuit S) κ env s' ∧ Base mpk L s' ∧ Fr s0 s' ∧
        HasR D.N D.K s' "Acur" (4 * D.K) (matF D (evalPKAt F (evalPub (helperMap D) mpk) (i + 1))) ∧
        (∃ g, HasR D.N D.K s' "Ar" (2 ^ D.b * (4 * D.K)) g) ∧
        (∃ g, HasR D.N D.K s' "aG" (4 * D.K) g))
      (Node.run (explutCircuit S) κ H stepBody env s) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hsafe
  obtain ⟨gAr, hAr⟩ := hAr
  have hK := D.K_pos
  have hW : 1 ≤ 2 ^ D.b := Nat.one_le_two_pow
  set A' := mulPK (setting D) (evalPKAt F (evalPub (helperMap D) mpk) i) (mpk.Ain ⟨i, hik⟩) with hA'
  rw [stepBody, Node.run_seq, Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h1 hs
    (sz_full hs (nm := "VA") rfl (by simp only [Size.eval, he.G4, he.N]; ring)) (r0_idx κ env "VA")
    (Y_ginv he s (x := r0 "Acur") hA (o := 0) (by rw [Nat.zero_mul]; exact r0_idx κ env _) (by omega)
      (evalPKAt F (evalPub (helperMap D) mpk) i) (fun q _ => by rw [Nat.zero_add])))
    fun s1 ⟨hs1, hk1, hVA⟩ => ?_
  rw [Node.runAll_cons]
  have hmpk1 := hasR_of_eq hb.1 (hk1 _ (by decide))
  refine good_bind NF (ShortDot.writeResultS _ κ H NF hc h2 hs1 he.N he.K he.M4 he.G4
    (ox := oAin' D κ + i * (16 * D.K ^ 3)) (by constructor <;> decide)
    (by intro r c i' j; simp [Index.eval, Size.eval, bindVar, he.oAin, hi, he.AD, he.G4, he.N]; ring)
    (short_gv hVA)
    (a := ⟨"mpk", ⟨(.mul (.add "oAin" (.mul "i" "AD")) "N"), []⟩⟩) (b := r0 "VA") rfl rfl
    (by simp [Index.eval, Size.eval, he.oAin, hi, he.AD, he.N])
    (by rw [Nat.zero_mul]; exact r0_idx κ env _)
    (Y_mulPK he s1 (x := { buf := "mpk", idx := { base := (.mul (.add "oAin" (.mul "i" "AD")) "N"), terms := [] } })
      hmpk1 (o := oAin' D κ + i * (16 * D.K ^ 3))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hi, he.oAin,
        he.AD, he.N])
      (by have h := Nat.mul_le_mul_right (16 * D.K ^ 3) (show i + 1 ≤ κ by omega)
          have h' := Nat.zero_le (D.b * (16 * D.K ^ 3))
          simp only [oAaut']; rw [Nat.add_mul, Nat.one_mul] at h; linarith)
      (mpk.Ain ⟨i, hik⟩) (fun q hq => mpkF_Ain mpk ⟨i, hik⟩ hq)
      hVA (r0_idx κ env "VA") (by nlinarith) _ (fun q _ => rfl)))
    fun s2 ⟨hs2, hk2, writeAr⟩ => ?_
  have hAr2 := hasR_wr (s' := s2) (g := matF D A') (m := 4 * D.K) (hasR_of_eq hAr (hk1 _ (by decide))) (o := 0)
    (by rw [Nat.zero_mul]; exact writeAr) (by nlinarith)
  rw [Node.runAll_cons]
  have hk12 : ∀ c, c ≠ "VA" → c ∉ ["Ar","Ak"] → s2.lookup c = s.lookup c :=
    fun c c1 c2 => (hk2 c c2).trans (hk1 c c1)
  refine good_bind NF (call_full _ κ H NF hc h3 hs2
    (sz_full hs2 (nm := "coef") rfl (by simp only [Size.eval, he.W, he.N])) (r0_idx κ env "coef")
    (Y_lut he s2 F hT hik hL ((hk12 _ (by decide) (by decide)).trans hb.2.1)
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hi, he.W])
      ((hk12 _ (by decide) (by decide)).trans hb.2.2.1)
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hi])))
    fun s3 ⟨hs3, hk3, hcoef3⟩ => ?_
  rw [Node.runAll_cons]
  have hb3 : Base mpk L s3 :=
    base_keep mpk L (tensor_base mpk L (base_keep mpk L hb (by decide) hk1) (by decide) hk2)
      (by decide) hk3
  have hfr3 : Fr s0 s3 :=
    fr_keep (tensor_fr (fr_keep hfr (by decide) hk1) (by decide) hk2) (by decide) hk3
  have h0 : RoundsInv S mpk L env s0 (F.coefs (setting D) i) 1 (fun _ => A') s3 := by
    refine ⟨hs3, hb3, hfr3, hcoef3,
      haG.imp fun g h => hasR_of_eq h ((hk3 _ (by decide)).trans (hk12 _ (by decide) (by decide))),
      _, hasR_of_eq hAr2 (hk3 _ (by decide)), fun j hj q hq => ?_⟩
    obtain rfl : j = 0 := by omega
    rw [Nat.zero_mul, Nat.zero_add, patch_in _ _ (Nat.zero_le _) (by omega), Nat.sub_zero]
  refine good_bind NF (rounds_run S H NF hc mpk L he h4 A' h0) fun s4 h4' => ?_
  obtain ⟨hs4, hb4, hfr4, hcoef4, haG4, g4, hAr4, hg4⟩ := h4'
  rw [Node.runAll_cons]
  refine good_bind NF (copy_full _ κ H NF hc h5 hs4 hb4.2.2.2.2.2.1 (o1 := 0) (k := 4 * D.K)
    (by rw [Nat.zero_mul]; exact r0_idx κ env _)
    (sz_full hs4 (nm := "Acur") rfl (by simp only [Size.eval, he.M4, he.N])) (r0_idx κ env "Acur")
    (by simp only [Size.eval, he.M4, he.N]) (by omega))
    fun s5 ⟨hs5, hk5, hA5⟩ => ?_
  rw [Node.runAll_cons]
  simp only [Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have h0' : RoundsInv S mpk L env s0 (F.coefs (setting D) i) (2 ^ D.b)
      (roundsPK (evalPub (helperMap D) mpk).aut A' D.b) s5 :=
    ⟨hs5, base_keep mpk L hb4 (by decide) hk5, fr_keep hfr4 (by decide) hk5,
      hasR_of_eq hcoef4 (hk5 _ (by decide)), haG4.imp fun g h => hasR_of_eq h (hk5 _ (by decide)),
      g4, hasR_of_eq hAr4 (hk5 _ (by decide)), hg4⟩
  refine good_mono NF ?_ (lut_run S H NF hc mpk L he h6 _ h0'
    (hasR_congr hA5 fun q hq => by rw [Nat.zero_add]; exact matF_zero hq))
  rintro s6 ⟨hs6, hb6, hfr6, hAr6, haG6, hA6⟩
  refine ⟨hs6, hb6, hfr6, ?_, hAr6, haG6⟩
  rw [evalPKAt_succ mpk F hik hread]
  exact hA6

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA
