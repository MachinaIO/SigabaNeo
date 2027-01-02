import PE.ExpLUT.RunKeyGenA6

noncomputable section

/-!
# Part A of `keyGen`: one automorphism of the rounds

One iteration of the rounds: slot `2^t + j` of `Ar` gets `Aut_{g_t}` of slot `j` (`aut_step`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

/-- The body of the rounds. -/
def autBody : Node := .seq [
  .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
  .call ⟨MatMulT, MatMulT.tm⟩ ["M4", "G4", 1, "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } }, { buf := "VA", idx := { base := 0, terms := [] } }] [{ buf := "Mid", idx := { base := 0, terms := [] } }],
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
  .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } }, { buf := "VM", idx := { base := 0, terms := [] } }] [{ buf := "Ar", idx := { base := (.mul (.mul (.add (.pow2 "t") "j") "M4") "N"), terms := [] } }]]

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) {κ : ℕ} (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} (mpk : MPKt D κ) (L : List ℕ)

include hc in
/-- **One automorphism**: slot `2^t + j` of `Ar` gets `Aut_{g_t}(A)`, for `A` in slot `j`. -/
theorem aut_step {env : String → ℕ} (he : EnvA D κ env) {t jj : ℕ} (ht : env "t" = t)
    (hj : env "j" = jj) (htb : t < D.b) (hjj : jj < 2 ^ t) {s0 s : Store}
    (hsafe : Safe (explutCircuit S) κ autBody env) (hs : Fits (explutCircuit S) κ env s)
    (hb : Base mpk L s) (hfr : Fr s0 s)
    {gAr : ℕ → Rg D} (hAr : HasR D.N D.K s "Ar" (2 ^ D.b * (4 * D.K)) gAr)
    (A : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (hA : ∀ q < 4 * D.K, gAr (jj * (4 * D.K) + q) = matF D A q) :
    Good NF (fun s' => Fits (explutCircuit S) κ env s' ∧ Base mpk L s' ∧ Fr s0 s' ∧
        (∀ c, c ∉ ["Ak", "VA", "Mid", "VM", "Ar"] → s'.lookup c = s.lookup c) ∧
        HasR D.N D.K s' "Ar" (2 ^ D.b * (4 * D.K)) (upd gAr ((2 ^ t + jj) * (4 * D.K)) (4 * D.K)
          (matF D (autPK (setting D) ((setting D).kf t) (mpk.H (⟨t, htb⟩, 0)) (mpk.Aaut ⟨t, htb⟩) A))))
      (Node.run (explutCircuit S) κ H autBody env s) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hsafe
  have hmpk := hb.1
  have hK := D.K_pos
  have h2t : 2 ^ t + jj < 2 ^ D.b := by
    have : 2 ^ (t + 1) ≤ 2 ^ D.b := Nat.pow_le_pow_right (by norm_num) htb
    rw [pow_succ] at this; omega
  rw [autBody, Node.run_seq, Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h1 hs
    (sz_full hs (nm := "Ak") rfl (by simp only [Size.eval, he.M4, he.N])) (r0_idx κ env "Ak")
    (Y_aut he s ht hAr (o := jj * (4 * D.K))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hj, he.M4, he.N])
      (by nlinarith) A hA))
    fun s1 ⟨hs1, hk1, hAk⟩ => ?_
  rw [Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h2 hs1
    (sz_full hs1 (nm := "VA") rfl (by simp only [Size.eval, he.G4, he.N]; ring)) (r0_idx κ env "VA")
    (Y_ginv he s1 (x := r0 "Ak") hAk (o := 0) (by rw [Nat.zero_mul]; exact r0_idx κ env _) (by omega)
      (autMat (setting D) ((setting D).kf t) A) (fun q _ => by rw [Nat.zero_add])))
    fun s2 ⟨hs2, hk2, hVA⟩ => ?_
  rw [Node.runAll_cons]
  have hmpk2 := hasR_of_eq hmpk ((hk2 _ (by decide)).trans (hk1 _ (by decide)))
  refine good_bind NF (call_full _ κ H NF hc h3 hs2
    (sz_full hs2 (nm := "Mid") rfl (by simp only [Size.eval, he.M4, he.N])) (r0_idx κ env "Mid")
    (Y_mulPK he s2 (x := { buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } })
      hmpk2 (o := oAaut D κ + t * (16 * D.K ^ 3))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, ht, he.oAaut,
        he.AD, he.N])
      (by have h := Nat.mul_le_mul_right (16 * D.K ^ 3) (show t + 1 ≤ D.b by omega)
          rw [Nat.add_mul, Nat.one_mul] at h; linarith) (mpk.Aaut ⟨t, htb⟩) (fun q hq => mpkF_Aaut mpk ⟨t, htb⟩ hq)
      hVA (r0_idx κ env "VA") (by nlinarith) _ (fun q _ => rfl)))
    fun s3 ⟨hs3, hk3, hMid⟩ => ?_
  rw [Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h4 hs3
    (sz_full hs3 (nm := "VM") rfl (by simp only [Size.eval, he.G4, he.N]; ring)) (r0_idx κ env "VM")
    (Y_ginv he s3 (x := r0 "Mid") hMid (o := 0) (by rw [Nat.zero_mul]; exact r0_idx κ env _) (by omega)
      (mulPK (setting D) (autMat (setting D) ((setting D).kf t) A) (mpk.Aaut ⟨t, htb⟩))
      (fun q _ => by rw [Nat.zero_add])))
    fun s4 ⟨hs4, hk4, hVM⟩ => ?_
  rw [Node.runAll_cons]
  simp only [Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have hAr4 : HasR D.N D.K s4 "Ar" (2 ^ D.b * (4 * D.K)) gAr :=
    hasR_of_eq hAr ((hk4 _ (by decide)).trans ((hk3 _ (by decide)).trans
      ((hk2 _ (by decide)).trans (hk1 _ (by decide)))))
  have hmpk4 := hasR_of_eq hmpk2 ((hk4 _ (by decide)).trans (hk3 _ (by decide)))
  have hfin := call_patch (explutCircuit S) κ H NF hc h5 hs4 hAr4 (o := (2 ^ t + jj) * (4 * D.K))
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, ht, hj, he.M4,
      he.N])
    (by nlinarith)
    (Y_mulG he s4 (x := { buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } })
      hmpk4 (o := oH D + 2 * t * (4 * D.K))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, ht, he.oH,
        he.M4, he.N])
      (by have h := Nat.mul_le_mul_right (4 * D.K) (show 2 * t + 1 ≤ 2 * D.b by omega)
          have h' := Nat.zero_le (κ * (2 * D.K) + κ * (16 * D.K ^ 3) + D.b * (16 * D.K ^ 3))
          simp only [oAaut, AD_pow, oAin, M4, oA0, oa, C2, J2, M4]; rw [Nat.add_mul, Nat.one_mul] at h; linarith)
      (mpk.H (⟨t, htb⟩, 0))
      (fun q hq => mpkF_H mpk ⟨t, htb⟩ 0 hq) hVM (r0_idx κ env "VM") (by nlinarith) _
      (fun q _ => rfl))
  refine good_mono NF (fun s5 h5 => ?_) hfin
  obtain ⟨hs5, hk5, hAr5⟩ := h5
  have hk : ∀ c, c ∉ ["Ak", "VA", "Mid", "VM", "Ar"] → s5.lookup c = s.lookup c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    exact (hk5 c c5).trans ((hk4 c c4).trans ((hk3 c c3).trans ((hk2 c c2).trans (hk1 c c1))))
  refine ⟨hs5, ?_, ?_, hk, hAr5⟩
  · exact base_keep mpk L (base_keep mpk L (base_keep mpk L (base_keep mpk L (base_keep mpk L
      hb (by decide) hk1) (by decide) hk2) (by decide) hk3) (by decide) hk4) (by decide) hk5
  · exact fr_keep (fr_keep (fr_keep (fr_keep (fr_keep hfr (by decide) hk1) (by decide) hk2)
      (by decide) hk3) (by decide) hk4) (by decide) hk5

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA
