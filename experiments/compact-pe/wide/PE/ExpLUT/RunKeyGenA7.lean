import PE.ExpLUT.RunTensor
import PE.ExpLUT.RunShortDot
import PE.ExpLUT.RunKeyGenA6

noncomputable section

/-!
# Part A of `keyGen`: one automorphism of the rounds

One iteration of the rounds: slot `2^t + j` of `Ar` gets `Aut_{g_t}` of slot `j` (`aut_step`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch


/-- Base and frame preservation when one product temporarily uses Ak. -/
theorem tensor_base {D : Dims} {κ : ℕ} (mpk : MPKt D κ) (L : List ℕ)
    {s t : Store} {z : String} (hb : Base mpk L s) (hz : z = "Mid" ∨ z = "Ar")
    (hk : Tensor.Keep s t z) : Base mpk L t := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hb
  rcases hz with rfl|rfl <;>
    exact ⟨hasR_of_eq h1 (hk _ (by decide)), (hk _ (by decide)).trans h2,
      (hk _ (by decide)).trans h3, hasR_of_eq h4 (hk _ (by decide)),
      hasR_of_eq h5 (hk _ (by decide)), hasR_of_eq h6 (hk _ (by decide)),
      hasR_of_eq h7 (hk _ (by decide))⟩

/-- The digits `GInvT` writes into `VA` are short. -/
theorem short_gv {D : Dims} {s : Store} {A : Matrix (Fin 2) (Col (setting D).τ) (Rg D)}
    (h : HasR D.N D.K s "VA" (2 * D.K * (2 * D.K)) (gvF A)) :
    ∀ c < 4 * D.K * D.K, cnorm (rv D.N D.K s "VA" c) ≤ 16 := by
  intro c hc
  rw [rv_of_lookup h, List.toList_toArray, relems_rlist D.K_pos _ (by nlinarith)]
  exact (cnorm_binaryDigit_le _ _).trans (by decide)

/-- The body of the rounds. -/
def autBody : Node := .seq [
  .call ⟨Aut, Aut.tm⟩ ["M4", "N", "K", "W", (.pow2 "t"), 0] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }] [{ buf := "Ak", idx := { base := 0, terms := [] } }],
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Ak", idx := { base := 0, terms := [] } }] [{ buf := "VA", idx := { base := 0, terms := [] } }],
  ShortDot.tensorRowsS "M4" ⟨"mpk", ⟨(.mul (.add "oAaut" (.mul "t" "AD")) "N"), [("row", (.mul "G4" "N")), ("col", "N")]⟩⟩ "Mid",
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "Mid", idx := { base := 0, terms := [] } }] [{ buf := "VM", idx := { base := 0, terms := [] } }],
  pkRows "mpk" "VM" "Ar" (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N") (.mul (.mul (.add (.pow2 "t") "j") "M4") "N")]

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
        HasR D.N D.K s' "Ar" (2 ^ D.b * (4 * D.K)) (patch gAr ((2 ^ t + jj) * (4 * D.K)) (4 * D.K)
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
  refine good_bind NF (ShortDot.writeResultS _ κ H NF hc h3 hs2 he.N he.K he.M4 he.G4
    (ox := oAaut' D κ + t * (16 * D.K ^ 3)) (by constructor <;> decide)
    (by intro r c i j; simp [Index.eval, Size.eval, bindVar, he.oAaut, ht, he.AD, he.G4, he.N]; ring)
    (short_gv hVA)
    (a := ⟨"mpk", ⟨(.mul (.add "oAaut" (.mul "t" "AD")) "N"), []⟩⟩) (b := r0 "VA") rfl rfl
    (by simp [Index.eval, Size.eval, he.oAaut, ht, he.AD, he.N])
    (by rw [Nat.zero_mul]; exact r0_idx κ env _)
    (Y_mulPK he s2 (x := { buf := "mpk", idx := { base := (.mul (.add "oAaut" (.mul "t" "AD")) "N"), terms := [] } })
      hmpk2 (o := oAaut' D κ + t * (16 * D.K ^ 3))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, ht, he.oAaut,
        he.AD, he.N])
      (by have h := Nat.mul_le_mul_right (16 * D.K ^ 3) (show t + 1 ≤ D.b by omega)
          rw [Nat.add_mul, Nat.one_mul] at h; linarith) (mpk.Aaut ⟨t, htb⟩) (fun q hq => mpkF_Aaut mpk ⟨t, htb⟩ hq)
      hVA (r0_idx κ env "VA") (by nlinarith) _ (fun q _ => rfl)))
    fun s3 ⟨hs3, hk3, writeMid⟩ => ?_
  obtain ⟨arr,ha,hz⟩ := sz_full hs2 (nm := "Mid") (k := 4 * D.K) (N := D.N)
    rfl (by simp only [Size.eval, he.M4, he.N])
  have hMid := hasR_full ha hz writeMid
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
  have hfin := PKRows.writeResult (explutCircuit S) κ H NF hc h5 hs4 he.N he.K hK he.C2
    (ox := oH' D + 2 * t * (4 * D.K)) (oz := (2 ^ t + jj) * (4 * D.K))
    (by omega) (by constructor <;> decide)
    (by constructor <;> intros <;> simp [Size.eval, bindVar, ht, hj, he.oH, he.M4, he.N])
    (by simp [Size.eval, ht, he.oH, he.M4, he.N])
    (Y_mulG he s4 (x := { buf := "mpk", idx := { base := (.mul (.add "oH" (.mul (.mul 2 "t") "M4")) "N"), terms := [] } })
      hmpk4 (o := oH' D + 2 * t * (4 * D.K))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, ht, he.oH,
        he.M4, he.N])
      (by have h := Nat.mul_le_mul_right (4 * D.K) (show 2 * t + 1 ≤ 2 * D.b by omega)
          have h' := Nat.zero_le (κ * (2 * D.K) + κ * (16 * D.K ^ 3) + D.b * (16 * D.K ^ 3))
          simp only [oAaut', oAin', oA0']; rw [Nat.add_mul, Nat.one_mul] at h; linarith)
      (mpk.H (⟨t, htb⟩, 0))
      (fun q hq => mpkF_H mpk ⟨t, htb⟩ 0 hq) hVM (r0_idx κ env "VM") (by nlinarith) _
      (fun q _ => rfl))
  refine good_mono NF (fun s5 h5 => ?_) hfin
  obtain ⟨hs5, hk5, writeAr⟩ := h5
  have hAr5 := hasR_wr hAr4 writeAr (by nlinarith)
  have hk : ∀ c, c ∉ ["Ak", "VA", "Mid", "VM", "Ar"] → s5.lookup c = s.lookup c := by
    intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hc
    obtain ⟨c1, c2, c3, c4, c5⟩ := hc
    exact (hk5 c (by simp [c5,c1])).trans ((hk4 c c4).trans ((hk3 c (by simp [c3, c1])).trans ((hk2 c c2).trans (hk1 c c1))))
  refine ⟨hs5, ?_, ?_, hk, hAr5⟩
  · exact pk_base mpk L (base_keep mpk L (tensor_base mpk L (base_keep mpk L (base_keep mpk L
      hb (by decide) hk1) (by decide) hk2) (by decide) hk3) (by decide) hk4) (by decide) hk5
  · exact tensor_fr (fr_keep (tensor_fr (fr_keep (fr_keep hfr (by decide) hk1) (by decide) hk2)
      (by decide) hk3) (by decide) hk4) (by decide) hk5

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA
