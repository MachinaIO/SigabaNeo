import PE.ExpLUT.RunPKRows
import PE.ExpLUT.RunKeyGenA5

noncomputable section

/-!
# Part A of `keyGen`: one term of the table

The stores of the run (`Base`, `Fr`), and one iteration of the loop of the table: `Acur` gains
`A_j G⁻¹(α_j G)` (`lut_step`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

/-! ### Stores -/

section Stores

variable {D : Dims} {κ : ℕ} (mpk : MPKt D κ) (L : List ℕ)

/-- The buffers `keyMidA` reads and does not change (after its first nodes). -/
def Base (s : Store) : Prop :=
  HasR D.N D.K s "mpk" (oAaut' D κ + D.b * (16 * D.K ^ 3) + 2) (mpkF D mpk) ∧
  s.lookup "tab" = some L.toArray ∧ s.lookup "mode" = some (modeL κ).toArray ∧
  HasR D.N D.K s "e10" 2 e10F ∧ HasR D.N D.K s "e01" 2 e01F ∧
  HasR D.N D.K s "zero" (4 * D.K + 2 ^ D.b) 0 ∧ HasR D.N D.K s "g0" (2 * D.K) (g0F D)

/-- The store agrees with `s0` outside the buffers `keyMidA` writes. -/
def Fr (s0 s : Store) : Prop := ∀ b, b ∉ writesA → s.lookup b = s0.lookup b

theorem hasR_of_eq {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) (e : s'.lookup b = s.lookup b) : HasR N K s' b n f := by
  unfold HasR at *; rw [e, h]

theorem base_keep {s s' : Store} {z : String} (hb : Base mpk L s)
    (hz : z ∉ ["mpk", "tab", "mode", "e10", "e01", "zero", "g0"])
    (hk : ∀ c, c ≠ z → s'.lookup c = s.lookup c) : Base mpk L s' := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hz
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  obtain ⟨z1, z2, z3, z4, z5, z6, z7⟩ := hz
  exact ⟨hasR_of_eq h1 (hk _ (Ne.symm z1)), (hk _ (Ne.symm z2)).trans h2,
    (hk _ (Ne.symm z3)).trans h3, hasR_of_eq h4 (hk _ (Ne.symm z4)),
    hasR_of_eq h5 (hk _ (Ne.symm z5)), hasR_of_eq h6 (hk _ (Ne.symm z6)),
    hasR_of_eq h7 (hk _ (Ne.symm z7))⟩

theorem fr_keep {s0 s s' : Store} {z : String} (hf : Fr s0 s) (hz : z ∈ writesA)
    (hk : ∀ c, c ≠ z → s'.lookup c = s.lookup c) : Fr s0 s' :=
  fun b hb => (hk b fun h => hb (h ▸ hz)).trans (hf b hb)

theorem pk_base {s t : Store} {z : String} (hb : Base mpk L s) (hz : z = "Ar" ∨ z = "tA")
    (hk : Tensor.Keep s t z) : Base mpk L t := by
  obtain ⟨h1,h2,h3,h4,h5,h6,h7⟩ := hb
  rcases hz with rfl|rfl <;>
    exact ⟨hasR_of_eq h1 (hk _ (by decide)), (hk _ (by decide)).trans h2,
      (hk _ (by decide)).trans h3, hasR_of_eq h4 (hk _ (by decide)),
      hasR_of_eq h5 (hk _ (by decide)), hasR_of_eq h6 (hk _ (by decide)),
      hasR_of_eq h7 (hk _ (by decide))⟩

end Stores

theorem tensor_fr {s0 s t : Store} {z : String} (hf : Fr s0 s) (hz : z ∈ writesA)
    (hk : Tensor.Keep s t z) : Fr s0 t := by
  intro b hb
  apply Eq.trans _ (hf b hb)
  apply hk
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or]
  exact ⟨fun e => hb (e ▸ hz), fun e => hb (e ▸ (by decide : "Ak" ∈ writesA))⟩

theorem sz_full {S κ : ℕ} {env : String → ℕ} {s : Store} (hs : Fits (explutCircuit S) κ env s)
    {nm : String} {len w : Size} (hb : (explutCircuit S).buffer? nm = some ⟨nm, len, w⟩) {k N : ℕ}
    (hl : len.eval κ env = k * N) : ∃ a, s.lookup nm = some a ∧ a.size = k * N := by
  obtain ⟨a, ha, hz⟩ := size_of_fits hs hb
  exact ⟨a, ha, hz.trans hl⟩

/-- The scaled gadget does not depend on the old content of the buffer. -/
theorem patch2_indep {α : Type*} {K : ℕ} (g g' f1 f2 : ℕ → α) {q : ℕ} (hq : q < 4 * K) :
    patch (patch g 0 (2 * K) f1) (2 * K) (2 * K) f2 q =
      patch (patch g' 0 (2 * K) f1) (2 * K) (2 * K) f2 q := by
  unfold patch
  split_ifs <;> first | rfl | omega

theorem smulG_entry' {D : Dims} (g : ℕ → Rg D) (α : Rg D) {q : ℕ} (hq : q < 4 * D.K) :
    patch (patch g 0 (2 * D.K) (sgF α e10F)) (2 * D.K) (2 * D.K) (sgF α e01F) q =
      matF D (α • (setting D).G) q := by
  rw [patch2_indep g (fun _ => 0) _ _ hq]
  obtain ⟨a, x, rfl⟩ := exists_entry hq
  exact smulG_entry α a x

/-! ### One term of the table -/

/-- The body of the loop of the table. -/
def lutBody : Node := .seq [
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
  .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
  .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
  pkRows "Ar" "VG" "tA" (.mul (.mul "j" "M4") "N") 0,
  .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]]

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S : ℕ) {κ : ℕ} (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable {D : Dims} (mpk : MPKt D κ) (L : List ℕ)

include hc in
/-- **One term of the table**: `Acur ← Acur + A_j G⁻¹(α_j G)`. -/
theorem lut_step {env : String → ℕ} (he : EnvA D κ env) {jj : ℕ} (hj : env "j" = jj)
    (hjj : jj < 2 ^ D.b) {s0 s : Store}
    (hsafe : Safe (explutCircuit S) κ lutBody env) (hs : Fits (explutCircuit S) κ env s)
    (hb : Base mpk L s) (hfr : Fr s0 s)
    {α : ℕ → Rg D} (hcoef : HasR D.N D.K s "coef" (2 ^ D.b) α)
    {gAr : ℕ → Rg D} (hAr : HasR D.N D.K s "Ar" (2 ^ D.b * (4 * D.K)) gAr)
    (R : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (hR : ∀ q < 4 * D.K, gAr (jj * (4 * D.K) + q) = matF D R q)
    {gaG : ℕ → Rg D} (haG : HasR D.N D.K s "aG" (4 * D.K) gaG)
    (Acc : Matrix (Fin 2) (Col (setting D).τ) (Rg D))
    (hA : HasR D.N D.K s "Acur" (4 * D.K) (matF D Acc)) :
    Good NF (fun s' => Fits (explutCircuit S) κ env s' ∧ Base mpk L s' ∧ Fr s0 s' ∧
        HasR D.N D.K s' "coef" (2 ^ D.b) α ∧ HasR D.N D.K s' "Ar" (2 ^ D.b * (4 * D.K)) gAr ∧
        (∃ g, HasR D.N D.K s' "aG" (4 * D.K) g) ∧
        HasR D.N D.K s' "Acur" (4 * D.K) (matF D (Acc + smulPK (setting D) (α jj) R)))
      (Node.run (explutCircuit S) κ H lutBody env s) := by
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hsafe
  have he10 := hb.2.2.2.1
  have he01 := hb.2.2.2.2.1
  have hK := D.K_pos
  have hci : ({ base := (.mul "j" "N"), terms := [] } : Index).eval κ env = jj * D.N := by
    simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hj, he.N]
  rw [lutBody, Node.run_seq, Node.runAll_cons]
  refine good_bind NF (call_patch _ κ H NF hc h1 hs haG (o := 0) (by rw [Nat.zero_mul]; exact r0_idx κ env _) (by omega)
    (Y_scaleG he s hcoef hci (by omega) he10 (r0_idx κ env "e10") le_rfl e10F (fun _ _ => rfl)))
    fun s1 ⟨hs1, hk1, haG1⟩ => ?_
  rw [Node.runAll_cons]
  refine good_bind NF (call_patch _ κ H NF hc h2 hs1 haG1 (o := 2 * D.K)
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, he.C2, he.N])
    (by omega)
    (Y_scaleG he s1 (hasR_of_eq hcoef (hk1 _ (by decide))) hci (by omega)
      (hasR_of_eq he01 (hk1 _ (by decide))) (r0_idx κ env "e01") le_rfl e01F (fun _ _ => rfl)))
    fun s2 ⟨hs2, hk2, haG2⟩ => ?_
  rw [Node.runAll_cons]
  refine good_bind NF (call_full _ κ H NF hc h3 hs2
    (sz_full hs2 (nm := "VG") rfl (by simp only [Size.eval, he.G4, he.N]; ring)) (r0_idx κ env "VG")
    (Y_ginv he s2 (x := r0 "aG") haG2 (o := 0) (by rw [Nat.zero_mul]; exact r0_idx κ env _) (by omega) (α jj • (setting D).G)
      (fun q hq => by rw [Nat.zero_add]; exact smulG_entry' gaG (α jj) hq)))
    fun s3 ⟨hs3, hk3, hVG⟩ => ?_
  rw [Node.runAll_cons]
  have hAr3 : HasR D.N D.K s3 "Ar" (2 ^ D.b * (4 * D.K)) gAr :=
    hasR_of_eq hAr ((hk3 _ (by decide)).trans ((hk2 _ (by decide)).trans (hk1 _ (by decide))))
  refine good_bind NF (PKRows.writeResult _ κ H NF hc h4 hs3 he.N he.K hK he.C2
    (ox := jj * (4 * D.K)) (oz := 0) (by omega) (by constructor <;> decide)
    (by constructor <;> intros <;> simp [Size.eval, bindVar, hj, he.M4, he.N])
    (by simp [Size.eval, hj, he.M4, he.N])
    (Y_mulG he s3 hAr3 (o := jj * (4 * D.K))
      (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hj, he.M4, he.N])
      (by nlinarith) R hR hVG (r0_idx κ env "VG") (by nlinarith) _ (fun q _ => rfl)))
    fun s4 ⟨hs4, hk4, writeA⟩ => ?_
  obtain ⟨arr,ha,hz⟩ := sz_full hs3 (nm := "tA") (k := 4 * D.K) (N := D.N)
    rfl (by simp only [Size.eval, he.M4, he.N])
  rw [Nat.zero_mul] at writeA
  have htA := hasR_full ha hz writeA
  rw [Node.runAll_cons]
  simp only [Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have hA4 : HasR D.N D.K s4 "Acur" (4 * D.K) (matF D Acc) :=
    hasR_of_eq hA ((hk4 _ (by decide)).trans ((hk3 _ (by decide)).trans
      ((hk2 _ (by decide)).trans (hk1 _ (by decide)))))
  have hfin := call_full (explutCircuit S) κ H NF hc h5 hs4 (size_of_hasR hA4) (r0_idx κ env "Acur")
    (Y_radd he s4 hA4 (r0_idx κ env "Acur") le_rfl htA (r0_idx κ env "tA") le_rfl Acc
      (smulPK (setting D) (α jj) R) (fun q _ => rfl) (fun q _ => rfl))
  refine good_mono NF (fun s5 h5 => ?_) hfin
  obtain ⟨hs5, hk5, hA5⟩ := h5
  have hk : ∀ c, c ≠ "aG" → c ≠ "VG" → c ∉ ["tA","Ak"] → c ≠ "Acur" → s5.lookup c = s.lookup c :=
    fun c c1 c2 c3 c4 => (hk5 c c4).trans ((hk4 c c3).trans ((hk3 c c2).trans
      ((hk2 c c1).trans (hk1 c c1))))
  refine ⟨hs5, ?_, ?_, hasR_of_eq hcoef (hk _ (by decide) (by decide) (by decide) (by decide)),
    hasR_of_eq hAr (hk _ (by decide) (by decide) (by decide) (by decide)),
    ⟨_, hasR_of_eq haG2 ((hk5 _ (by decide)).trans ((hk4 _ (by decide)).trans (hk3 _ (by decide))))⟩,
    hA5⟩
  · exact base_keep mpk L (pk_base mpk L (base_keep mpk L (base_keep mpk L (base_keep mpk L
      hb (by decide) hk1) (by decide) hk2)
      (by decide) hk3) (by decide) hk4) (by decide) hk5
  · exact fr_keep (tensor_fr (fr_keep (fr_keep (fr_keep hfr (by decide) hk1) (by decide) hk2)
      (by decide) hk3) (by decide) hk4) (by decide) hk5

end Run

end AdvancedCryptography.ExpLUT.Arch.KGA
