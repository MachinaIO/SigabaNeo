import PE.ExpLUT.RunWideAut
import PE.ExpLUT.RunKeyGenC1Steps

noncomputable section

/-!
# The first loop of `keyMidC1`

For every exponent `i < W`, `yk[i]` gets the blocks `β_i` and the `σ_i(H_k)` parts of the blocks
`η_{i,k}` of `M_F (p, 0)` (`loop1`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC1

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-! ### The nodes -/

def n1 : Node :=
  .loop "k" "mb" (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := 0, terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }])
def n2 : Node :=
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "yk", idx := { base := 0, terms := [("i", "N")] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]
def nProd : Node :=
  .call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"] [{ buf := "sB", idx := { base := 0, terms := [("j", "N")] } }, { buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("j", "N")] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }]
def n3 : Node :=
  .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "mpk", idx := { base := (.mul "oH" "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }]
def n4 : Node :=
  .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }]
def n5 : Node :=
  .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [("i", "N")] } }]

def nDot : Node := .loop "j" "mb" (.seq [nProd, n5])

theorem keyMidC1_head : keyMidC1.head? = some (.loop "i" "W" (.seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])])) := rfl

section Loop

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (D : Dims) (he : EnvOK S κ D) (msk : MSKt D κ) (p : Samplers.PI D → Rg D)
  (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n)) (s0 : Store)



/-- Row `r` of the first loop: the blocks `β_r` and the `σ_r(H_k)` parts of `η_{r,k}`. -/
noncomputable def Y1 (r : ℕ) : RD D :=
  Yb D msk.mpk p r + ∑ k ∈ Finset.range (2 * D.b), Yh D msk.mpk p r k

/-- The invariant of the inner loop. -/
def J1 (i k : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧ Fr s0 s ∧
  (∃ g, HasR D.N D.K s "yk" (envG S κ "W") g ∧ (∀ r < i, g r = Y1 κ D msk p r) ∧
     g i = Yb D msk.mpk p i + ∑ k' ∈ Finset.range k, Yh D msk.mpk p i k') ∧
  (∃ g, HasR D.N D.K s "sB" (envG S κ "BC") g) ∧ (∃ g, HasR D.N D.K s "gk" (envG S κ "W") g) ∧
  (∃ g, HasR D.N D.K s "tg" (envG S κ "W") g)

theorem expOf_zero (W j : ℕ) : expOf W j 0 = j := by simp [expOf]

include hc he in
theorem inner_step (hmpk : HasR D.N D.K s0 "mpk" (envG S κ "P") (mpkF D msk.mpk))
    (hkey : HasR D.N D.K s0 "key" (envG S κ "KC") (keyF D (assemble p 0)))
    {i : ℕ} (hi : i < 2 ^ D.b) (hNi : NoBufVar (explutCircuit S) "i")
    (hNk : NoBufVar (explutCircuit S) "k") {k : ℕ} (hk : k < 2 * D.b)
    (hsafe : Safe (explutCircuit S) κ (.seq [n3, n4, n5]) (bindVar (bindVar (envG S κ) "i" i) "k" k))
    (s : Store) (hs : J1 S κ D msk p s0 i k s) :
    Good NF (J1 S κ D msk p s0 i (k + 1))
      (Node.run (explutCircuit S) κ H (.seq [n3, n4, n5]) (bindVar (bindVar (envG S κ) "i" i) "k" k) s) := by
  obtain ⟨hf, hfr, ⟨gy, hy, hy1, hy2⟩, hsB, hgk, htg⟩ := hs
  obtain ⟨h3, h4, h5, -⟩ := hsafe
  have hK0 : 0 < D.K := Dims.K_pos _
  have hfit : ∀ s, Fits (explutCircuit S) κ (envG S κ) s →
      Fits (explutCircuit S) κ (bindVar (bindVar (envG S κ) "i" i) "k" k) s := fun s h =>
    (fits_bindVar _ κ k hNk s).mpr ((fits_bindVar _ κ i hNi s).mpr h)
  have hfit' : ∀ s, Fits (explutCircuit S) κ (bindVar (bindVar (envG S κ) "i" i) "k" k) s →
      Fits (explutCircuit S) κ (envG S κ) s := fun s h =>
    (fits_bindVar _ κ i hNi s).mp ((fits_bindVar _ κ k hNk s).mp h)
  have hmpk' := hasR_fr hfr (by decide) hmpk
  have hkey' := hasR_fr hfr (by decide) hkey
  obtain ⟨a3, ha3, hz3⟩ := fits_lookup _ κ (hfit s hf) (bufsf_ck S)
  have hP : 2 * (D.mb + D.K) + k * (4 * D.K) + 2 * D.K ≤ envG S κ "P" := by
    rw [he.P]; unfold nMPK
    have : (k + 1) * (4 * D.K) ≤ 2 * D.b * (4 * D.K) := Nat.mul_le_mul_right _ hk
    rw [Nat.succ_mul] at this
    omega
  have hKC : 2 ^ D.b * (D.mb + D.K) + (i * (2 * D.b) + k) * (2 * D.K) + 2 * D.K * 1 ≤
      envG S κ "KC" := by
    rw [he.KC]; unfold nKey
    have h1 : (i + 1) * (2 * D.b) ≤ 2 ^ D.b * (2 * D.b) :=
      Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h1
    have : i * (2 * D.b) + k + 1 ≤ 2 ^ D.b * (2 * D.b) := by omega
    have : (i * (2 * D.b) + k + 1) * (2 * D.K) ≤ 2 ^ D.b * (2 * D.b) * (2 * D.K) :=
      Nat.mul_le_mul_right _ this
    rw [Nat.succ_mul] at this
    omega
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  refine good_bind NF (call_full' _ κ H NF hc h3 (hfit s hf) ha3 (N := D.N) (K := D.K) (mm := 2 * D.K)
    (by rw [hz3]; ev he <;> ring) (by ev he) [2 * D.K, D.N, D.K, 2 ^ D.b, i, 0] (by ev he) (fun cs => by
      rw [reads_Aut, rdRef_hasR hmpk' (o := 2 * (D.mb + D.K) + k * (4 * D.K)) (by ev he <;> ring)
        (by omega), meaning_Aut hK0])) fun s3 hs3 => ?_
  obtain ⟨hf3, hk3, hck⟩ := hs3
  obtain ⟨a4, ha4, hz4⟩ := fits_lookup _ κ hf3 (bufsf_r1 S)
  have hkey3 := hasR_frame hk3 (by decide) hkey'
  refine good_bind NF (call_full' _ κ H NF hc h4 hf3 ha4 (N := D.N) (K := D.K) (mm := 1)
    (by rw [hz4]; ev he <;> ring) (by ev he) [2 * D.K, 1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_VecMat, rdRef_hasR hck (o := 0) (by ev he) (by omega),
        rdRef_hasR hkey3 (o := 2 ^ D.b * (D.mb + D.K) + (i * (2 * D.b) + k) * (2 * D.K))
          (by ev he <;> ring) hKC, meaning_VecMat hK0])) fun s4 hs4 => ?_
  obtain ⟨hf4, hk4, hr1⟩ := hs4
  have hy4 := hasR_frame hk4 (by decide) (hasR_frame hk3 (by decide) hy)
  refine good_bind NF (call_hasR' _ κ H NF hc h5 hf4 hy4 (o := i)
    (N := D.N) (K := D.K) (mm := 1) (by ev he <;> ring) (by rw [he.W]; omega) [1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_RAdd, rdRef_hasR hy4 (o := i) (by ev he <;> ring) (by rw [he.W]; omega),
        rdRef_hasR hr1 (o := 0) (by ev he) (by omega), meaning_RAdd hK0])) fun s5 hs5 => ?_
  rw [LawfulFailure.pure_eq]
  refine good_pure NF ?_
  obtain ⟨hf5, hk5, hy5⟩ := hs5
  have fr5 : Fr s0 s5 := fr_step (by decide) (fr_step (by decide) (fr_step (by decide) hfr hk3) hk4) hk5
  have hsame : ∀ {b : String} {n : ℕ} {f : ℕ → Rg D}, b ≠ "ck" → b ≠ "r1" → b ≠ "yk" →
      HasR D.N D.K s b n f → HasR D.N D.K s5 b n f := fun h1 h2 h3' h =>
    hasR_frame hk5 h3' (hasR_frame hk4 h2 (hasR_frame hk3 h1 h))
  refine ⟨hfit' s5 hf5, fr5, ⟨_, hy5, fun r hr => ?_, ?_⟩,
    hsB.imp fun _ h => hsame (by decide) (by decide) (by decide) h,
    hgk.imp fun _ h => hsame (by decide) (by decide) (by decide) h,
    htg.imp fun _ h => hsame (by decide) (by decide) (by decide) h⟩
  · rw [patch_out _ _ (Or.inl hr)]; exact hy1 r hr
  · rw [patch_in _ _ le_rfl (by omega), Nat.sub_self, Finset.sum_range_succ, ← add_assoc]
    simp only [Nat.add_zero, Nat.zero_add] at hy2 ⊢
    rw [hy2]
    congr 1
    unfold Yh
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [expOf_zero, Nat.zero_add, Nat.mul_one, Nat.add_zero, Nat.add_assoc]
    rfl

/-- The invariant of the first loop. -/
def I1 (i : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧ Fr s0 s ∧
  (∃ g, HasR D.N D.K s "yk" (envG S κ "W") g ∧ ∀ r < i, g r = Y1 κ D msk p r) ∧
  (∃ g, HasR D.N D.K s "sB" (envG S κ "BC") g) ∧ (∃ g, HasR D.N D.K s "gk" (envG S κ "W") g) ∧
  (∃ g, HasR D.N D.K s "tg" (envG S κ "W") g)

/-- Prefix of the former one-column VecMat, in the indexing of meaning_VecMat. -/
def betaSum (i : ℕ) (f g : ℕ → RD D) (j c : ℕ) : RD D :=
  ∑ a ∈ Finset.range j, f (0 + a) * g (i * (D.mb + D.K) + (a * 1 + c))

/-- The result of the complete sum is the original VecMat output. -/
theorem betaSum_meaning (i : ℕ) (f g : ℕ → RD D) (cs : List Bool) :
    VecMat.meaning [D.mb, 1, D.N, D.K]
      [rlist D.N D.K D.mb (fun a => f (0 + a)),
       rlist D.N D.K (D.mb * 1) (fun a => g (i * (D.mb + D.K) + a))] cs =
      [rlist D.N D.K 1 (betaSum D i f g D.mb)] := by
  rw [meaning_VecMat D.K_pos]
  rfl

/-- Only the destination ring and the dead product scratch can change. -/
def BetaInv (i : ℕ) (f g y : ℕ → RD D) (base : Store) (j : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s ∧
  (∀ b, b ≠ "yk" → b ≠ "r1" → s.lookup b = base.lookup b) ∧
  HasR D.N D.K s "yk" (envG S κ "W") (patch y i 1 (betaSum D i f g j))

include hc he in
theorem beta_step {i : ℕ} (hi : i < 2 ^ D.b)
    (hKC : i * (D.mb + D.K) + D.mb * 1 ≤ envG S κ "KC")
    {f g y : ℕ → RD D} {base : Store}
    (hf : HasR D.N D.K base "sB" (envG S κ "BC") f)
    (hg : HasR D.N D.K base "key" (envG S κ "KC") g)
    (hNj : NoBufVar (explutCircuit S) "j") {j : ℕ} (hj : j < D.mb)
    (hsafe : Safe (explutCircuit S) κ (.seq [nProd, n5])
      (bindVar (bindVar (envG S κ) "i" i) "j" j))
    (s : Store) (hs : BetaInv S κ D i f g y base j s) :
    Good NF (BetaInv S κ D i f g y base (j + 1))
      (Node.run (explutCircuit S) κ H (.seq [nProd, n5])
        (bindVar (bindVar (envG S κ) "i" i) "j" j) s) := by
  obtain ⟨hfit, hfr, hy⟩ := hs
  obtain ⟨hmul, hadd, -⟩ := hsafe
  have hsB : HasR D.N D.K s "sB" (envG S κ "BC") f :=
    (hfr _ (by decide) (by decide)).trans hf
  have hkey : HasR D.N D.K s "key" (envG S κ "KC") g :=
    (hfr _ (by decide) (by decide)).trans hg
  have hfitj := (fits_bindVar _ κ j hNj s).mpr hfit
  obtain ⟨a, ha, hz⟩ := fits_lookup _ κ hfitj (bufsf_r1 S)
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  refine good_bind NF (call_full' _ κ H NF hc hmul hfitj ha (N := D.N) (K := D.K) (mm := 1)
    (by rw [hz]; ev he; ring) (by ev he) [1, 1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_VecMat, rdRef_hasR hsB (o := j) (by ev he; ring) (by rw [he.BC]; omega),
        rdRef_hasR hkey (o := i * (D.mb + D.K) + j) (by ev he; ring) (by omega),
        meaning_VecMat D.K_pos])) fun t ht => ?_
  obtain ⟨hft, hmt, hr⟩ := ht
  have hyt := hasR_frame hmt (by decide) hy
  refine good_bind NF (call_hasR' _ κ H NF hc hadd hft hyt (o := i) (mm := 1)
    (by ev he; ring) (by rw [he.W]; omega) [1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_RAdd, rdRef_hasR hyt (o := i) (by ev he; ring) (by rw [he.W]; omega),
        rdRef_hasR hr (o := 0) (by ev he) (by omega), meaning_RAdd D.K_pos]))
    fun u hu => ?_
  obtain ⟨hfu, hau, hyu⟩ := hu
  rw [LawfulFailure.pure_eq]
  refine good_pure NF ⟨(fits_bindVar _ κ j hNj u).mp hfu, fun b eby ebr =>
    (hau b eby).trans ((hmt b ebr).trans (hfr b eby ebr)), hasR_congr hyu ?_⟩
  intro r _
  by_cases hri : r = i
  · subst r
    simp [patch, betaSum, Finset.sum_range_succ]
  · have ho : r < i ∨ i + 1 ≤ r := by omega
    rw [patch_out _ _ ho, patch_out _ _ ho, patch_out _ _ ho]

include hc he in
/-- Clear the accumulator even when the input length is zero, then fold the products. -/
theorem beta_run {i : ℕ} (hi : i < 2 ^ D.b)
    (hKC : i * (D.mb + D.K) + D.mb * 1 ≤ envG S κ "KC")
    {f g y : ℕ → RD D} {s : Store}
    (hsB : HasR D.N D.K s "sB" (envG S κ "BC") f)
    (hkey : HasR D.N D.K s "key" (envG S κ "KC") g)
    (hy : HasR D.N D.K s "yk" (envG S κ "W") y)
    (hfit : Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s)
    (hz : Safe (explutCircuit S) κ n2 (bindVar (envG S κ) "i" i))
    (hl : Safe (explutCircuit S) κ nDot (bindVar (envG S κ) "i" i)) :
    Good NF (BetaInv S κ D i f g y s D.mb)
      (Node.run (explutCircuit S) κ H n2 (bindVar (envG S κ) "i" i) s >>= fun t =>
       Node.run (explutCircuit S) κ H nDot (bindVar (envG S κ) "i" i) t) := by
  obtain ⟨hn, hb⟩ := hl
  refine good_bind NF (call_hasR' _ κ H NF hc hz hfit hy (o := i) (mm := 1)
    (by ev he; ring) (by rw [he.W]; omega) [1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_RSub, rdRef_hasR hy (o := i) (by ev he; ring) (by rw [he.W]; omega),
        meaning_RSub D.K_pos])) fun t ht => ?_
  obtain ⟨hft, hzt, hyt⟩ := ht
  have hinit : BetaInv S κ D i f g y s 0 t := by
    refine ⟨hft, fun b e _ => hzt b e, hasR_congr hyt ?_⟩
    intro r _
    simp [patch, betaSum]
  have hlen : (Size.var "mb").eval κ (bindVar (envG S κ) "i" i) = D.mb := by ev he
  have h := good_loop (explutCircuit S) κ H NF (i := "j") (n := "mb")
    (b := .seq [nProd, n5]) (env := bindVar (envG S κ) "i" i) (s := t)
    (BetaInv S κ D i f g y s)
    (fun j hj => beta_step S κ D he H NF hc hi hKC hsB hkey hn (hlen ▸ hj) (hb j hj)) hinit
  rw [hlen] at h
  exact h

include hc he in
theorem outer_step (hmpk : HasR D.N D.K s0 "mpk" (envG S κ "P") (mpkF D msk.mpk))
    (hkey : HasR D.N D.K s0 "key" (envG S κ "KC") (keyF D (assemble p 0)))
    (hNi : NoBufVar (explutCircuit S) "i") {i : ℕ} (hi : i < 2 ^ D.b)
    (hsafe : Safe (explutCircuit S) κ (.seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])])
      (bindVar (envG S κ) "i" i))
    (s : Store) (hs : I1 S κ D msk p s0 i s) :
    Good NF (I1 S κ D msk p s0 (i + 1))
      (Node.run (explutCircuit S) κ H (.seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])])
        (bindVar (envG S κ) "i" i) s) := by
  obtain ⟨hf, hfr, ⟨gy, hy, hy1⟩, ⟨gB, hsB⟩, hgk, htg⟩ := hs
  obtain ⟨h1, h2, hDot, ⟨hNk, h3⟩, -⟩ := hsafe
  have hK0 : 0 < D.K := Dims.K_pos _
  have hfit : ∀ s, Fits (explutCircuit S) κ (envG S κ) s →
      Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s := fun s h => (fits_bindVar _ κ i hNi s).mpr h
  have hfit' : ∀ s, Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s →
      Fits (explutCircuit S) κ (envG S κ) s := fun s h => (fits_bindVar _ κ i hNi s).mp h
  have hmpk' := hasR_fr hfr (by decide) hmpk
  have hkey' := hasR_fr hfr (by decide) hkey
  have hKC : i * (D.mb + D.K) + D.mb * 1 ≤ envG S κ "KC" := by
    rw [he.KC]; unfold nKey
    have : (i + 1) * (D.mb + D.K) ≤ 2 ^ D.b * (D.mb + D.K) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at this
    omega
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  refine good_bind NF (WideAut.key _ κ H NF hc (x := "mpk") (y := "sB") (d := "mb")
    (n := D.mb) (W := 2 ^ D.b) (i := i) h1 (hfit s hf)
    (by ev he) (by ev he) (by ev he) (by ev he) (by ev he) hK0 hmpk' hsB
    (by rw [he.P]; unfold nMPK; omega) (by rw [he.BC]; omega)) fun s1 hs1 => ?_
  obtain ⟨hf1, hk1, hsB1⟩ := hs1
  have hy1' := hasR_frame hk1 (by decide) hy
  have hkey1 := hasR_frame hk1 (by decide) hkey'
  rw [← bind_assoc (Node.run (explutCircuit S) κ H n2 (bindVar (envG S κ) "i" i) s1)
    (fun t => Node.run (explutCircuit S) κ H nDot (bindVar (envG S κ) "i" i) t)]
  refine good_bind NF (beta_run S κ D he H NF hc hi hKC hsB1 hkey1 hy1' hf1 h2 hDot)
    fun s2 hs2 => ?_
  obtain ⟨hf2, hk2, hy2⟩ := hs2
  have hJ := good_loop (explutCircuit S) κ H NF (i := "k") (n := "J2") (b := .seq [n3, n4, n5])
    (env := bindVar (envG S κ) "i" i) (s := s2) (fun k s => J1 S κ D msk p s0 i k s)
    (fun k hk s hs => inner_step S κ D he msk p H NF hc s0 hmpk hkey hi hNi hNk
      (by have := hk; simp only [Size.eval, bindVar] at this; rw [if_neg (by decide), he.J2] at this
          exact this)
      (h3 k hk) s hs) ?_
  · refine good_bind NF hJ fun s3 hs3 => ?_
    rw [LawfulFailure.pure_eq]
    refine good_pure NF ?_
    have hn : (Size.var "J2").eval κ (bindVar (envG S κ) "i" i) = 2 * D.b := by
      simp only [Size.eval, bindVar]; rw [if_neg (by decide), he.J2]
    rw [hn] at hs3
    obtain ⟨hf3, hfr3, ⟨g, hg, hg1, hg2⟩, h3a, h3b, h3c⟩ := hs3
    refine ⟨hf3, hfr3, ⟨g, hg, fun r hr => ?_⟩, h3a, h3b, h3c⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
    · exact hg1 r hr
    · rw [hg2]; rfl
  · have hsame : ∀ {b : String} {n : ℕ} {f : ℕ → Rg D}, b ≠ "sB" → b ≠ "yk" → b ≠ "r1" →
        HasR D.N D.K s b n f → HasR D.N D.K s2 b n f := fun {b} {_} {_} e1 e2 e3 h =>
      (hk2 b e2 e3).trans ((hk1 b e1).trans h)
    refine ⟨hfit' s2 hf2, fun b hb =>
      (hk2 b (fun e => hb (e ▸ (by decide : "yk" ∈ wl)))
        (fun e => hb (e ▸ (by decide : "r1" ∈ wl)))).trans
        (fr_step (by decide) hfr hk1 b hb),
      ⟨_, hy2, fun r hr => ?_, ?_⟩, ⟨_, (hk2 "sB" (by decide) (by decide)).trans hsB1⟩,
      hgk.imp fun _ h => hsame (by decide) (by decide) (by decide) h,
      htg.imp fun _ h => hsame (by decide) (by decide) (by decide) h⟩
    · rw [patch_out _ _ (Or.inl hr)]; exact hy1 r hr
    · rw [patch_in _ _ le_rfl (by omega), Nat.sub_self, Finset.sum_range_zero, add_zero, Yb, betaSum]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ha' := Finset.mem_range.mp ha
      rw [patch_in _ _ (Nat.zero_le _) (by omega)]
      simp only [Nat.zero_add, Nat.sub_zero, Nat.mul_one, Nat.add_zero]
      rfl

include hc he in
/-- **The first loop.** -/
theorem loop1 (hmpk : HasR D.N D.K s0 "mpk" (envG S κ "P") (mpkF D msk.mpk))
    (hkey : HasR D.N D.K s0 "key" (envG S κ "KC") (keyF D (assemble p 0)))
    (hsafe : Safe (explutCircuit S) κ (.loop "i" "W" (.seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])]))
      (envG S κ))
    (s : Store) (hs : I1 S κ D msk p s0 0 s) :
    Good NF (I1 S κ D msk p s0 (2 ^ D.b))
      (Node.run (explutCircuit S) κ H (.loop "i" "W" (.seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])]))
        (envG S κ) s) := by
  obtain ⟨hNi, hb⟩ := hsafe
  have hn : (Size.var "W").eval κ (envG S κ) = 2 ^ D.b := he.W
  have := good_loop (explutCircuit S) κ H NF (i := "i") (n := "W")
    (b := .seq [n1, n2, nDot, .loop "k" "J2" (.seq [n3, n4, n5])]) (env := envG S κ) (s := s)
    (fun i s => I1 S κ D msk p s0 i s)
    (fun i hi s hs => outer_step S κ D he msk p H NF hc s0 hmpk hkey hNi (hn ▸ hi) (hb i hi) s hs) hs
  rwa [hn] at this

end Loop

end AdvancedCryptography.ExpLUT.Arch.KGC1
