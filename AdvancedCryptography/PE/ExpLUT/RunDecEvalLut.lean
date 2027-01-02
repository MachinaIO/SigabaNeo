import PE.ExpLUT.RunDecEvalPre

noncomputable section

/-!
# The table accumulation of an evaluation step

`eval_lut`: from `Acur = 0`, `ccur = 0`, the blocks `B j` of `Ar`, `c j` of `cr` and the
coefficients `coef j`, `lutLoop` ends with `Acur = Σ_{j<W} SMul_{coef j}(B j)` and
`ccur = Σ_{j<W} SMul_{coef j}(c j)`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

/-- The body of `lutLoop`. -/
def eval_lutBody : Node :=
        .seq [
          .seq [
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e10", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := 0, terms := [] } }],
            .call ⟨ScaleG, ScaleG.tm⟩ [1, "N", "K"] [{ buf := "coef", idx := { base := (.mul "j" "N"), terms := [] } }, { buf := "e01", idx := { base := 0, terms := [] } }] [{ buf := "aG", idx := { base := (.mul "C2" "N"), terms := [] } }],
            .call ⟨GInvT, GInvT.tm⟩ ["C2", "N", "K"] [{ buf := "aG", idx := { base := 0, terms := [] } }] [{ buf := "VG", idx := { base := 0, terms := [] } }],
            .call ⟨MatMulT, MatMulT.tm⟩ [2, "C2", "C2", "N", "K"] [{ buf := "Ar", idx := { base := (.mul (.mul "j" "M4") "N"), terms := [] } }, { buf := "VG", idx := { base := 0, terms := [] } }] [{ buf := "tA", idx := { base := 0, terms := [] } }],
            .call ⟨RAdd, RAdd.tm⟩ ["M4", "N", "K"] [{ buf := "Acur", idx := { base := 0, terms := [] } }, { buf := "tA", idx := { base := 0, terms := [] } }] [{ buf := "Acur", idx := { base := 0, terms := [] } }]],
          .seq [
            .call ⟨MatMulT, MatMulT.tm⟩ ["C2", "C2", 1, "N", "K"] [{ buf := "VG", idx := { base := 0, terms := [] } }, { buf := "cr", idx := { base := (.mul (.mul "j" "C2") "N"), terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
            .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ccur", idx := { base := 0, terms := [] } }, { buf := "x1", idx := { base := 0, terms := [] } }] [{ buf := "ccur", idx := { base := 0, terms := [] } }]]]

theorem eval_lutLoop_eq : lutLoop = .loop "j" "W" eval_lutBody := rfl

theorem eval_writes_lutLoop :
    writes lutLoop = ["aG", "aG", "VG", "tA", "Acur", "x1", "ccur"] := rfl

variable {D : Dims}

/-- `SMul_α` on a public matrix, typed over `Col D.K`. -/
noncomputable def eval_smulPK (α : Rg D) (B : Matrix (Fin 2) (Col D.K) (Rg D)) :
    Matrix (Fin 2) (Col D.K) (Rg D) :=
  smulPK (setting D) α B

/-- `SMul_α` on an encoding, typed over `Col D.K`. -/
noncomputable def eval_smulCT (α : Rg D) (c : Col D.K → Rg D) : Col D.K → Rg D :=
  smulCT (setting D) α c

variable (D) in
/-- The gadget matrix, typed over `Col D.K`. -/
noncomputable def eval_G : Matrix (Fin 2) (Col D.K) (Rg D) := (setting D).G

/-- The partial sums `Σ_{j<n} SMul_{coef j}(B j)`. -/
noncomputable def eval_lutA (coef : ℕ → Rg D) (B : ℕ → Matrix (Fin 2) (Col D.K) (Rg D)) (n : ℕ) :
    Matrix (Fin 2) (Col D.K) (Rg D) :=
  ∑ j ∈ Finset.range n, eval_smulPK (coef j) (B j)

/-- The partial sums `Σ_{j<n} SMul_{coef j}(c j)`. -/
noncomputable def eval_lutC (coef : ℕ → Rg D) (c : ℕ → Col D.K → Rg D) (n : ℕ) : Col D.K → Rg D :=
  ∑ j ∈ Finset.range n, eval_smulCT (coef j) (c j)

theorem eval_lutA_succ (coef : ℕ → Rg D) (B : ℕ → Matrix (Fin 2) (Col D.K) (Rg D)) (n : ℕ) :
    eval_lutA coef B (n + 1) = eval_lutA coef B n + eval_smulPK (coef n) (B n) :=
  Finset.sum_range_succ _ _

theorem eval_lutC_succ (coef : ℕ → Rg D) (c : ℕ → Col D.K → Rg D) (n : ℕ) :
    eval_lutC coef c (n + 1) = eval_lutC coef c n + eval_smulCT (coef n) (c n) :=
  Finset.sum_range_succ _ _

theorem eval_lutA_zero (coef : ℕ → Rg D) (B : ℕ → Matrix (Fin 2) (Col D.K) (Rg D)) :
    eval_lutA coef B 0 = 0 := Finset.sum_range_zero _

theorem eval_lutC_zero (coef : ℕ → Rg D) (c : ℕ → Col D.K → Rg D) :
    eval_lutC coef c 0 = 0 := Finset.sum_range_zero _

/-- The entries of `α G` built from `α e₁₀ G` and `α e₀₁ G`. -/
theorem eval_aG_entry (α e : Rg D) (a : Fin 2) (c : Col D.K)
    (he : e = if (a : ℕ) = (c.1 : ℕ) then 1 else 0) :
    α * e * gad D.N D.K (c.2 : ℕ) = (α • eval_G D) a c := by
  rw [Matrix.smul_apply, eval_G, G_eq, smul_eq_mul, he]
  rcases eval_fin2 a with rfl | rfl <;> rcases eval_fin2 c.1 with h | h <;> simp [h]

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

set_option maxHeartbeats 1000000 in
include hc in
/-- **One step `j` of `lutLoop`.** -/
theorem eval_lut_step {env : String → ℕ} (he : eval_EnvOK D κ env) {j : ℕ} (hjenv : env "j" = j)
    {s : Store} (hsafe : Safe impl κ eval_lutBody env) (hs : Fits impl κ env s) {α : Rg D}
    (hcoef : rv D.N D.K s "coef" j = α) (h10 : rv D.N D.K s "e10" 0 = 1)
    (h10' : rv D.N D.K s "e10" 1 = 0) (h01 : rv D.N D.K s "e01" 0 = 0)
    (h01' : rv D.N D.K s "e01" 1 = 1) {B : Matrix (Fin 2) (Col D.K) (Rg D)} {cB : Col D.K → Rg D}
    (hB : MatAt D s "Ar" (j * M4 D) B) (hcB : ColAt D s "cr" (j * C2 D) cB)
    {Acc : Matrix (Fin 2) (Col D.K) (Rg D)} {cc : Col D.K → Rg D}
    (hA : MatAt D s "Acur" 0 Acc) (hcc : ColAt D s "ccur" 0 cc) :
    Good NF (fun s' => Fits impl κ env s' ∧
        (∀ b, b ∉ writes lutLoop → s'.lookup b = s.lookup b) ∧
        MatAt D s' "Acur" 0 (Acc + eval_smulPK α B) ∧
        ColAt D s' "ccur" 0 (cc + eval_smulCT α cB))
      (Node.run impl κ H eval_lutBody env s) := by
  obtain ⟨hN, hK, hC2, hM4, -, -, -, -, -, -, -, -, -⟩ := he
  have hK0 := D.K_pos
  obtain ⟨⟨h1, h2, h3, h4, h5, -⟩, ⟨h6, h7, -⟩, -⟩ := hsafe
  simp only [eval_lutBody, Node.run_seq, Node.runAll_cons, Node.runAll_nil,
    LawfulFailure.pure_eq, bind_pure, bind_assoc]
  have i0 : Index.eval κ env { base := 0, terms := [] } = 0 * D.N := by
    simp [Index.eval]
  -- `aG = α e₁₀ G`
  refine good_bind NF (scaleG_ring impl κ H NF hc hK0 h1 hs (mm := 1) (ox := j) (oy := 0) (oz := 0)
    (by simp only [List.map_cons, List.map_nil, Size.eval, size_eval_lit, hN, hK])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hjenv, hN])
    i0 i0) fun s1 ⟨hs1, hk1, hv1, _⟩ => ?_
  -- `aG += α e₀₁ G` (second row)
  refine good_bind NF (scaleG_ring impl κ H NF hc hK0 h2 hs1 (mm := 1) (ox := j) (oy := 0)
    (oz := C2 D)
    (by simp only [List.map_cons, List.map_nil, Size.eval, size_eval_lit, hN, hK])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hjenv, hN])
    i0 (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hC2, hN]))
    fun s2 ⟨hs2, hk2, hv2, hp2⟩ => ?_
  have hcoef1 : rv D.N D.K s1 "coef" j = α := by rw [rv_congr (hk1 "coef" (by decide)), hcoef]
  have haG : MatAt D s2 "aG" 0 (α • eval_G D) := by
    intro a c
    have hc' : colIdx c < C2 D := colIdx_lt c
    have hq0 : colIdx c / (2 * D.K) = 0 := Nat.div_eq_of_lt hc'
    have hq1 : colIdx c % (2 * D.K) = colIdx c := Nat.mod_eq_of_lt hc'
    have hq2 : colIdx c % D.K = c.2 := colIdx_mod c
    have hq3 : colIdx c / D.K = c.1 := colIdx_div c
    rcases eval_fin2 a with rfl | rfl
    · rw [show (0 : ℕ) + (((0 : Fin 2) : ℕ) * C2 D + colIdx c) = colIdx c by simp,
        hp2 _ (Or.inl (by omega))]
      have hv := hv1 (colIdx c) (by simp only [C2] at hc'; omega)
      rw [Nat.zero_add] at hv
      rw [hv]
      beta_reduce
      rw [hq0, hq1, hq2, hq3, Nat.add_zero, rv_congr (hk1 "coef" (by decide)).symm, hcoef1]
      refine eval_aG_entry α _ 0 c ?_
      rcases eval_fin2 c.1 with h | h <;> rw [h]
      · simpa using h10
      · simpa using h10'
    · rw [show (0 : ℕ) + (((1 : Fin 2) : ℕ) * C2 D + colIdx c) = C2 D + colIdx c by simp,
        hv2 _ (by simp only [C2] at hc'; omega)]
      beta_reduce
      rw [hq0, hq1, hq2, hq3, Nat.add_zero, hcoef1, rv_congr (hk1 "e01" (by decide))]
      refine eval_aG_entry α _ 1 c ?_
      rcases eval_fin2 c.1 with h | h <;> rw [h]
      · simpa using h01
      · simpa using h01'
  -- `VG = G⁻¹(α G)`
  refine good_bind NF (eval_gInvT impl κ H NF hc (D := D) (A := α • eval_G D) h3 hs2
    (by simp only [List.map_cons, List.map_nil, Size.eval, hC2, hN, hK]) i0 i0 haG)
    fun s3 ⟨hs3, hk3, hVG3, _⟩ => ?_
  -- `tA = Ar_j · VG`
  refine good_bind NF (matMulT_ring impl κ H NF hc hK0 h4 hs3
    (mm := 2) (n := C2 D) (p := C2 D) (ox := j * M4 D) (oy := 0) (oz := 0)
    (by simp only [List.map_cons, List.map_nil, Size.eval, size_eval_lit, hC2, hN, hK])
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hjenv, hM4,
      hN]) i0 i0)
    fun s4 ⟨hs4, hk4, hv4, _⟩ => ?_
  have hVG : ∀ ri x, rv D.N D.K s3 "VG" (colIdx ri * C2 D + colIdx x) =
      (setting D).ginv (α • eval_G D) x ri := by
    intro ri x
    have h := hVG3 ri x
    rwa [Nat.zero_add] at h
  have htA : MatAt D s4 "tA" 0 (eval_smulPK α B) := by
    intro a col
    rw [hv4 _ (by have := matEntry_lt a col; rw [eval_nM4_eq] at this; exact this)]
    beta_reduce
    rw [colOffset_div, colOffset_mod]
    simp only [Nat.zero_add]
    rw [eval_sum_col]
    refine Eq.trans ?_ (Matrix.mul_apply (M := B) (N := (setting D).ginv (α • eval_G D))).symm
    refine Finset.sum_congr rfl fun x _ => ?_
    have hb : rv D.N D.K s3 "Ar" (j * M4 D + (↑a * C2 D + colIdx x)) = B a x := by
      rw [rv_congr (hk3 "Ar" (by decide)), rv_congr (hk2 "Ar" (by decide)),
        rv_congr (hk1 "Ar" (by decide))]
      exact hB a x
    exact congrArg₂ (· * ·) hb (hVG col x)
  -- `Acur += tA`
  refine good_bind NF (radd_ring impl κ H NF hc hK0 h5 hs4 (n := M4 D) (ox := 0) (oy := 0) (oz := 0)
    (by simp only [List.map_cons, List.map_nil, Size.eval, hM4, hN, hK]) i0 i0 i0)
    fun s5 ⟨hs5, hk5, hv5, _⟩ => ?_
  have hA5 : MatAt D s5 "Acur" 0 (Acc + eval_smulPK α B) := by
    intro a c
    rw [hv5 _ (matEntry_lt a c)]
    beta_reduce
    have e1 : rv D.N D.K s4 "Acur" (0 + (↑a * C2 D + colIdx c)) = Acc a c := by
      rw [rv_congr (hk4 "Acur" (by decide)), rv_congr (hk3 "Acur" (by decide)),
        rv_congr (hk2 "Acur" (by decide)), rv_congr (hk1 "Acur" (by decide))]
      exact hA a c
    have e2 : rv D.N D.K s4 "tA" (0 + (↑a * C2 D + colIdx c)) =
        eval_smulPK α B a c := by
      exact htA a c
    exact congrArg₂ (· + ·) e1 e2
  -- `x1 = VG · cr_j`
  refine good_bind NF (matMulT_ring impl κ H NF hc hK0 h6 hs5
    (mm := C2 D) (n := C2 D) (p := 1) (ox := 0) (oy := j * C2 D) (oz := 0)
    (by simp only [List.map_cons, List.map_nil, Size.eval, size_eval_lit, hC2, hN, hK]) i0
    (by simp only [Index.eval, Size.eval, List.map_nil, List.sum_nil, Nat.add_zero, hjenv, hC2,
      hN]) i0)
    fun s6 ⟨hs6, hk6, hv6, _⟩ => ?_
  have hx1 : ∀ col : Col D.K, rv D.N D.K s6 "x1" (colIdx col) = eval_smulCT α cB col := by
    intro col
    rw [show colIdx col = 0 + colIdx col by simp, hv6 _ (by have : colIdx col < C2 D := colIdx_lt col; omega)]
    beta_reduce
    simp only [Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    rw [eval_sum_col]
    refine Finset.sum_congr rfl fun x _ => ?_
    have e1 : rv D.N D.K s5 "VG" (colIdx col * C2 D + colIdx x) =
        (setting D).ginv (α • eval_G D) x col := by
      rw [rv_congr (hk5 "VG" (by decide)), rv_congr (hk4 "VG" (by decide))]
      exact hVG col x
    have e2 : rv D.N D.K s5 "cr" (j * C2 D + colIdx x) = cB x := by
      rw [rv_congr (hk5 "cr" (by decide)), rv_congr (hk4 "cr" (by decide)),
        rv_congr (hk3 "cr" (by decide)), rv_congr (hk2 "cr" (by decide)),
        rv_congr (hk1 "cr" (by decide))]
      exact hcB x
    rw [mul_comm]
    exact congrArg₂ (· * ·) e2 e1
  -- `ccur += x1`
  refine good_mono NF ?_ (radd_ring impl κ H NF hc hK0 h7 hs6 (n := C2 D) (ox := 0) (oy := 0)
    (oz := 0) (by simp only [List.map_cons, List.map_nil, Size.eval, hC2, hN, hK]) i0 i0 i0)
  rintro s7 ⟨hs7, hk7, hv7, -⟩
  refine ⟨hs7, fun b hb => ?_, fun a c => ?_, fun c => ?_⟩
  · rw [eval_writes_lutLoop] at hb
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    obtain ⟨b1, -, b3, b4, b5, b6, b7⟩ := hb
    rw [hk7 _ b7, hk6 _ b6, hk5 _ b5, hk4 _ b4, hk3 _ b3, hk2 _ b1, hk1 _ b1]
  · rw [rv_congr (hk7 "Acur" (by decide)), rv_congr (hk6 "Acur" (by decide))]
    exact hA5 a c
  · rw [hv7 _ (colIdx_lt c)]
    beta_reduce
    have e1 : rv D.N D.K s6 "ccur" (0 + colIdx c) = cc c := by
      rw [rv_congr (hk6 "ccur" (by decide)), rv_congr (hk5 "ccur" (by decide)),
        rv_congr (hk4 "ccur" (by decide)), rv_congr (hk3 "ccur" (by decide)),
        rv_congr (hk2 "ccur" (by decide)), rv_congr (hk1 "ccur" (by decide))]
      exact hcc c
    have e2 : rv D.N D.K s6 "x1" (0 + colIdx c) = eval_smulCT α cB c := by
      rw [Nat.zero_add]; exact hx1 c
    exact congrArg₂ (· + ·) e1 e2

include hc in
/-- **`lutLoop`.** -/
theorem eval_lut {env : String → ℕ} (he : eval_EnvOK D κ env) {s : Store}
    (hsafe : Safe impl κ lutLoop env) (hs : Fits impl κ env s) {coef : ℕ → Rg D}
    (hcoef : ∀ j < 2 ^ D.b, rv D.N D.K s "coef" j = coef j) (h10 : rv D.N D.K s "e10" 0 = 1)
    (h10' : rv D.N D.K s "e10" 1 = 0) (h01 : rv D.N D.K s "e01" 0 = 0)
    (h01' : rv D.N D.K s "e01" 1 = 1) {B : ℕ → Matrix (Fin 2) (Col D.K) (Rg D)}
    {cB : ℕ → Col D.K → Rg D}
    (hB : ∀ j < 2 ^ D.b, MatAt D s "Ar" (j * M4 D) (B j))
    (hcB : ∀ j < 2 ^ D.b, ColAt D s "cr" (j * C2 D) (cB j))
    (hA : MatAt D s "Acur" 0 0) (hcc : ColAt D s "ccur" 0 0) :
    Good NF (fun s' => Fits impl κ env s' ∧
        (∀ b, b ∉ writes lutLoop → s'.lookup b = s.lookup b) ∧
        MatAt D s' "Acur" 0 (eval_lutA coef B (2 ^ D.b)) ∧
        ColAt D s' "ccur" 0 (eval_lutC coef cB (2 ^ D.b)))
      (Node.run impl κ H lutLoop env s) := by
  rw [eval_lutLoop_eq] at hsafe ⊢
  obtain ⟨hnb, hb⟩ := hsafe
  rw [Node.run_loop, show Size.eval κ env (Size.var "W") = 2 ^ D.b from he.W]
  refine good_range NF (fun k s' => Fits impl κ env s' ∧
      (∀ b, b ∉ writes lutLoop → s'.lookup b = s.lookup b) ∧
      MatAt D s' "Acur" 0 (eval_lutA coef B k) ∧ ColAt D s' "ccur" 0 (eval_lutC coef cB k)) _ _
    s ⟨hs, fun _ _ => rfl, by rw [eval_lutA_zero]; exact hA, by rw [eval_lutC_zero]; exact hcc⟩
    (fun k hk s1 ⟨hs1, hk1, hA1, hc1⟩ => ?_)
  have hkW : k < Size.eval κ env (Size.var "W") := by
    rw [show Size.eval κ env (Size.var "W") = 2 ^ D.b from he.W]; exact hk
  have he' := eval_EnvOK_bindVar he "j" k (by decide)
  have hr : ∀ b, b ∉ writes lutLoop → rv D.N D.K s1 b = rv D.N D.K s b := fun b h =>
    funext fun r => rv_congr (hk1 b h) r
  have step := eval_lut_step impl κ H NF hc he' (j := k) (by simp [bindVar]) (hb k hkW)
    ((fits_bindVar impl κ k hnb s1).mpr hs1) (α := coef k) (B := B k) (cB := cB k)
    (by rw [hr "coef" (by decide)]; exact hcoef k hk)
    (by rw [hr "e10" (by decide)]; exact h10) (by rw [hr "e10" (by decide)]; exact h10')
    (by rw [hr "e01" (by decide)]; exact h01) (by rw [hr "e01" (by decide)]; exact h01')
    (fun a c => by rw [hr "Ar" (by decide)]; exact hB k hk a c)
    (fun c => by rw [hr "cr" (by decide)]; exact hcB k hk c) hA1 hc1
  refine good_mono NF ?_ step
  rintro s2 ⟨hs2, hk2, hA2, hc2⟩
  refine ⟨(fits_bindVar impl κ k hnb s2).mp hs2, fun b h => (hk2 b h).trans (hk1 b h), ?_, ?_⟩
  · rw [eval_lutA_succ]; exact hA2
  · rw [eval_lutC_succ]; exact hc2

end Run

end AdvancedCryptography.ExpLUT.Arch
