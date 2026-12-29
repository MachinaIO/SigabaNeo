import PE.ExpLUT.RunDecEvalLut

/-!
# The evaluation loop of `dec`

`evalLoopSpec`: given the rounds (`RoundsSpec`), the loop `i < κ` over `evalBody` turns
`Acur = A₀`, `ccur = c₀` into `Acur = EvalPK(F)` and `ccur = EvalCT(F)`. Step `i` runs `evalPre`
(`eval_pre`: `Mul` by `C^in_i` and the table coefficients of step `i`), the rounds, the reset of
the accumulators and `lutLoop` (`eval_lut`), which is `evalPKAt`/`evalCTAt` at `i + 1`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

theorem eval_safeAll_append (impl : Implementation) (κ : ℕ) (env : String → ℕ) :
    ∀ l₁ l₂ : List Node, SafeAll impl κ (l₁ ++ l₂) env ↔ SafeAll impl κ l₁ env ∧ SafeAll impl κ l₂ env
  | [], l₂ => by simp [SafeAll]
  | n :: l₁, l₂ => by
    simp only [List.cons_append, SafeAll, eval_safeAll_append impl κ env l₁ l₂, and_assoc]

theorem eval_writes_evalBody :
    writes (.loop "i" .kappa evalBody) =
      writesAll evalPre ++ (writes roundsLoop ++ (writesAll evalReset ++ writes lutLoop)) := rfl

/-! ### Congruences of the store predicates -/

section Congr

variable {D : Dims} {κ : ℕ} {s s' : Store}

theorem eval_wordsAt_congr {mpk : MPKt D κ} {k : Keyt D} {ct : CTt D κ}
    (h1 : s'.lookup "mpk" = s.lookup "mpk") (h2 : s'.lookup "key" = s.lookup "key")
    (h3 : s'.lookup "ct" = s.lookup "ct") (hw : WordsAt D κ mpk k ct s) :
    WordsAt D κ mpk k ct s' :=
  ⟨fun p hp => (rv_congr h1 p).trans (hw.1 p hp), fun p hp => (rv_congr h2 p).trans (hw.2.1 p hp),
    fun p hp => (rv_congr h3 p).trans (hw.2.2 p hp)⟩

theorem eval_tabAt_congr {W : ℕ} {L : ℕ → ℕ → ℕ} (h1 : s'.lookup "tab" = s.lookup "tab")
    (h2 : s'.lookup "mode" = s.lookup "mode") (ht : TabAt κ W L s) : TabAt κ W L s' := by
  obtain ⟨ta, mo, h3, h4, h5, h6⟩ := ht
  exact ⟨ta, mo, h1.trans h3, h2.trans h4, h5, h6⟩

theorem eval_constAt_congr (h1 : s'.lookup "e10" = s.lookup "e10")
    (h2 : s'.lookup "e01" = s.lookup "e01") (h3 : s'.lookup "g1" = s.lookup "g1")
    (h4 : s'.lookup "zero" = s.lookup "zero") (hC : ConstAt D s) : ConstAt D s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hC
  refine ⟨(rv_congr h1 0).trans c1, (rv_congr h1 1).trans c2, (rv_congr h2 0).trans c3,
    (rv_congr h2 1).trans c4, fun c => (rv_congr h3 _).trans (c5 c),
    fun p hp => (rv_congr h4 p).trans (c6 p hp)⟩

end Congr

/-! ### The sizes -/

theorem eval_envOK (S κ : ℕ) : eval_EnvOK (dims S κ) κ (envG S κ) where
  N := envD_N S κ
  K := envD_K S κ
  C2 := by rw [env_C2, envD_K]; rfl
  M4 := by rw [env_M4, envD_K]; rfl
  G4 := by rw [env_G4, envD_K]; simp only [nC2]; ring
  AD := by rw [env_AD, envD_K]; simp only [nAD]; ring
  CD := by rw [env_CD, envD_K]; simp only [nCD]; ring
  oAin := by
    rw [env_oAin, env_oA0, env_oa, env_oH, env_BC, env_J2, env_M4, env_C2, envD_K, envD_mb, envD_b]
    simp only [oAin, oA0, oa, oH, nBC, nJ2, nM4, nC2]
  oa := by
    rw [env_oa, env_oH, env_BC, env_J2, env_M4, envD_K, envD_mb, envD_b]
    simp only [oa, oH, nBC, nJ2, nM4]
  ccb := by
    rw [env_ccb, env_cca, env_ch, env_BC, env_J2, env_C2, env_CD, envD_K, envD_mb, envD_b]
    simp only [ccb, cca, ch, nBC, nJ2, nC2, nCD]; ring
  cci := by
    rw [env_cci, env_ccb, env_cca, env_ch, env_BC, env_J2, env_C2, env_CD, envD_K, envD_mb, envD_b]
    simp only [cci, ccb, cca, ch, nBC, nJ2, nC2, nCD]; ring
  W := envD_W S κ
  b := envD_b S κ

/-! ### The reset of the accumulators -/

section Reset

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **`evalReset`**: `Acur = 0`, `ccur = 0`. -/
theorem eval_reset {D : Dims} {env : String → ℕ} (he : eval_EnvOK D κ env) {s : Store}
    (hsafe : SafeAll impl κ evalReset env) (hs : Fits impl κ env s)
    (hz : ∀ p < nM4 D, rv D.N D.K s "zero" p = 0) :
    Good NF (fun s' => Fits impl κ env s' ∧
        (∀ b, b ∉ writesAll evalReset → s'.lookup b = s.lookup b) ∧
        MatAt D s' "Acur" 0 0 ∧ ColAt D s' "ccur" 0 0)
      (Node.runAll impl κ H evalReset env s) := by
  simp only [evalReset, SafeAll] at hsafe
  obtain ⟨hr1, hr2, -⟩ := hsafe
  simp only [evalReset, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have i0 : Index.eval κ env { base := 0, terms := [] } = 0 * D.N := by
    simp [Index.eval]
  refine good_bind NF (copy_ring impl κ H NF hc hr1 hs
    (N := D.N) (K := D.K) (n := nM4 D) (os := 0) (od := 0)
    (by simp only [Size.eval, he.M4, he.N]) i0 i0) fun s4 ⟨hs4, hk4, hv4, _⟩ => ?_
  refine good_mono NF ?_ (copy_ring impl κ H NF hc hr2 hs4
    (N := D.N) (K := D.K) (n := nC2 D) (os := 0) (od := 0)
    (by simp only [Size.eval, he.C2, he.N]) i0 i0)
  rintro s5 ⟨hs5, hk5, hv5, -⟩
  refine ⟨hs5, fun b hb => ?_, fun a c => ?_, fun c => ?_⟩
  · simp only [evalReset, writesAll, writes, List.mem_cons, List.not_mem_nil, or_false,
      not_or, List.cons_append, List.nil_append] at hb
    rw [hk5 b hb.2, hk4 b hb.1]
  · rw [rv_congr (hk5 "Acur" (by decide)), hv4 _ (eval_mat_lt a c), Matrix.zero_apply]
    exact hz _ (by rw [Nat.zero_add]; exact eval_mat_lt a c)
  · rw [hv5 _ (colIdx_lt c), rv_congr (hk4 "zero" (by decide)), Pi.zero_apply]
    refine hz _ ?_
    have := colIdx_lt c
    rw [eval_nM4_eq, Nat.zero_add]; omega

end Reset

/-! ### One step of `evalPKAt`, `evalCTAt` -/

theorem eval_evalPKAt_succ {D : Dims} {κ : ℕ} (mpk : MPKt D κ) (F : BP (Pos κ)) (i : ℕ)
    (hi : i < κ) (hread : F.read i = ⟨i, hi⟩) :
    evalPKAt F (evalPub (helperMap D) mpk) (i + 1) =
      eval_lutA (F.coefs (setting D) i)
        (fun j => roundsPK (evalPub (helperMap D) mpk).aut
          (mulPK (setting D) (evalPKAt F (evalPub (helperMap D) mpk) i) (mpk.Ain ⟨i, hi⟩)) D.b j)
        (2 ^ D.b) := by
  rw [evalPKAt, hread]; rfl

theorem eval_evalCTAt_succ {D : Dims} {κ : ℕ} (mpk : MPKt D κ) (ct : CTt D κ) (F : BP (Pos κ))
    (i : ℕ) (hi : i < κ) (hread : F.read i = ⟨i, hi⟩) :
    evalCTAt F (evalPub (helperMap D) mpk) (evalData (helperMap D) mpk ct) (i + 1) =
      eval_lutC (F.coefs (setting D) i)
        (fun j => roundsCT (evalPub (helperMap D) mpk).aut
          (mulPK (setting D) (evalPKAt F (evalPub (helperMap D) mpk) i) (mpk.Ain ⟨i, hi⟩))
          (evalData (helperMap D) mpk ct).aut
          (mulCT (setting D) (evalPKAt F (evalPub (helperMap D) mpk) i)
            (cinMat (mpk.a ⟨i, hi⟩) (ct.cinBot ⟨i, hi⟩)) (ct.cin ⟨i, hi⟩)
            (evalCTAt F (evalPub (helperMap D) mpk) (evalData (helperMap D) mpk ct) i)) D.b j)
        (2 ^ D.b) := by
  rw [evalCTAt, hread]; rfl

/-! ### One evaluation step -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

set_option maxHeartbeats 1000000 in
include hc in
/-- **Step `i` of the evaluation loop.** -/
theorem eval_step (hR : RoundsSpec S κ) {mpk : MPKt (dims S κ) κ} {k : Keyt (dims S κ)}
    {ct : CTt (dims S κ) κ} {F : BP (Pos κ)} (hT : F.T = κ)
    (hread : ∀ i (h : i < κ), F.read i = ⟨i, h⟩) {s0 : Store}
    (hw : WordsAt (dims S κ) κ mpk k ct s0) (htab : TabAt κ (2 ^ (dims S κ).b) F.table s0)
    (hC : ConstAt (dims S κ) s0) {i : ℕ} (hi : i < κ)
    (hsafe : Safe (explutCircuit S) κ evalBody (bindVar (envG S κ) "i" i)) {s : Store}
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    (hk : ∀ b, b ∉ writes (.loop "i" .kappa evalBody) → s.lookup b = s0.lookup b)
    (hA : MatAt (dims S κ) s "Acur" 0 (evalPKAt F (evalPub (helperMap (dims S κ)) mpk) i))
    (hcv : ColAt (dims S κ) s "ccur" 0
      (evalCTAt F (evalPub (helperMap (dims S κ)) mpk) (evalData (helperMap (dims S κ)) mpk ct) i)) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ b, b ∉ writes (.loop "i" .kappa evalBody) → s'.lookup b = s0.lookup b) ∧
        MatAt (dims S κ) s' "Acur" 0 (evalPKAt F (evalPub (helperMap (dims S κ)) mpk) (i + 1)) ∧
        ColAt (dims S κ) s' "ccur" 0 (evalCTAt F (evalPub (helperMap (dims S κ)) mpk)
          (evalData (helperMap (dims S κ)) mpk ct) (i + 1)))
      (Node.run (explutCircuit S) κ H evalBody (bindVar (envG S κ) "i" i) s) := by
  have he := eval_envOK S κ
  have hei := eval_EnvOK_bindVar he "i" i (by decide)
  have hienv : bindVar (envG S κ) "i" i "i" = i := by simp [bindVar]
  have hfi := fits_bindVar (explutCircuit S) κ (env := envG S κ) i (noBufVar_i S)
  -- the safety of the parts
  have hsafe' : SafeAll (explutCircuit S) κ (evalPre ++ roundsLoop :: evalReset ++ [lutLoop])
      (bindVar (envG S κ) "i" i) := hsafe
  rw [eval_safeAll_append, eval_safeAll_append] at hsafe'
  obtain ⟨⟨hpre, -, hreset⟩, hlut, -⟩ := hsafe'
  -- the frame
  have hw1 := eval_wordsAt_congr (hk "mpk" (by decide)) (hk "key" (by decide))
    (hk "ct" (by decide)) hw
  have htab1 := eval_tabAt_congr (hk "tab" (by decide)) (hk "mode" (by decide)) htab
  have hC1 := eval_constAt_congr (hk "e10" (by decide)) (hk "e01" (by decide))
    (hk "g1" (by decide)) (hk "zero" (by decide)) hC
  have hnot : ∀ b, b ∉ writes (.loop "i" .kappa evalBody) →
      b ∉ writesAll evalPre ∧ b ∉ writes roundsLoop ∧ b ∉ writesAll evalReset ∧ b ∉ writes lutLoop := by
    intro b hb
    rw [eval_writes_evalBody] at hb
    simp only [List.mem_append, not_or] at hb
    exact hb
  simp only [evalBody, Node.run_seq, Node.runAll_append, Node.runAll_cons, Node.runAll_nil,
    bind_assoc, LawfulFailure.pure_eq, bind_pure]
  -- `evalPre`
  refine good_bind NF (eval_pre (explutCircuit S) κ H NF hc hei hienv hi hpre ((hfi s).mpr hs) hw1
    hA hcv) fun s2 ⟨hs2, hk2, hAr2, hcr2, hcoef2⟩ => ?_
  -- the rounds
  have hw2 := eval_wordsAt_congr (hk2 "mpk" (by decide)) (hk2 "key" (by decide))
    (hk2 "ct" (by decide)) hw1
  refine good_bind NF (hR H NF hc i hi mpk k ct s2 _ _ ((hfi s2).mp hs2) hw2 hAr2 hcr2)
    fun s3 ⟨hs3, hk3, hrd3⟩ => ?_
  -- the reset
  refine good_bind NF (eval_reset (explutCircuit S) κ H NF hc hei hreset ((hfi s3).mpr hs3)
    (fun p hp => by
      rw [rv_congr (hk3 "zero" (by decide)), rv_congr (hk2 "zero" (by decide))]
      exact hC1.2.2.2.2.2 p hp)) fun s5 ⟨hs5, hk5, hA5, hc5⟩ => ?_
  -- the table
  have hcoef5 : ∀ j < 2 ^ (dims S κ).b, rv (dims S κ).N (dims S κ).K s5 "coef" j =
      F.coefs (setting (dims S κ)) i j := by
    intro j hj
    obtain ⟨ta, mo, hta, hmo, hL, hM⟩ := htab1
    rw [rv_congr (hk5 "coef" (by decide)), rv_congr (hk3 "coef" (by decide)), hcoef2 j hj, coefs_eq, hT, hta, hmo, Option.getD_some,
      Option.getD_some, hM i hi]
    by_cases h : i + 1 < κ
    · simp only [h, ↓reduceIte]
      exact eval_lutc_congr (fun u hu => by rw [hL i hi u hu]) j
    · simp only [h, ↓reduceIte, one_ne_zero]
      exact eval_lutc_congr (fun u hu => by rw [hL i hi u hu]) j
  have hC5 := eval_constAt_congr (hk5 "e10" (by decide)) (hk5 "e01" (by decide))
    (hk5 "g1" (by decide)) (hk5 "zero" (by decide))
    (eval_constAt_congr (hk3 "e10" (by decide)) (hk3 "e01" (by decide))
      (hk3 "g1" (by decide)) (hk3 "zero" (by decide))
      (eval_constAt_congr (hk2 "e10" (by decide)) (hk2 "e01" (by decide))
        (hk2 "g1" (by decide)) (hk2 "zero" (by decide)) hC1))
  -- `lutLoop`
  refine good_mono NF ?_ (eval_lut (explutCircuit S) κ H NF hc hei hlut hs5 hcoef5 hC5.1 hC5.2.1
    hC5.2.2.1 hC5.2.2.2.1
    (fun j hj a c => (rv_congr (hk5 "Ar" (by decide)) _).trans ((hrd3 j hj).1 a c))
    (fun j hj c => (rv_congr (hk5 "cr" (by decide)) _).trans ((hrd3 j hj).2 c)) hA5 hc5)
  rintro s6 ⟨hs6, hk6, hA6, hc6⟩
  refine ⟨(hfi s6).mp hs6, fun b hb => ?_, ?_, ?_⟩
  · obtain ⟨b1, b2, b3, b4⟩ := hnot b hb
    rw [hk6 b b4, hk5 b b3, hk3 b b2, hk2 b b1, hk b hb]
  · rw [eval_evalPKAt_succ mpk F i hi (hread i hi)]; exact hA6
  · rw [eval_evalCTAt_succ mpk ct F i hi (hread i hi)]; exact hc6

end Run

/-! ### The loop -/

/-- **The evaluation loop** (`EvalLoopSpec`), given the rounds. -/
theorem evalLoopSpec (S κ : ℕ) (hR : RoundsSpec S κ) : EvalLoopSpec S κ := by
  intro m _ _ _ _ H NF hc mpk k ct F hT hread s hs hw htab hC hA0 hc0
  have hsafe := safe_decMid S κ
  rw [decMid_eq, eval_safeAll_append] at hsafe
  obtain ⟨-, ⟨hnb, hbody⟩, -⟩ := hsafe
  rw [Node.run_loop, show Size.eval κ (envG S κ) Size.kappa = κ from rfl]
  refine good_mono NF ?_ (eval_good_range NF (fun i s' =>
      Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ b, b ∉ writes (.loop "i" .kappa evalBody) → s'.lookup b = s.lookup b) ∧
      MatAt (dims S κ) s' "Acur" 0 (evalPKAt F (evalPub (helperMap (dims S κ)) mpk) i) ∧
      ColAt (dims S κ) s' "ccur" 0 (evalCTAt F (evalPub (helperMap (dims S κ)) mpk)
        (evalData (helperMap (dims S κ)) mpk ct) i)) _ κ
    (fun i hi s1 ⟨hs1, hk1, hA1, hc1⟩ => eval_step S κ H NF hc hR hT hread hw htab hC hi
      (hbody i hi) hs1 hk1 hA1 hc1) s ⟨hs, fun _ _ => rfl, hA0, hc0⟩)
  rintro s' ⟨hs', hk', hA', hc'⟩
  refine ⟨hs', hk', ?_, ?_⟩
  · show MatAt (dims S κ) s' "Acur" 0 (evalPKAt F (evalPub (helperMap (dims S κ)) mpk) F.T)
    rw [hT]; exact hA'
  · show ColAt (dims S κ) s' "ccur" 0 (evalCTAt F (evalPub (helperMap (dims S κ)) mpk)
      (evalData (helperMap (dims S κ)) mpk ct) F.T)
    rw [hT]; exact hc'

end AdvancedCryptography.ExpLUT.Arch
