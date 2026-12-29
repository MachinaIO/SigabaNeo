import PE.ExpLUT.RunEncBody

noncomputable section

/-!
# Running `enc`: the first loop (the helpers)
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

/-- Half a round of the first loop: the helper `h_{2t + neg}`, with the two-row public
product computed by the schoolbook columns into `big`. -/
def halfL1 (nz bm bc : Size) : List Node := [
  .call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", (.pow2 "t"), nz] [{ buf := "sv", idx := { base := 0, terms := [] } }] [{ buf := "sw", idx := { base := 0, terms := [] } }],
  .copy { buf := "sw", idx := { base := "N", terms := [] } } { buf := "one", idx := { base := 0, terms := [] } } "N",
  Doubling.copySeed .sw,
  Doubling.expand,
  Schoolbook.columns true "C2" .sv .big
    ⟨.mul bm "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩
    ⟨.mul (.add bm "C2") "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩,
  .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "big", idx := { base := 0, terms := [] } }, { buf := "g2", idx := { base := 0, terms := [] } }] [{ buf := "x1", idx := { base := 0, terms := [] } }],
  .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "x1", idx := { base := 0, terms := [] } }, { buf := "ct", idx := { base := bc, terms := [("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "ct", idx := { base := bc, terms := [("t", (.mul (.mul 2 "C2") "N"))] } }]]

theorem encL1_eq : encL1 = halfL1 0 "oH" (.mul "ch" "N") ++
    halfL1 1 (.add "oH" "M4") (.mul (.add "ch" "C2") "N") := rfl

theorem idx0L1 (env : String → ℕ) (D : Dims) :
    ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

set_option maxHeartbeats 1600000 in
include hH0 in
/-- **Half a round** of the first loop. -/
theorem ex_halfL1 {k : ℕ} (hk : k < (dims S κ).b) {neg : ℕ} (hneg : neg < 2) {nz bm bc : Size}
    (hnz : nz.eval κ (bindVar (envG S κ) "t" k) = neg)
    (hbm : ∀ e : String → ℕ, e "oH" = oH (dims S κ) → e "M4" = M4 (dims S κ) →
      bm.eval κ e = oH (dims S κ) + neg * M4 (dims S κ))
    (hbc : bc.eval κ (bindVar (envG S κ) "t" k) = (ch (dims S κ) + neg * C2 (dims S κ)) * (dims S κ).N)
    {s0 s : Store} {mp : ℕ → Rg (dims S κ)} {sx : Rg (dims S κ)} {ct : ℕ → Rg (dims S κ)}
    (hshort : cnorm sx ≤ 16)
    (hinv : Inv (dims S κ) κ s0 s mp sx ct) {ns : List Node} {Q : Store → Prop}
    (hcont : ∀ s', Inv (dims S κ) κ s0 s' mp sx (helperRow (dims S κ) mp sx k neg ct) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns (bindVar (envG S κ) "t" k) s' : m Store) =
        pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (halfL1 nz bm bc ++ ns) (bindVar (envG S κ) "t" k) s :
      m Store) = pure s'' ∧ Q s'' := by
  obtain ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩ := hinv
  have hK : bindVar (envG S κ) "t" k "K" = (dims S κ).K := by rw [bv_ne _ _ (by decide)]; exact envE_K S κ
  have hN : bindVar (envG S κ) "t" k "N" = (dims S κ).N := by rw [bv_ne _ _ (by decide)]; exact envE_N S κ
  have hW : bindVar (envG S κ) "t" k "W" = 2 ^ (dims S κ).b := by rw [bv_ne _ _ (by decide)]; exact envE_W S κ
  have hC2 : bindVar (envG S κ) "t" k "C2" = C2 (dims S κ) := by
    rw [bv_ne _ _ (by decide)]; exact envE_C2 S κ
  have ht : bindVar (envG S κ) "t" k "t" = k := bv_t _ _
  -- bounds
  have hkk : 2 * k + neg + 1 ≤ J2 (dims S κ) := by simp only [J2]; omega
  have hbM : (2 * k + neg) * M4 (dims S κ) + M4 (dims S κ) ≤ J2 (dims S κ) * M4 (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hkk
  have hbC : (2 * k + neg) * C2 (dims S κ) + C2 (dims S κ) ≤ J2 (dims S κ) * C2 (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hkk
  have hmpk : oH (dims S κ) + (2 * k + neg) * M4 (dims S κ) + 2 * C2 (dims S κ) ≤ RB.len (dims S κ) κ .mpk := by
    have : 2 * C2 (dims S κ) = M4 (dims S κ) := by simp only [C2, M4]; ring
    rw [this]
    simp only [RB.len, P, od, oAaut, oAin, oA0, oa]
    generalize (2 * k + neg) * M4 (dims S κ) = X at hbM ⊢
    omega
  have hctb : ch (dims S κ) + (2 * k + neg) * C2 (dims S κ) + C2 (dims S κ) ≤ RB.len (dims S κ) κ .ct := by
    simp only [RB.len, Cc, ccm, cc0, cci, ccb, cca]
    generalize (2 * k + neg) * C2 (dims S κ) = X at hbC ⊢
    omega
  have hiC : ({ base := bc, terms := [("t", (.mul (.mul 2 "C2") "N"))] } : Index).eval κ
      (bindVar (envG S κ) "t" k) = (ch (dims S κ) + (2 * k + neg) * C2 (dims S κ)) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval,
      hbc, hC2, hN, ht]
    ring
  have hiN : ({ base := "N", terms := [] } : Index).eval κ (bindVar (envG S κ) "t" k) = 1 * (dims S κ).N := by
    simp [Index.eval, Size.eval, hN]
  -- The two row indices of the columns, in any environment that agrees on the sizes.
  have hI1 : ∀ (c : ℕ) (e : String → ℕ), e "N" = (dims S κ).N → e "t" = k →
      e "M4" = M4 (dims S κ) → e "oH" = oH (dims S κ) → e "col" = c →
      (⟨.mul bm "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩ : Index).eval κ e =
        (oH (dims S κ) + (2 * k + neg) * M4 (dims S κ) + c) * (dims S κ).N := by
    intro c e h1 h2 h3 h4 h5
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval,
      h1, h2, h3, h5, hbm e h4 h3]
    ring
  have hI2 : ∀ (c : ℕ) (e : String → ℕ), e "N" = (dims S κ).N → e "t" = k →
      e "M4" = M4 (dims S κ) → e "oH" = oH (dims S κ) → e "C2" = C2 (dims S κ) → e "col" = c →
      (⟨.mul (.add bm "C2") "N", [("t", .mul (.mul 2 "M4") "N"), ("col", "N")]⟩ : Index).eval κ e =
        (oH (dims S κ) + (2 * k + neg) * M4 (dims S κ) + (C2 (dims S κ) + c)) * (dims S κ).N := by
    intro c e h1 h2 h3 h4 h5 h6
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval,
      h1, h2, h3, h5, h6, hbm e h4 h3]
    ring
  let e := expOf (2 ^ (dims S κ).b) (2 ^ k) neg
  let sw := swF (dims S κ) sx e
  simp only [halfL1, List.cons_append, List.nil_append]
  -- Aut
  refine ex_out (out_Aut (n := 1) (W := 2 ^ (dims S κ).b) (j := 2 ^ k) (neg := neg) (b0 := .sv) (bo := .sw)
    (o0 := 0) (oo := 0) hH0 (svF (dims S κ) sx) hrep
    (by simp [pvOf, Size.eval, hN, hK, hW, ht, hnz]) hK (idx0L1 κ _ _) (by elay) (idx0L1 κ _ _)
    (by elay) (fun r _ => by rw [hsv, Nat.zero_add])) fun s1 hrep1 hlk1 => ?_
  -- copy
  refine ex_out (out_copy (n := 1) (b0 := .one) (bo := .sw) (o0 := 0) (oo := 1) (oneF (dims S κ)) hrep1
    (by simp [Size.eval, hN]) hK (idx0L1 κ _ _) (by elay) hiN (by elay)
    (fun r _ => by simp [hone])) fun s2 hrep2 hlk2 => ?_
  -- Expand sw into g2; x1 is scratch afterwards.
  apply Doubling.cons
  refine Schoolbook.ex_columns (Doubling.run_one (b := .sw) hH0 sw hrep2 hN hK
    (by simp [RB.len]) (fun r hr => by
      interval_cases r <;> simp [upd, sw, swF, svF, oneF, e])) fun _ s3 hrep3 hlk3 => ?_
  -- The schoolbook columns write big and use only x1 as scratch.
  refine Schoolbook.ex_columns (Schoolbook.out_columns true (n := C2 (dims S κ))
    (o := oH (dims S κ) + (2 * k + neg) * M4 (dims S κ)) (bx := .sv) (bo := .big) hH0
    (svF (dims S κ) sx) mp hshort hrep3 (by simp [Size.eval, hC2]) hN hK
    (fun c a b => hI1 c _ (by simp [Schoolbook.ijEnv, bindVar, envE_N])
      (by simp [Schoolbook.ijEnv, bindVar]) (by simp [Schoolbook.ijEnv, bindVar, envE_M4])
      (by simp [Schoolbook.ijEnv, bindVar, envE_oH]) (by simp [Schoolbook.ijEnv, bindVar]))
    (fun _ c u => hI2 c _ (by simp [bindVar, envE_N]) (by simp [bindVar])
      (by simp [bindVar, envE_M4]) (by simp [bindVar, envE_oH]) (by simp [bindVar, envE_C2])
      (by simp [bindVar]))
    (by simp only [↓reduceIte]; exact hmpk) (big_ge_C2 _ _)
    (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide)
    (by simp [hsv]) (by simp [svF]) (by simp [hmp])) fun _ s4 hrep4 hlk4 => ?_
  -- RSub from big
  refine ex_out (out_RSub (n := C2 (dims S κ)) (b0 := .big) (b1 := .g2) (bo := .x1) (o0 := 0) (o1 := 0)
    (oo := 0) hH0 (vecMatF (dims S κ) mp 2 (C2 (dims S κ)) (svF (dims S κ) sx) (oH (dims S κ) + (2 * k + neg) * M4 (dims S κ)))
    (scaleGF (dims S κ) (oneF (dims S κ)) sw) hrep4
    (by simp [pvOf, Size.eval, hN, hK, hC2]) hK (idx0L1 κ _ _) (by simpa using big_ge_C2 _ _)
    (idx0L1 κ _ _) (by elay) (idx0L1 κ _ _) (by elay)
    (fun r hr => by simp only [Function.update_self]; exact upd_mid hr)
    (fun r _ => by simp)) fun s5 hrep5 hlk5 => ?_
  -- RAdd
  refine ex_out (out_RAdd (n := C2 (dims S κ)) (b0 := .x1) (b1 := .ct) (bo := .ct) (o0 := 0)
    (o1 := ch (dims S κ) + (2 * k + neg) * C2 (dims S κ)) (oo := ch (dims S κ) + (2 * k + neg) * C2 (dims S κ)) hH0
    (fun c => vecMatF (dims S κ) mp 2 (C2 (dims S κ)) (svF (dims S κ) sx) (oH (dims S κ) + (2 * k + neg) * M4 (dims S κ)) c -
      scaleGF (dims S κ) (oneF (dims S κ)) sw c)
    (fun c => ct (ch (dims S κ) + (2 * k + neg) * C2 (dims S κ) + c)) hrep5
    (by simp [pvOf, Size.eval, hN, hK, hC2]) hK (idx0L1 κ _ _) (by elay) hiC hctb hiC hctb
    (fun r hr => by simp only [Function.update_self]; exact upd_mid hr)
    (fun r _ => by simp [hct])) fun s6 hrep6 hlk6 => ?_
  refine hcont s6 ⟨_, hrep6, ?_, ?_, ?_, ?_, fun x hx => (hlk6 x hx).trans ((hlk5 x hx).trans
    ((hlk4 x hx).trans ((hlk3 x hx).trans ((hlk2 x hx).trans ((hlk1 x hx).trans (hlk x hx))))))⟩
  · simp [hmp]
  · simp [hsv]
  · simp [hone]
  · simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.x1 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.g2 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.big by decide),
      Function.update_of_ne (show RB.ct ≠ RB.sw by decide), hct]
    simp only [helperRow, sw, e]

include hH0 in
/-- **One round** of the first loop. -/
theorem ex_roundL1 {k : ℕ} (hk : k < (dims S κ).b)
    {s0 s : Store} {mp : ℕ → Rg (dims S κ)} {sx : Rg (dims S κ)} {ct : ℕ → Rg (dims S κ)}
    (hshort : cnorm sx ≤ 16) (hinv : Inv (dims S κ) κ s0 s mp sx ct) :
    ∃ s', (Node.run (explutCircuit S) κ H (.seq encL1) (bindVar (envG S κ) "t" k) s : m Store) =
      pure s' ∧ Inv (dims S κ) κ s0 s' mp sx (step1 (dims S κ) mp sx k ct) := by
  have hN : bindVar (envG S κ) "t" k "N" = (dims S κ).N := by
    rw [bv_ne _ _ (by decide)]; exact envE_N S κ
  have hC2 : bindVar (envG S κ) "t" k "C2" = C2 (dims S κ) := by
    rw [bv_ne _ _ (by decide)]; exact envE_C2 S κ
  have hch : bindVar (envG S κ) "t" k "ch" = ch (dims S κ) := by
    rw [bv_ne _ _ (by decide)]; exact envE_ch S κ
  refine ex_seq ?_
  rw [encL1_eq, ← List.append_nil (halfL1 1 _ _)]
  refine ex_halfL1 κ S H hH0 hk (neg := 0) (by decide) rfl
    (fun e h1 _ => by simp [Size.eval, h1]) (by simp [Size.eval, hch, hN]) hshort hinv
    fun s1 h1 => ?_
  refine ex_halfL1 κ S H hH0 hk (neg := 1) (by decide) rfl
    (fun e h1 h2 => by simp [Size.eval, h1, h2]) (by simp [Size.eval, hch, hN, hC2]) hshort h1
    fun s2 h2 => ?_
  exact ex_nil h2

include hH0 in
/-- **The first loop.** -/
theorem loop1Stmt : Loop1Stmt κ m S H := by
  intro s0 s mp sx ct hshort hinv
  obtain ⟨s', h, hI⟩ := ex_loop (I := fun k s' => Inv (dims S κ) κ s0 s' mp sx
      ((List.range k).foldl (fun ct t => step1 (dims S κ) mp sx t ct) ct))
    (i := "t") (sz := "b") (body := .seq encL1) (env := envG S κ) (s := s) (H := H) (S := S)
    (by simpa using hinv) fun k hk s1 h1 => by
      have hk' : k < (dims S κ).b := by
        have := envE_b S κ; simp only [Size.eval] at hk; omega
      obtain ⟨s2, h2, i2⟩ := ex_roundL1 κ S H hH0 hk' hshort h1
      exact ⟨s2, h2, by rw [List.range_succ, List.foldl_append]; exact i2⟩
  refine ⟨s', h, ?_⟩
  have hb : Size.eval κ (envG S κ) "b" = (dims S κ).b := envE_b S κ
  rwa [hb] at hI


end AdvancedCryptography.ExpLUT.Arch.EncRun
