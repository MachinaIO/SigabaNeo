import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: the second loop (the digit encodings of `C_{g_t}`)
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

theorem l2_idx0 (env : String → ℕ) (D : Dims) :
    ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

theorem l2_upd_in {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h1 : o ≤ r) (h2 : r < o + n) :
    upd f o n g r = g (r - o) := by
  simp [upd, h1, h2]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 20000 in
include hH0 in
/-- One round of the second loop. -/
theorem round2 {s0 s : Store} {mp : ℕ → Rg (dims S κ)} {sx : Rg (dims S κ)}
    {ct : ℕ → Rg (dims S κ)} {k : ℕ} (hk : k < (dims S κ).b)
    (hshort : cnorm sx ≤ 16) (hinv : Inv (dims S κ) κ s0 s mp sx ct) :
    ∃ s', (Node.run (explutCircuit S) κ H (.seq encL2) (bindVar (envG S κ) "t" k) s : m Store) =
        pure s' ∧ Inv (dims S κ) κ s0 s' mp sx (step2 (dims S κ) κ mp sx k ct) := by
  obtain ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩ := hinv
  have hK : bindVar (envG S κ) "t" k "K" = (dims S κ).K := by
    rw [bv_ne _ _ (by decide)]; exact envE_K S κ
  have hC2M4 : C2 (dims S κ) + C2 (dims S κ) = M4 (dims S κ) := by eunlay; omega
  have hC2G4 : C2 (dims S κ) * (2 * (dims S κ).K) = G4 (dims S κ) := by eunlay; ring
  have h2CD : 2 * CD (dims S κ) = AD (dims S κ) := by eunlay; ring
  have hkAD : k * AD (dims S κ) + AD (dims S κ) ≤ (dims S κ).b * AD (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hkCD : k * CD (dims S κ) + CD (dims S κ) ≤ (dims S κ).b * CD (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hkM4 : (2 * k + 1) * M4 (dims S κ) + M4 (dims S κ) ≤ J2 (dims S κ) * M4 (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by eunlay; omega)
  have hkC2 : (2 * k + 1) * C2 (dims S κ) + C2 (dims S κ) ≤ J2 (dims S κ) * C2 (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ (by eunlay; omega)
  have hP : P (dims S κ) κ = oH (dims S κ) + J2 (dims S κ) * M4 (dims S κ) + κ * C2 (dims S κ) +
      M4 (dims S κ) + κ * AD (dims S κ) + (dims S κ).b * AD (dims S κ) + 2 := rfl
  have hPa : P (dims S κ) κ = oAaut (dims S κ) κ + (dims S κ).b * AD (dims S κ) + 2 := rfl
  have hCc : Cc (dims S κ) κ = cca (dims S κ) + (dims S κ).b * CD (dims S κ) + κ * C2 (dims S κ) +
      κ * CD (dims S κ) + C2 (dims S κ) + 1 := rfl
  have hCc' : Cc (dims S κ) κ = ch (dims S κ) + J2 (dims S κ) * C2 (dims S κ) +
      (dims S κ).b * CD (dims S κ) + κ * C2 (dims S κ) + κ * CD (dims S κ) + C2 (dims S κ) + 1 := rfl
  -- the functions of the round
  let Gc0 : ℕ → Rg (dims S κ) := fun r => sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b) (2 ^ k)
    (mp (oH (dims S κ) + (2 * k + 1) * M4 (dims S κ) + r))
  let x1F : ℕ → Rg (dims S κ) := fun c => sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b) (2 ^ k)
    (ct (ch (dims S κ) + (2 * k + 1) * C2 (dims S κ) + c))
  let GcF := upd Gc0 (C2 (dims S κ)) (C2 (dims S κ)) fun c => Gc0 (C2 (dims S κ) + c) - x1F c
  let swk := swF (dims S κ) sx (2 ^ k)
  let bigF := vecMatF (dims S κ) mp 2 (CD (dims S κ)) swk (oAaut (dims S κ) κ + k * AD (dims S κ))
  let big2F := scaleGF (dims S κ) (ginvF (dims S κ) GcF) swk
  refine ex_seq ?_
  unfold encL2
  -- Aut sv → sw
  refine ex_out (Q := fun s' => Inv (dims S κ) κ s0 s' mp sx (step2 (dims S κ) κ mp sx k ct))
    (out_Aut (n := 1) (W := 2 ^ (dims S κ).b) (j := 2 ^ k) (neg := 0) (b0 := .sv) (bo := .sw)
      (o0 := 0) (oo := 0) hH0 (svF (dims S κ) sx) hrep
      (by simp [pvOf, Size.eval, bindVar, envE_N, envE_K, envE_W]) hK (l2_idx0 κ _ _) (by elay)
      (l2_idx0 κ _ _) (by elay) (fun r _ => by rw [hsv, Nat.zero_add])) fun s1 hr1 hl1 => ?_
  -- copy sw@N ← one
  refine ex_out (out_copy (c := "N") (n := 1) (b0 := .one) (bo := .sw) (o0 := 0) (oo := 1)
      (oneF (dims S κ)) hr1 (by simp [Size.eval, bindVar, envE_N]) hK (l2_idx0 κ _ _) (by elay)
      (by simp [Index.eval, Size.eval, bindVar, envE_N]) (by elay)
      (fun r _ => by simp [hone, oneF])) fun s2 hr2 hl2 => ?_
  -- Aut M4 by scatter/fold: Gc ← σ(row 2t+1 of the helpers' gadget part)
  refine Schoolbook.ex_columns (AutScatter.out_autScatter (n := M4 (dims S κ)) (W := 2 ^ (dims S κ).b)
      (M := envG S κ "NW") (j := 2 ^ k)
      (src := .mpk) (dst := .Gc) (sc := .big2) (o := oH (dims S κ) + (2 * k + 1) * M4 (dims S κ)) hH0
      (fun r => mp (oH (dims S κ) + (2 * k + 1) * M4 (dims S κ) + r)) hr2
      (by simp [Size.eval, bindVar, envE_M4]) (by simp [bindVar, envE_N]) hK
      (by simp [bindVar, envE_W]) (by simp [bindVar]) (envE_NW S κ) (by simp [bindVar])
      (by intro c; simp [Index.eval, Size.eval, bindVar, envE_N, envE_oH, envE_M4]; ring)
      (by simp only [RB.len]; omega) (by elay) (by
        simp only [RB.len, CD]; have := (dims S κ).hK; nlinarith) (by decide) (by decide) (by decide)
      (fun r _ => by simp [hmp])) fun _ s3 hr3 hl3 => ?_
  -- Aut C2 by scatter/fold: x1 ← σ(h_{2t+1})
  refine Schoolbook.ex_columns (AutScatter.out_autScatter (n := C2 (dims S κ)) (W := 2 ^ (dims S κ).b)
      (M := envG S κ "NW") (j := 2 ^ k)
      (src := .ct) (dst := .x1) (sc := .big2) (o := ch (dims S κ) + (2 * k + 1) * C2 (dims S κ)) hH0
      (fun c => ct (ch (dims S κ) + (2 * k + 1) * C2 (dims S κ) + c)) hr3
      (by simp [Size.eval, bindVar, envE_C2]) (by simp [bindVar, envE_N]) hK
      (by simp [bindVar, envE_W]) (by simp [bindVar]) (envE_NW S κ) (by simp [bindVar])
      (by intro c; simp [Index.eval, Size.eval, bindVar, envE_N, envE_ch, envE_C2]; ring)
      (by simp only [RB.len]; omega) (by elay) (by
        simp only [RB.len, CD]; have := (dims S κ).hK; nlinarith) (by decide) (by decide) (by decide)
      (fun r _ => by simp [hct])) fun _ s4 hr4 hl4 => ?_
  -- RSub: Gc@C2 ← Gc@C2 − x1
  refine ex_out (out_RSub (n := C2 (dims S κ)) (b0 := .Gc) (b1 := .x1) (bo := .Gc)
      (o0 := C2 (dims S κ)) (o1 := 0) (oo := C2 (dims S κ)) hH0
      (fun c => Gc0 (C2 (dims S κ) + c)) x1F hr4
      (by simp [pvOf, Size.eval, bindVar, envE_N, envE_K, envE_C2]) hK
      (by simp [Index.eval, Size.eval, bindVar, envE_N, envE_C2])
      (by simp only [RB.len]; omega) (l2_idx0 κ _ _) (by elay)
      (by simp [Index.eval, Size.eval, bindVar, envE_N, envE_C2])
      (by simp only [RB.len]; omega)
      (fun r hr => by
        simp only [Function.update_self, Function.update_of_ne (show RB.Gc ≠ RB.x1 by decide),
          Function.update_of_ne (show RB.Gc ≠ RB.big2 by decide)]
        rw [l2_upd_in (by omega) (by omega)]; rfl)
      (fun r hr => by simp only [Function.update_self]; exact upd_mid hr)) fun s5 hr5 hl5 => ?_
  -- GInvT: VA ← G⁻¹(Gc)
  refine Schoolbook.ex_columns (Digits.run (x := .Gc) hH0 GcF hr5 (by simp [bindVar, envE_N]) hK
      (by simp [bindVar, envE_C2]) (by simp only [RB.len]; omega) (by decide) (by decide)
      (fun r hr => by
        simp only [Function.update_self, Function.update_of_ne (show RB.Gc ≠ RB.x1 by decide),
          Function.update_of_ne (show RB.Gc ≠ RB.big2 by decide), Nat.zero_add]
        show upd (upd _ 0 (M4 (dims S κ)) _) (C2 (dims S κ)) (C2 (dims S κ)) _ r =
          upd Gc0 (C2 (dims S κ)) (C2 (dims S κ)) _ r
        by_cases h : C2 (dims S κ) ≤ r
        · rw [l2_upd_in h (by omega), l2_upd_in h (by omega)]
        · rw [upd_lt (show r < C2 (dims S κ) by omega), upd_lt (show r < C2 (dims S κ) by omega),
            l2_upd_in (show 0 ≤ r by omega) (show r < 0 + M4 (dims S κ) by omega)]; rfl))
    fun _ s6 hr6 hl6 => ?_
  -- VecMat: big ← sw · A^aut_t
  refine Schoolbook.ex_columns (Schoolbook.out_columns true (n := CD (dims S κ)) (o := oAaut (dims S κ) κ + k * AD (dims S κ))
      (bx := .sw) (bo := .big) hH0 swk mp (Schoolbook.automorphism_short (D := dims S κ) hshort _) hr6
      (by simp [Size.eval, bindVar, envE_CD]) (by simp [bindVar, envE_N]) hK
      (by intro c a b; simp [Schoolbook.ijEnv, Index.eval, Size.eval, bindVar, envE_N, envE_oAaut, envE_AD]; ring)
      (by intro _ c u; simp [Index.eval, Size.eval, bindVar, envE_N, envE_oAaut, envE_AD, envE_CD]; ring)
      (by simp only [↓reduceIte]; simp only [RB.len]; omega) (by elay) (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide)
      (by
        simp only [Function.update_self, Function.update_of_ne (show RB.sw ≠ RB.VA by decide),
          Function.update_of_ne (show RB.sw ≠ RB.Gc by decide),
          Function.update_of_ne (show RB.sw ≠ RB.x1 by decide),
          Function.update_of_ne (show RB.sw ≠ RB.big2 by decide)]
        rw [upd_lt (by omega), l2_upd_in (by omega) (by omega)]
        simp [swk, swF, svF, expOf])
      (by simp [swk, swF]) (by simp [hmp])) fun _ s7 hr7 hl7 => ?_
  -- The convolution scratch is dead. Preserve VA and big while expanding sw.
  apply Doubling.cons
  refine Schoolbook.ex_columns (Doubling.run_one (b := .sw) hH0 swk hr7
      (by simp [bindVar, envE_N]) hK (by simp [RB.len])
      (fun r hr => by
        simp only [Function.update_of_ne (show RB.sw ≠ RB.big by decide),
          Function.update_of_ne (show RB.sw ≠ RB.VA by decide),
          Function.update_of_ne (show RB.sw ≠ RB.Gc by decide),
          Function.update_of_ne (show RB.sw ≠ RB.x1 by decide),
          Function.update_of_ne (show RB.sw ≠ RB.big2 by decide), Function.update_self, Nat.zero_add]
        interval_cases r
        · rw [upd_lt (by omega), l2_upd_in (by omega) (by omega)]
          simp [swk, swF, svF, expOf]
        · rw [l2_upd_in (by omega) (by omega)]
          simp [swk, swF, oneF])) fun _ sg hrg hlg => ?_
  refine Schoolbook.ex_columns (ScaleRows.out_products hH0 (ginvF (dims S κ) GcF) swk (Schoolbook.digits_short _) hrg
      (by simp [bindVar, envE_N]) hK (by simp [bindVar, envE_C2]) (by simp [bindVar, envE_G4])
      (fun r hr => by
        simp only [Function.update_of_ne (show RB.VA ≠ RB.g2 by decide),
          Function.update_of_ne (show RB.VA ≠ RB.big by decide),
          Function.update_of_ne (show RB.VA ≠ RB.x1 by decide), Function.update_self]
        exact upd_mid (by omega))
      (Function.update_self ..)) fun _ s8 hr8 hl8 => ?_
  -- RSub: big ← big − big2
  refine ex_out (out_subColumns hH0 bigF big2F hr8
      (by simp [bindVar, envE_CD]) (by simp [bindVar, envE_N]) hK
      (fun r hr => by
        simp only [Function.update_of_ne (show RB.big ≠ RB.big2 by decide),
          Function.update_of_ne (show RB.big ≠ RB.x1 by decide),
          Function.update_of_ne (show RB.big ≠ RB.g2 by decide), Function.update_self]
        exact upd_mid hr)
      (fun r _ => by rw [Function.update_self, Nat.zero_add])) fun s9 hr9 hl9 => ?_
  -- RAdd: ct ← big + ct
  refine ex_out (out_addColumns (sz := "CD") (n := CD (dims S κ)) (b := .big)
      (o := cca (dims S κ) + k * CD (dims S κ)) hH0 (fun c => bigF c - big2F c)
      (fun c => ct (cca (dims S κ) + k * CD (dims S κ) + c)) hr9
      (by simp [Size.eval, bindVar, envE_CD]) (by simp [bindVar, envE_N]) hK
      (by intro c u; simp [Index.eval, Size.eval, bindVar, envE_N, envE_cca, envE_CD]; ring)
      (by simp [RB.len]) (by simp only [RB.len]; omega) (by decide)
      (fun r hr => by simp only [Function.update_self]; exact upd_mid hr)
      (fun r _ => by simp [hct])) fun s10 hr10 hl10 => ?_
  refine ex_nil ⟨_, hr10, ?_, ?_, ?_, ?_, fun x hx => (hl10 x hx).trans ((hl9 x hx).trans
    ((hl8 x hx).trans ((hlg x hx).trans ((hl7 x hx).trans ((hl6 x hx).trans ((hl5 x hx).trans ((hl4 x hx).trans
    ((hl3 x hx).trans ((hl2 x hx).trans ((hl1 x hx).trans (hlk x hx)))))))))))⟩
  · simp [hmp]
  · simp [hsv]
  · simp [hone]
  · simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.big by decide),
      Function.update_of_ne (show RB.ct ≠ RB.big2 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.g2 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.VA by decide),
      Function.update_of_ne (show RB.ct ≠ RB.Gc by decide),
      Function.update_of_ne (show RB.ct ≠ RB.x1 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.sw by decide), hct]
    simp only [step2, bigF, big2F, GcF, swk, x1F, Gc0]

include hH0 in
/-- **The second loop.** -/
theorem loop2Stmt : Loop2Stmt κ m S H := by
  intro s0 s mp sx ct hshort hinv
  obtain ⟨s', h1, h2⟩ := ex_loop (S := S) (H := H) (κ := κ) (i := "t") (sz := "b") (body := .seq encL2)
    (env := envG S κ)
    (I := fun k s' => Inv (dims S κ) κ s0 s' mp sx
      ((List.range k).foldl (fun ct t => step2 (dims S κ) κ mp sx t ct) ct))
    (by simpa using hinv)
    (fun k hk s' hs' => by
      have hk' : k < (dims S κ).b := by simpa [Size.eval, envE_b] using hk
      obtain ⟨s'', e1, e2⟩ := round2 κ S H hH0 hk' hshort hs'
      exact ⟨s'', e1, by rw [List.range_succ, List.foldl_append]; simpa using e2⟩)
  refine ⟨s', h1, ?_⟩
  have hb : ("b" : Size).eval κ (envG S κ) = (dims S κ).b := by simp [Size.eval, envE_b]
  rw [hb] at h2
  exact h2

end AdvancedCryptography.ExpLUT.Arch.EncRun
