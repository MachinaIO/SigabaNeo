import PE.ExpLUT.ReductionKeyHeadBP
import PE.ExpLUT.ReductionKeyHeadEnc
import PE.ExpLUT.ReductionKeyHeadRun

/-!
# The head of the reduction's key algorithm

The state encoding gives the initial ring buffers. The predicate trace and the complete run
of the four head nodes give the remaining fields, including the guard for an unauthorized
predicate. No ring buffer is modified by these nodes.
-/

set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim Oracle
open AdvancedCryptography.PE.BranchingProgram

private theorem head_keeps_ring (b : KB) : b.name ∉ headNames := by cases b <;> decide

private theorem head_zbit (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) :
    fE C inst il st "r.zbit" = [0] := by
  rw [fE_none C inst il st _ (by decide)]
  have hz : ownL C "r.zbit" = 1 := rfl
  rw [hz]
  rfl

private theorem head_mode_full {t : ℕ} (l : List ℕ) (hl : l.length = t + 1) :
    modeL (t + 1) ++ l.drop (modeL (t + 1)).length = modeL (t + 1) := by
  rw [List.drop_eq_nil_of_le (by simp [modeL, hl]), List.append_nil]

private theorem head_buffers (C : Consts) (G : String → List ℕ) (mpk : MPKt C.D C.κ)
    (ct : CTt C.D C.κ) (cs : List Bool) (x : Pos C.κ → ℕ) (B : BP (Pos C.κ))
    (hcs : cs.length = selN C.D C.κ (floodBits C.S C.κ)) (hfit : KFits C G)
    (hr : KRep C G (sig0 C (mpkList mpk) (ctList ct) (zmL C cs)))
    (hb : G "r.zbit" = [0]) (ha : G "r.ans" = List.replicate C.Lans 0)
    (hv : G "r.vok" = [1]) (hT : B.T = C.κ) (hread : ∀ i < C.κ, (B.read i : ℕ) = i)
    (hbound : ∀ i < C.κ, ∀ u < 2 ^ C.D.b, B.table i u < 2 ^ C.D.b)
    (ht : G "r.tab" = tabL C.S C.κ B) (hm : G "r.mode" = modeL C.κ)
    (hz : G "r.zst" = (List.range (C.κ + 1)).map (B.state x))
    (hu : G "r.ust" = (List.range C.κ).map fun i ↦ B.state x i + B.w * x (B.read i)) :
    HeadOut C G (sig0 C (mpkList mpk) (ctList ct) (zmL C cs)) mpk ct x (zrOf C.S C.κ cs) B :=
  ⟨hfit, hr, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    zmAt_sig0 (C := C) _ _ cs hcs, rfl, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, g0_sig0 (C := C) _ _ _,
    zero_sig0 (C := C) _ _ _, scratch_sig0 (C := C) _ _ _, hb, ha, hv, hT, hread, hbound,
    ht, hm, hz, hu⟩

set_option maxHeartbeats 1200000 in
/-- Running the key head decodes the selected predicate and its path on the secret attribute. -/
theorem headSpec (S : ℕ) (hS : 0 < S) : HeadSpec S hS := by
  intro t L W A kA a inst il env st s σ Cd hW hG hsec hF hlen
  let C := Cst S t L W
  let w := bits Cd
  let F := qk C (fE C inst il st) w
  let B : LayeredProgram (Symbol w8) S t := Cd
  have hw : w = Growing.layerTableWord hS B := rfl
  have hgood := hG.2 σ hsec
  have hxb : F "r.xb" = (List.ofFn σ.1).map Fin.val := by
    unfold F
    rw [qk_of C inst il st w _ (by decide) (by decide), kfE_xb, hsec]
    rfl
  have hs : F "r.sel" = [1] := by
    unfold F
    rw [qk_of C inst il st w _ (by decide) (by decide), kfE_sel, hgood.1]
    rfl
  have hout : Growing.output hS (t + 1) B σ.1 = true := by
    have hp : (!Growing.output hS (t + 1) B σ.1) = false := hF
    simpa using hp
  have hL : C.L < 2 ^ C.W := by
    change WideEnough C at hW
    unfold WideEnough at hW
    omega
  have hf := kfits_init C inst il st hG hW w
  have hmode : (F "r.mode").length = t + 1 :=
    (kf_len C hf (ob_mode C)).trans (oenv_kk C)
  obtain ⟨G, erun, hfit, hkeep, hv, ht, hm, hz, hu⟩ :=
    run_keyHead_full C A kA a s env F hf w hlen hL
      (by simp only [F, qk, Function.update_of_ne (show "r.q" ≠ "r.ql" by decide),
        Function.update_self])
      (by simp only [F, qk, Function.update_self]) 1 hs
  let ml := mpkList (vwOf C inst σ).1
  let cl := ctList (vwOf C inst σ).2
  let zl := zmL C σ.2
  have hr : KRep C G (sig0 C ml cl zl) := fun b ↦
    (hkeep b.name (head_keeps_ring b)).trans (krep_init C inst il st hG w σ hsec b)
  have eo : C.oenv "S" = S := oenv_S C
  have ek : C.oenv "kk" = t + 1 := oenv_kk C
  have eb : C.oenv "b" = addr S := oenv_b_eq C
  simp only [eo, ek, eb, hw, hxb, tpOk, tableParse_word hS (addr S) t B, List.getD_cons_succ,
    List.getD_cons_zero, List.headD_cons] at hv ht hm hz hu
  refine ⟨G, _, erun, hkeep, head_buffers C G (view S (t + 1) inst σ).1
    (view S (t + 1) inst σ).2 σ.2 (Predicate.attr σ.1) (Predicate.bp hS B) hgood.2 hfit
    hr ?_ ?_ ?_ rfl (fun _ hi ↦ Nat.mod_eq_of_lt hi) ?_ ?_ ?_ ?_ ?_⟩
  · rw [hkeep _ (by decide)]
    unfold F
    rw [qk_of C inst il st w _ (by decide) (by decide)]
    exact head_zbit C inst il st
  · rw [hkeep _ (by decide)]
    unfold F
    rw [qk_of C inst il st w _ (by decide) (by decide),
      fE_none C inst il st _ (by decide), ownL_ans]
  · have h := bp_out hS (addr S) t (Predicate.S_mul_le_W S) B σ.1
    rw [hout] at h
    unfold bpS at h
    rw [hv, h]
    rfl
  · intro i _ u _
    exact head_entry_lt hS B i _
  · exact ht.trans (head_tab_eq hS B)
  · rw [head_mode_eq] at hm
    exact hm.trans (head_mode_full _ hmode)
  · exact hz.trans (head_zst_eq hS B σ.1)
  · exact hu.trans (head_ust_eq hS B σ.1)

end AdvancedCryptography.ExpLUT.Red.Key

end
