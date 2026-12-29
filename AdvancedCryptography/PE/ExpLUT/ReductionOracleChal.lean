import PE.ExpLUT.ReductionOracleChalWord

/-!
# The challenge channel (`ChanOK` for channel 2)

`chanOKL_chal`: the own algorithm `chal` followed by `clear1` has the law of the experiment's
oracle `oracleR` on a challenge query, every final store being an encoding `Post` of the new state
with the answer.

The statement is proved under the extra hypothesis `1 ≤ C.L` (`ChanOKL`). Without it `ChanOK 2`
is false: for `C.L = 0` the buffer `r.q` is empty and the node `mu1 ← q[0]` of `chal` reads out of
bounds, so the run fails, while the oracle answers the (empty) query with the empty word. The
constants of the reduction (`consts`) have `L = A.cost + 1 ≥ 1`.
-/

set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle.Chal

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Arch Cslib Dim
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

/-- `ChanOK` with the query bound `1 ≤ C.L`. -/
def ChanOKL (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (i : Fin 3) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (env : String → ℕ) (st : St C.κ) (s : Store)
    (w : List Bool),
    1 ≤ C.L → 1 ≤ C.κ → WideEnough C → Good C st → KeyLaw S hS keyW → w.length ≤ C.L →
    ∃ X : List Bool × St C.κ → PMF (Option Store),
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C (chanAlg i.val), clear1 C]) env
          (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)).run =
        (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)) (i, w) st).bind X ∧
      ∀ q ∈ (oracleR (specC S C.κ hS (keyW C.κ) (hC ▸ inst)) (i, w) st).support,
        ∀ o ∈ (X q).support, ∃ F, o = some (Eg C F ++ s.prefixed ap) ∧ Post C inst il q.1 q.2 F

/-- `ChanOKL` is `ChanOK` for the constants with `1 ≤ C.L`. -/
theorem chanOK_of_L (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (i : Fin 3)
    (h : ChanOK S hS keyW i) : ChanOKL S hS keyW i :=
  fun C hC A kA a inst il env st s w _ => h C hC A kA a inst il env st s w

variable (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ)

theorem fE_msg (st' : St C.κ) (ha : st'.attr = st.attr) (hs : st'.sec = st.sec) {b : String}
    (hb : b ≠ "r.used") : fE C inst il st' b = fE C inst il st b := by
  simp [fE, ownVal, hb, ha, hs]

theorem fE_used : fE C inst il st "r.used" = [st.msg.isSome.toNat] := by simp [fE, ownVal]
theorem fE_sel : fE C inst il st "r.sel" = [st.attr.isSome.toNat] := by simp [fE, ownVal]
theorem fE_oneW : fE C inst il st "r.oneW" = [1 % 2 ^ C.W] := by simp [fE, ownVal]
theorem fE_Cn : fE C inst il st "r.Cn" = [C.Lct % 2 ^ C.W] := by
  simp only [fE, ownVal, String.reduceEq, if_false, if_true]
theorem fE_ct_none (h : st.sec = none) :
    fE C inst il st "r.ct" = List.replicate (ownL C "r.ct") 0 := by
  simp only [fE, ownVal, String.reduceEq, if_false, if_true, h, Option.map_none]

theorem fE_ct_some (σ : Growing.Attribute C.κ × List Bool) (h : st.sec = some σ) :
    fE C inst il st "r.ct" = coefsL C (ctList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
      (Predicate.attr σ.1) σ.2).2) := by
  simp only [fE, ownVal, String.reduceEq, if_false, if_true, h, Option.map_some]

theorem decode_msg (μ : Bool) : decode (Growing.univ C.κ).encMsg [μ] = some μ := by
  have h : ∃ a, (Growing.univ C.κ).encMsg a = [μ] := ⟨μ, rfl⟩
  rw [decode, dif_pos h]
  congr 1
  exact List.singleton_inj.mp (Classical.choose_spec h)

theorem decode_msg_none (w : List Bool) (hw : w.length ≠ 1) :
    decode (Growing.univ C.κ).encMsg w = none := by
  have h : ¬ ∃ a, (Growing.univ C.κ).encMsg a = w := by
    rintro ⟨a, rfl⟩; exact hw rfl
  simp [decode, h]

theorem qk_off (F : String → List ℕ) (w : List Bool) {b : String} (h1 : b ≠ "r.q") (h2 : b ≠ "r.ql") :
    qk C F w b = F b := by
  simp [qk, Function.update_apply, h1, h2]

/-- The contents after `chal` and `clear1` outside the answer buffers and `r.used`. -/
theorem zero1_chalF_off (w : List Bool) (b0 v u s0 u0 c : ℕ) {b : String}
    (h1 : b ≠ "r.ans") (h2 : b ≠ "r.al") (h3 : b ≠ "r.used") :
    zero1 C (chalF C (qk C (fE C inst il st) w) b0 v u s0 u0 c) b = fE C inst il st b := by
  unfold zero1
  rw [clr1_names]
  split_ifs with hc
  · exact (fE_none' C inst il st (scrN_val b (clrN_sub b hc))).symm
  · obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8⟩ := mem_clrN
    have n1 : b ≠ "r.ok" := fun e => hc (e ▸ m1)
    have n2 : b ≠ "r.mu1" := fun e => hc (e ▸ m2)
    have n3 : b ≠ "r.acc" := fun e => hc (e ▸ m3)
    have n4 : b ≠ "r.ct2" := fun e => hc (e ▸ m4)
    have n5 : b ≠ "r.tt" := fun e => hc (e ▸ m5)
    have n6 : b ≠ "r.go" := fun e => hc (e ▸ m6)
    have n7 : b ≠ "r.q" := fun e => hc (e ▸ m7)
    have n8 : b ≠ "r.ql" := fun e => hc (e ▸ m8)
    simp only [chalF, Function.update_apply, h1, h2, h3, n1, n2, n3, n4, n5, n6, if_false]
    exact qk_off C _ w n7 n8

theorem zero1_chalF_on (F : String → List ℕ) (b0 v u s0 u0 c : ℕ) {b : String} (hb : b ∉ clrN) :
    zero1 C (chalF C F b0 v u s0 u0 c) b = chalF C F b0 v u s0 u0 c b := by
  unfold zero1; rw [clr1_names, if_neg hb]

/-- The buffers the body of `chal` writes. -/
def chalNames : List String :=
  ["r.ok", "r.mu1", "r.acc", "r.ct2", "r.ans", "r.tt", "r.go", "r.used", "r.al"]

theorem chalF_off (F : String → List ℕ) (b0 v u s0 u0 c : ℕ) {b : String} (hb : b ∉ chalNames) :
    chalF C F b0 v u s0 u0 c b = F b := by
  simp only [chalNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hb
  simp only [chalF, Function.update_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9, if_false]

theorem natsToBits_splice_take (R U : List ℕ) (n : ℕ) (hU : U.length = n) :
    (natsToBits (spliceAt R 0 U)).take n = natsToBits U := by
  subst hU
  simp [spliceAt, natsToBits]

set_option maxHeartbeats 1000000 in
/-- **The challenge channel** (`ChanOK` for channel 2, with `1 ≤ C.L`). -/
theorem chanOKL_chal (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) :
    ChanOKL S hS keyW 2 := by
  intro C hC A kA a inst il env st s w hL hκ hW hG _ hw
  subst hC
  have hW8 : 8 < 2 ^ C.W := by unfold WideEnough at hW; omega
  have hLW : C.L < 2 ^ C.W := by unfold WideEnough at hW; omega
  have h1W : 1 % 2 ^ C.W = 1 := Nat.mod_eq_of_lt (by omega)
  have hWpos : 0 < C.W := by
    rcases Nat.eq_zero_or_pos C.W with h | h
    · rw [h] at hW8; simp at hW8
    · exact h
  have hwW : w.length % 2 ^ C.W = w.length := Nat.mod_eq_of_lt (by omega)
  set F0 := qk C (fE C inst il st) w with hF0
  -- the inputs of the body
  have hz : ∀ b, b ∉ valN → b ≠ "r.q" → b ≠ "r.ql" → F0 b = List.replicate (ownL C b) 0 :=
    fun b h1 h2 h3 => by rw [hF0, qk_off C _ w h2 h3, fE_none' C inst il st h1]
  have hoff : ∀ b, b ≠ "r.q" → b ≠ "r.ql" → F0 b = fE C inst il st b :=
    fun b h2 h3 => by rw [hF0, qk_off C _ w h2 h3]
  obtain ⟨L', hL'⟩ : ∃ L', C.L = L' + 1 := ⟨C.L - 1, by omega⟩
  obtain ⟨rest, hq⟩ : ∃ rest, F0 "r.q" = (w.headD false).toNat :: rest := by
    simp only [hF0, qk, Function.update_apply, String.reduceEq, if_false, if_true, fit, hL']
    cases w with
    | nil => exact ⟨List.replicate L' 0, by simp [bitsToNats, List.replicate_succ]⟩
    | cons b w => exact ⟨((w.map Bool.toNat) ++ List.replicate (L' + 1) 0).take L', by simp [bitsToNats]⟩
  have hql : F0 "r.ql" = [w.length % 2 ^ C.W] := by simp [hF0, qk]
  have hon : F0 "r.oneW" = [1] := by
    rw [hoff _ (by decide) (by decide), fE_oneW, h1W]
  have hlen1 : ∀ b, b ∉ valN → b ≠ "r.q" → b ≠ "r.ql" → ownL C b = 1 → (F0 b).length = 1 :=
    fun b h1 h2 h3 h4 => by rw [hz b h1 h2 h3, List.length_replicate, h4]
  have hok := hlen1 "r.ok" (by decide) (by decide) (by decide) (ownL_ok C)
  have hmu := hlen1 "r.mu1" (by decide) (by decide) (by decide) (ownL_mu1 C)
  have htt := hlen1 "r.tt" (by decide) (by decide) (by decide) (ownL_tt C)
  have hgo := hlen1 "r.go" (by decide) (by decide) (by decide) (ownL_go C)
  have hal := hlen1 "r.al" (by decide) (by decide) (by decide) (ownL_al C)
  have hacc : (F0 "r.acc").length = C.oenv "N" := by
    rw [hz _ (by decide) (by decide) (by decide), List.length_replicate, ownL_acc]
  have hct2 : (F0 "r.ct2").length = C.oenv "Cc" * C.oenv "N" := by
    rw [hz _ (by decide) (by decide) (by decide), List.length_replicate, ownL_ct2]
  have hansz : F0 "r.ans" = List.replicate C.Lans 0 := by
    rw [hz _ (by decide) (by decide) (by decide), ownL_ans]
  have hLct : C.Lct = C.oenv "Cc" * C.oenv "N" * C.oenv "K" := by
    show C.oenv "Lct" = _; rw [oenv_Lct, oenv_RB, mul_assoc]
  have hans : C.oenv "Cc" * C.oenv "N" * C.oenv "K" ≤ (F0 "r.ans").length := by
    rw [hansz, List.length_replicate, ← hLct]
    show C.oenv "Lct" ≤ C.oenv "Lans"; rw [oenv_Lans]; omega
  have hctx : (F0 "r.ct").length = C.oenv "Cc" * C.oenv "N" ∧ ∀ y ∈ F0 "r.ct", y < 2 ^ C.oenv "K" := by
    rw [hoff _ (by decide) (by decide)]
    rcases hs : st.sec with _ | σ
    · rw [fE_ct_none C inst il st hs, List.length_replicate, ownL_ct]
      refine ⟨rfl, fun y hy => ?_⟩
      rw [List.eq_of_mem_replicate hy]; exact Nat.two_pow_pos _
    · rw [fE_ct_some C inst il st σ hs, coefsL, length_flatMap_coefsOf, length_ctList, oenv_Cc_nCT,
        oenv_N_eq, oenv_K_eq]
      exact ⟨rfl, lt_flatMap_coefsOf C.D _⟩
  have hsel : F0 "r.sel" = [st.attr.isSome.toNat] := by
    rw [hoff _ (by decide) (by decide), fE_sel]
  have hused : F0 "r.used" = [st.msg.isSome.toNat] := by
    rw [hoff _ (by decide) (by decide), fE_used]
  have hCn : F0 "r.Cn" = [C.Lct % 2 ^ C.W] := by
    rw [hoff _ (by decide) (by decide), fE_Cn]
  have hzw : F0 "r.zw" = [0] := by
    rw [hz _ (by decide) (by decide) (by decide), ownL_zw]; rfl
  have hrun := run_chal C A kA a env s F0 _ rest (w.length % 2 ^ C.W) 1 st.attr.isSome.toNat
    st.msg.isSome.toNat (C.Lct % 2 ^ C.W) hq (toNat_lt_two _) hql (Nat.mod_lt _ (by positivity))
    hon (by omega) hok hmu hacc hctx.1 hctx.2 hct2 hans hsel (toNat_lt_two _) htt hused
    (toNat_lt_two _) hgo hCn (Nat.mod_lt _ (by positivity)) hzw hal
  set b0 := (w.headD false).toNat with hb0
  set go := goOf (w.length % 2 ^ C.W) 1 st.attr.isSome.toNat st.msg.isSome.toNat with hgoD
  set Fc := chalF C F0 b0 (w.length % 2 ^ C.W) 1 st.attr.isSome.toNat st.msg.isSome.toNat
    (C.Lct % 2 ^ C.W) with hFc
  have hUlen : (unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K") (ct2Of C (F0 "r.ct") b0)).length =
      C.oenv "Cc" * C.oenv "N" * C.oenv "K" := length_unpackOut _ _ _
  have hlenc : ∀ b, (Fc b).length = (F0 b).length := by
    intro b
    by_cases hm : b ∈ chalNames
    · simp only [chalNames, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp only [hFc, chalF, Function.update_apply, String.reduceEq, if_false, if_true]
      · rw [hok]; rfl
      · rw [hmu]; rfl
      · rw [length_encAcc, hacc]
      · rw [length_ct2Of C _ _ hctx.1, hct2]
      · rw [length_spliceAt (by rw [hUlen]; omega)]
      · rw [htt]; rfl
      · rw [hgo]; rfl
      · rw [hused]; rfl
      · rw [hal]; rfl
    · rw [hFc, chalF_off C _ _ _ _ _ _ _ hm]
  have hSL : ScratchLen C Fc := by
    intro b hb
    rw [hlenc]
    have hbn : b.name ∈ scrN := by rw [← scratch_names C]; exact List.mem_map_of_mem hb
    by_cases hq' : b.name = "r.q"
    · rw [hq', ownL_q]; simp [hF0, qk, fit]
    by_cases hql' : b.name = "r.ql"
    · rw [hql', hql, ownL_ql]; rfl
    rw [hz _ (scrN_val _ hbn) hq' hql', List.length_replicate]
  have hZ : Fc "r.Z" = List.replicate (Zlen C) 0 := by
    simp only [hFc, chalF, Function.update_apply, String.reduceEq, if_false]
    rw [hz _ (by decide) (by decide) (by decide), ownL_Z]
  have hrun2 : (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C (chanAlg (2 : Fin 3).val), clear1 C])
      env (Eg C F0 ++ s.prefixed ap)).run = PMF.pure (some (Eg C (zero1 C Fc) ++ s.prefixed ap)) := by
    rw [ownNode_chal]
    simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
    rw [hrun, pure_bind, run_clear1 C A kA a env s Fc hSL hZ, pure_bind]
    rfl
  -- the final contents
  have hZans : zero1 C Fc "r.ans" = spliceAt (List.replicate C.Lans 0) 0
      (unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K") (ct2Of C (F0 "r.ct") b0)) := by
    rw [zero1_chalF_on C _ _ _ _ _ _ _ not_mem_clrN.1]
    simp only [hFc, chalF, Function.update_apply, String.reduceEq, if_false, if_true, hansz]
  have hZal : zero1 C Fc "r.al" = [if go ≠ 0 then C.Lct % 2 ^ C.W else 0] := by
    rw [zero1_chalF_on C _ _ _ _ _ _ _ not_mem_clrN.2.1]
    simp only [hFc, chalF, Function.update_apply, String.reduceEq, if_false, if_true]
    rfl
  have hZused : zero1 C Fc "r.used" = [(st.msg.isSome.toNat != 0 || go != 0).toNat] := by
    rw [zero1_chalF_on C _ _ _ _ _ _ _ not_mem_clrN.2.2]
    simp only [hFc, chalF, Function.update_apply, String.reduceEq, if_false, if_true]
    rfl
  have hAnsLen : (zero1 C Fc "r.ans").length = C.Lans := by
    rw [hZans, length_spliceAt (by
      rw [hUlen, List.length_replicate, ← hLct]
      show 0 + C.oenv "Lct" ≤ C.oenv "Lans"
      rw [oenv_Lans]; omega), List.length_replicate]
  have hAnsBits : ∀ x ∈ zero1 C Fc "r.ans", x < 2 := by
    rw [hZans]
    exact lt_spliceAt (fun y hy => by rw [List.eq_of_mem_replicate hy]; omega) (lt_unpackOut _ _ _)
  have hnogo : go = 0 → Post C inst il [] st (zero1 C Fc) := by
    intro h0
    refine ⟨fun b hb h1 h2 => ?_, ?_, hAnsLen, hAnsBits, by simp⟩
    · by_cases h3 : b = "r.used"
      · subst h3; rw [hZused, h0, fE_used]; cases st.msg.isSome <;> rfl
      · exact zero1_chalF_off C inst il st w _ _ _ _ _ _ h1 h2 h3
    · rw [hZal, h0]; simp
  refine ⟨fun _ => PMF.pure (some (Eg C (zero1 C Fc) ++ s.prefixed ap)), ?_, ?_⟩
  · rw [hrun2, PMF.bind_const]
  intro q hq o ho
  rw [PMF.mem_support_pure_iff] at ho
  refine ⟨zero1 C Fc, ho, ?_⟩
  rcases hA : st.attr with _ | x
  · have hs : st.sec = none := by
      rcases hs : st.sec with _ | σ
      · rfl
      · have := hG.1; rw [hA, hs] at this; simp at this
    simp [oracleR, selectOp, keyGenOp, hA, hs] at hq
    subst hq
    exact hnogo (by simp [hgoD, goOf, hA])
  rcases hs : st.sec with _ | σ
  · have := hG.1; rw [hA, hs] at this; simp at this
  rcases hM : st.msg with _ | m
  swap
  · simp [oracleR, selectOp, keyGenOp, hA, hs, hM] at hq
    subst hq
    exact hnogo (by simp [hgoD, goOf, hM])
  by_cases hw1 : w.length = 1
  swap
  · simp [oracleR, selectOp, keyGenOp, hA, hs, hM, decode_msg_none C w hw1] at hq
    subst hq
    exact hnogo (by simp [hgoD, goOf, hwW, hw1])
  obtain ⟨μ, rfl⟩ : ∃ μ, w = [μ] := by
    match w, hw1 with
    | [μ], _ => exact ⟨μ, rfl⟩
  simp [oracleR, selectOp, keyGenOp, hA, hs, hM, decode_msg, specC] at hq
  subst hq
  have hgo1 : go = 1 := by simp [hgoD, goOf, hA, hM, hwW, hWpos]
  have hct0 : F0 "r.ct" = coefsL C (ctList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
      (Predicate.attr σ.1) σ.2).2) := by
    rw [hoff _ (by decide) (by decide), fE_ct_some C inst il st σ hs]
  have hwlen : (ctWord (dims C.S C.κ) (shiftCT (half (dims C.S C.κ)) (msgR (dims C.S C.κ) μ)
      (view C.S C.κ inst σ).2)).length = C.Lct := by
    rw [ctWord, length_ringsWord, length_ctList, hLct, oenv_Cc_nCT, oenv_N_eq, oenv_K_eq, mul_assoc]
  refine ⟨fun b hb h1 h2 => ?_, ?_, hAnsLen, hAnsBits, ?_⟩
  · by_cases h3 : b = "r.used"
    · subst h3; rw [hZused, hgo1, fE_used]; simp; rfl
    · rw [fE_msg C inst il st _ (by simp [hA]) (by simp [hs]) h3]; exact zero1_chalF_off C inst il st [μ] _ _ _ _ _ _ h1 h2 h3
  · rw [hZal, hgo1, hwlen]; simp
  · rw [hZans, hwlen]
    have hX := ct2_shift C (redView C.D C.κ C.S (floodBits C.S C.κ) inst (Predicate.attr σ.1) σ.2).2 μ
    have hb0' : b0 = μ.toNat := by simp [hb0]
    have hXlen : (ct2Of C (F0 "r.ct") b0).length = C.oenv "Cc" * C.oenv "N" :=
      length_ct2Of C _ _ hctx.1
    have hU : unpackOut (C.oenv "Cc" * C.oenv "N") (C.oenv "K") (ct2Of C (F0 "r.ct") b0) =
        bitsToNats (unchunk (C.oenv "K") (ct2Of C (F0 "r.ct") b0)) := by
      rw [unpackOut, fit_of_length (by rw [length_bitsToNats, length_unchunk, hXlen])]
    rw [natsToBits_splice_take _ _ _ (hUlen.trans hLct.symm), hU, natsToBits_bitsToNats, hct0, hb0', hX, oenv_K_eq]
    simp only [ctWord, ringsWord, coefsL, view]

end AdvancedCryptography.ExpLUT.Red.Oracle.Chal
