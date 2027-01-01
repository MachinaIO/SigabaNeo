import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.ReductionOracleSelChanLaw

/-!
# The selection channel: `ChanOK` for channel `0`

`chanOK_sel`: from `SelMid'` (the middle of `sel`), the own algorithm `sel` and `clear1` realize
the experiment's selection oracle `oracleR … (0, w)`. When nothing was selected and the query word
is the word of an attribute `x` (`8 κ` bits), the selection coins `cs` are drawn, the new state has
the secret `(x, cs)` and the answer is the public key word of the view; otherwise the state is
unchanged and the answer is empty (the coins are drawn and dropped).
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Encode
open AdvancedCryptography.PE.Game

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

variable (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (w : List Bool)

theorem length_mpkWord (m : MPKt C.D C.κ) : (mpkWord C.D m).length = C.Lmpk := by
  rw [mpkWord, ringsWord, length_unchunk,
    length_flatMap_uniform _ (n := C.D.N) (fun _ => length_coefsOf _ _), length_mpkList, Consts.Lmpk,
    oenv_Lmpk, oenv_RB, oenv_P_eq, oenv_N_eq, oenv_K_eq]
  ring

theorem length_bitsToNats' (u : List Bool) : (bitsToNats u).length = u.length := by
  simp [bitsToNats]

theorem natsToBits_append' (u v : List ℕ) : natsToBits (u ++ v) = natsToBits u ++ natsToBits v := by
  simp [natsToBits]

theorem okV_eq (h : w.length = 8 * C.κ) : okV C.κ w = 1 := by simp [okV, h]

/-- The final contents keep the encoding of the new state `st'` outside the answer, given the
values of the state's buffers. -/
theorem post_frame (G : List Bool → String → List ℕ) (cs : List Bool)
    (hG : MidOK C inst il st w G cs) (st' : St C.κ) (hm : st'.msg = st.msg)
    (hv : ∀ b ∈ ["r.sel", "r.xb", "r.mpk", "r.ct", "r.Zm"],
      tailF C (G cs) (goV C.κ w (svOf C st)) (svOf C st) b = fE C inst il st' b) :
    ∀ b ∈ ownNames C, b ≠ "r.ans" → b ≠ "r.al" → selFin C st w G cs b = fE C inst il st' b := by
  intro b hb h1 h2
  obtain ⟨-, -, -, h4, -⟩ := hG
  simp only [selFin, zero1, clr1Names_eq]
  split
  · rename_i hc
    rw [fE_scr C inst il st' b (scr_of_clr hc)]
  · rename_i hc
    by_cases hs : b ∈ ["r.sel", "r.xb", "r.mpk", "r.ct", "r.Zm"]
    · exact hv b hs
    · have hw' : b ∉ selMidWrites := fun h => hc (writes_clr b h)
      have hh : b ∉ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"] := fun h => hc (head_clr b (by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h ⊢; tauto))
      have ht : b ∉ ["r.ans", "r.mpk", "r.ct", "r.Zm", "r.xb", "r.sel", "r.al"] := by
        simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs ⊢
        tauto
      rw [tailF_of C _ _ _ b ht, h4 b hb hw', selF1_of C inst il st w b hh,
        fE_congr C inst il st st' hm b hs]

/-- The answer buffer after the tail. -/
theorem post_ans (G : List Bool → String → List ℕ) (cs : List Bool)
    (hG : MidOK C inst il st w G cs) :
    selFin C st w G cs "r.ans" =
      fit (C.oenv "P" * C.oenv "N" * C.oenv "K") (bitsToNats (unchunk (C.oenv "K") (G cs "r.mpk2")))
        ++ List.replicate (C.Lans - C.oenv "P" * C.oenv "N" * C.oenv "K") 0 := by
  obtain ⟨-, -, -, h4, -⟩ := hG
  have m := mem_own_s C
  simp only [selFin, zero1, clr1Names_eq, if_neg (ans_not_clr "r.ans" (by decide)), tailF_ans]
  rw [h4 "r.ans" (m _ (by simp)) (by decide), selF1_of C inst il st w "r.ans" (by decide),
    fE_scr C inst il st "r.ans" (by decide), ownL_ans, List.drop_replicate]

theorem post_common (G : List Bool → String → List ℕ) (cs : List Bool)
    (hG : MidOK C inst il st w G cs) :
    (selFin C st w G cs "r.ans").length = C.Lans ∧ ∀ v ∈ selFin C st w G cs "r.ans", v < 2 := by
  rw [post_ans C inst il st w G cs hG]
  have := PNK_le_Lans C
  refine ⟨by simp only [List.length_append, length_fit, List.length_replicate]; omega, ?_⟩
  intro v hv
  rcases List.mem_append.mp hv with hv | hv
  · exact all_fit (by norm_num) (lt_bitsToNats _) v hv
  · rw [List.eq_of_mem_replicate hv]; norm_num

theorem selFin_al (G : List Bool → String → List ℕ) (cs : List Bool)
    (hG : MidOK C inst il st w G cs) :
    selFin C st w G cs "r.al" =
      if goV C.κ w (svOf C st) ≠ 0 then [C.Lmpk % 2 ^ C.W] else [0] := by
  obtain ⟨-, -, -, h4, -⟩ := hG
  have m := mem_own_s C
  simp only [selFin, zero1, clr1Names_eq, if_neg (ans_not_clr "r.al" (by decide)), tailF_al]
  rw [h4 "r.Mn" (m _ (by simp)) (by decide), selF1_of C inst il st w "r.Mn" (by decide), fE_Mn,
    h4 "r.zw" (m _ (by simp)) (by decide), selF1_of C inst il st w "r.zw" (by decide), fE_zw]

theorem selFin_kept (G : List Bool → String → List ℕ) (cs : List Bool) (b : String)
    (hb : b ∈ ["r.mpk", "r.ct", "r.Zm", "r.xb", "r.sel"]) :
    selFin C st w G cs b = tailF C (G cs) (goV C.κ w (svOf C st)) (svOf C st) b := by
  simp only [selFin, zero1, clr1Names_eq]
  rw [if_neg (kept_not_clr b (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb ⊢; tauto))]

/-- **The selection channel**: from `SelMid'`, channel `0` does what the experiment's oracle
does. -/
theorem chanOK_sel (S : ℕ) (hS : 0 < S)
    (keyR : ∀ κ, KeyR S κ hS) (hM : SelMid') :
    ChanOK S hS keyR 0 := by
  intro C hC A kA a inst il env st s w hκ hW hG _ hw
  subst hC
  have e : chanAlg (0 : Fin 3).val = "sel" := rfl
  rw [e]
  obtain ⟨G, hrun, hGf⟩ := run_sel C inst il st w hM A kA a env s hκ hW hG hw
  rw [hrun]
  have m := mem_own_s C
  have hK : C.oenv "K" = C.D.K := oenv_K_eq C
  have hdec : decode (Growing.univ C.κ).encAttr w =
      if w.length = 8 * C.κ then some (attrOfWord C.κ w) else none := decode_attr C.κ w
  by_cases hgo : st.attr = none ∧ w.length = 8 * C.κ
  · -- the selection happens
    obtain ⟨ha, hl⟩ := hgo
    have hsv : svOf C st = 0 := by simp [svOf, ha]
    have hgv : goV C.κ w (svOf C st) = 1 := by simp [goV, hsv, okV_eq C w hl]
    set x := attrOfWord C.κ w with hx
    have horc : oracleR (specK C.S C.κ hS (keyR C.κ) inst) (0, w) st =
        ((BitString.uniformList (selN C.D C.κ (floodBits C.S C.κ))).map fun cs => (x, cs)).map
          fun σ => (mpkWord C.D (view C.S C.κ inst σ).1,
            { st with attr := some x, sec := some σ }) := by
      simp only [oracleR, if_pos (show ((0 : Fin 3), w).1 = selectOp from rfl), ha, hdec,
        if_pos hl]
      simp only [specK]
    have h10 : ((1 : ℕ) != 0) = true := rfl
    have hattr : Predicate.attr x = fun t : Pos C.κ => (bytesOf C.κ w).getD t 0 :=
      attr_bytes C.κ w hl
    refine ⟨fun q => match q.2.sec with
      | some σ => PMF.pure (some (Eg C (selFin C st w G σ.2) ++ s.prefixed ap))
      | none => PMF.pure none, ?_, ?_⟩
    · rw [horc, PMF.bind_map, PMF.bind_map, ← PMF.bind_pure_comp]
      congr 1
    · intro q hq o ho
      rw [horc, PMF.map_comp, PMF.mem_support_map_iff] at hq
      obtain ⟨cs, hcs, rfl⟩ := hq
      have hcl := BitString.length_of_mem_support_uniformList hcs
      have hMid := hGf cs hcl
      simp only [Function.comp_apply, PMF.support_pure, Set.mem_singleton_iff] at ho
      subst ho
      dsimp only [Function.comp_apply]
      refine ⟨_, rfl, ?_, ?_, (post_common C inst il st w G cs hMid).1,
        (post_common C inst il st w G cs hMid).2, ?_⟩
      · refine post_frame C inst il st w G cs hMid _ rfl ?_
        obtain ⟨h1, h2, h3, h4, -⟩ := hMid
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · rw [tailF_sel, hgv, hsv, fE_sel]; rfl
        · rw [tailF_xb, hgv, if_pos h10, h4 "r.xb2" (m _ (by simp)) (by decide), selF1_xb2, fE_xb]
          simp only [Option.map_some, Option.getD_some]
          exact bytesOf_word C.κ w hl
        · rw [tailF_mpk, hgv, if_pos h10, h1, fE_mpk]
          simp only [Option.map_some, Option.getD_some, hattr]
        · rw [tailF_ct, hgv, if_pos h10, h2, fE_ct]
          simp only [Option.map_some, Option.getD_some, hattr]
        · rw [tailF_Zm, hgv, if_pos h10, h3, fE_Zm]
          simp only [Option.map_some, Option.getD_some]
      · rw [selFin_al C inst il st w G cs hMid, hgv, if_pos one_ne_zero, length_mpkWord]
      · rw [post_ans C inst il st w G cs hMid]
        obtain ⟨h1, -, -, -, -⟩ := hMid
        have hU : unchunk (C.oenv "K") (G cs "r.mpk2") = mpkWord C.D (view C.S C.κ inst (x, cs)).1 := by
          rw [h1, hK]
          simp only [mpkWord, ringsWord, view, hattr, coefsL]
        have hUl : (unchunk (C.oenv "K") (G cs "r.mpk2")).length =
            C.oenv "P" * C.oenv "N" * C.oenv "K" := by
          rw [hU, length_mpkWord, Consts.Lmpk, oenv_Lmpk, oenv_RB]; ring
        rw [fitA_len (by rw [length_bitsToNats', hUl]), natsToBits_append', natsToBits_bitsToNats',
          hU]
        simp
  · -- nothing happens
    have hgv : goV C.κ w (svOf C st) = 0 := by
      unfold goV okV svOf
      by_cases ha : st.attr = none
      · have hl : ¬ w.length = 8 * C.κ := fun h => hgo ⟨ha, h⟩
        simp [hl]
      · have : st.attr.isSome = true := Option.isSome_iff_ne_none.mpr ha
        simp [this]
    have horc : oracleR (specK C.S C.κ hS (keyR C.κ) inst) (0, w) st = PMF.pure ([], st) := by
      simp only [oracleR, if_pos (show ((0 : Fin 3), w).1 = selectOp from rfl), hdec]
      by_cases ha : st.attr = none
      · have hl : ¬ w.length = 8 * C.κ := fun h => hgo ⟨ha, h⟩
        simp only [ha, if_neg hl]
      · obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.mp ha
        simp only [hy]
    refine ⟨fun _ => (BitString.uniformList (selN C.D C.κ (floodBits C.S C.κ))).map
      (fun cs => some (Eg C (selFin C st w G cs) ++ s.prefixed ap)), ?_, ?_⟩
    · rw [horc, PMF.pure_bind]
    · intro q hq o ho
      rw [horc, PMF.support_pure, Set.mem_singleton_iff] at hq
      subst hq
      rw [PMF.mem_support_map_iff] at ho
      obtain ⟨cs, hcs, rfl⟩ := ho
      have hMid := hGf cs (BitString.length_of_mem_support_uniformList hcs)
      refine ⟨_, rfl, ?_, ?_, (post_common C inst il st w G cs hMid).1,
        (post_common C inst il st w G cs hMid).2, by simp⟩
      · refine post_frame C inst il st w G cs hMid _ rfl ?_
        obtain ⟨-, -, -, h4, -⟩ := hMid
        intro b hb
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
        rcases hb with rfl | rfl | rfl | rfl | rfl
        · rw [tailF_sel, hgv, fE_sel]
          simp only [svOf]
          cases st.attr.isSome <;> rfl
        all_goals first
          | (rw [tailF_xb, hgv]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
             rw [h4 _ (m _ (by simp)) (by decide), selF1_of C inst il st w _ (by decide)])
          | (rw [tailF_mpk, hgv]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
             rw [h4 _ (m _ (by simp)) (by decide), selF1_of C inst il st w _ (by decide)])
          | (rw [tailF_ct, hgv]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
             rw [h4 _ (m _ (by simp)) (by decide), selF1_of C inst il st w _ (by decide)])
          | (rw [tailF_Zm, hgv]; simp only [bne_self_eq_false, Bool.false_eq_true, ite_false]
             rw [h4 _ (m _ (by simp)) (by decide), selF1_of C inst il st w _ (by decide)])
      · rw [selFin_al C inst il st w G cs hMid, hgv, if_neg (by decide)]
        rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
