import PE.ExpLUT.ReductionOracleKeyChPost

/-!
# The key channel: `chanOK_key`

**`chanOK_key`**: channel `1` (`key`) has the law of the experiment's oracle on key queries.
The cases of the oracle: no selection (the selection bit is `0`), a query word that is not the
word of a program (the table bit is `0`), the word of a program that authorizes the attribute
(the output bit of the branching program run is `0`): the answer `[]`, `al` holds `zw`; the word
of a program that does not authorize it: `KeyLaw`, the answers fit `Lans` (`ans_len`, by the
length the run writes into `al`, read at a width large enough for the answer).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.DSL SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim
open AdvancedCryptography.PE.BranchingProgram

/-- The validity bit of the run of `key`. -/
def kVok (C : Consts) (w : List Bool) (xb : List ℕ) (sv : ℕ) : ℕ :=
  vokV (tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w)
    (decide (bpStates (C.oenv "S") (C.oenv "b")
      ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) xb
      (C.oenv "kk") ≠ 0)).toNat sv

/-- The table bit of a word that is not the word of a program is `0`. -/
theorem tpOk_nt {S b κ : ℕ} (hS : 0 < S) {w : List Bool}
    (hw : ¬ ∃ F : Growing.Program S κ, Growing.tableWord hS κ F = w) : tpOk S b κ w = 0 := by
  cases κ with
  | zero => exact tpOk_zero _ _ _
  | succ t =>
    rw [tpOk_succ hS]
    by_cases h : Growing.layerTableWord hS (Growing.decodeLayerTable hS t w) = w
    · exact absurd ⟨Growing.decodeLayerTable hS t w, h⟩ hw
    · simp [h]

/-- The branching program run on the word of a program that outputs `false` ends in `0`. -/
theorem bp_zero {S : ℕ} (hS : 0 < S) {κ : ℕ} (b : ℕ) (hb : S * 256 ≤ 2 ^ b) (hκ : 1 ≤ κ)
    (F : Growing.Program S κ) (x : Growing.Attribute κ) (he : Growing.output hS κ F x = false) :
    bpStates S b ((tableParse S b κ (Growing.tableWord hS κ F)).getD 1 [])
      ((List.ofFn x).map Fin.val) κ = 0 := by
  cases κ with
  | zero => omega
  | succ t =>
    have h := bp_out hS b t hb F x
    rw [he] at h
    simp only [Growing.tableWord, tableParse_word hS b t F, List.getD_cons_succ,
      List.getD_cons_zero]
    exact not_not.mp (of_decide_eq_false h)

variable (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)
variable (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ)

/-- **The run of `key` and `clear1` on the encoding with a query word.** -/
theorem seq_key_init (env : String → ℕ) (hG : Good C st) (hW : WideEnough C) (w : List Bool)
    (hw : w.length ≤ C.L) :
    Arch.Good nfNB (fun s' => ∃ G, s' = Eg C (zero1 C G) ++ s.prefixed ap ∧ KFits C G ∧
        (∀ c, c ∉ kW C → G c = qk C (fE C inst il st) w c) ∧
        G "r.al" = if kVok C w (fE C inst il st "r.xb") st.attr.isSome.toNat ≠ 0 then
          [C.Lsk % 2 ^ C.W] else [0])
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
        (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)) := by
  have hL : C.L < 2 ^ C.W := by unfold WideEnough at hW; omega
  have e := fun (x : String) (h1 : x ≠ "r.ql") (h2 : x ≠ "r.q") =>
    (show qk C (fE C inst il st) w x = fE C inst il st x by
      simp only [qk, Function.update_of_ne h1, Function.update_of_ne h2])
  have h := run_seq_key C A kA a s env _ (kfits_init C inst il st hG hW w) w hw hL
    (by simp only [qk, Function.update_of_ne (show "r.q" ≠ "r.ql" by decide),
      Function.update_self])
    (by simp only [qk, Function.update_self]) _
    ((e "r.sel" (by decide) (by decide)).trans (kfE_sel C inst il st))
    ((e "r.Z" (by decide) (by decide)).trans (kfE_Z C inst il st))
  rw [e "r.xb" (by decide) (by decide), e "r.Kn" (by decide) (by decide),
    e "r.zw" (by decide) (by decide), kfE_Kn, kfE_zw] at h
  exact h

/-- **The cases with the answer `[]`.** -/
theorem chan_zero (env : String → ℕ) (hG : Good C st) (hW : WideEnough C) (w : List Bool)
    (hw : w.length ≤ C.L) (st' : St C.κ) (hst : ∀ b, fE C inst il st' b = fE C inst il st b)
    (hv : kVok C w (fE C inst il st "r.xb") st.attr.isSome.toNat = 0)
    (p : PMF (List Bool × St C.κ)) (hp : p = PMF.pure ([], st')) :
    ∃ X : List Bool × St C.κ → PMF (Option Store),
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
          (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)).run = p.bind X ∧
      ∀ q ∈ p.support, ∀ o ∈ (X q).support,
        ∃ F, o = some (Eg C F ++ s.prefixed ap) ∧ Post C inst il q.1 q.2 F := by
  refine ⟨fun _ => (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
    (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)).run, by rw [hp, PMF.pure_bind], ?_⟩
  intro q hq o ho
  rw [hp, PMF.support_pure, Set.mem_singleton_iff] at hq
  subst hq
  obtain ⟨v, rfl, G, rfl, hGf, hk, hal⟩ :=
    good_support (seq_key_init C A kA a s inst il st env hG hW w hw) o ho
  simp only [hv, ne_eq, not_true_eq_false, ite_false] at hal
  refine ⟨zero1 C G, rfl, post_zero C inst il st w st' hst G hGf hk ?_⟩
  rw [hal, show qk C (fE C inst il st) w "r.zw" = fE C inst il st "r.zw" by
    simp only [qk, Function.update_of_ne (show "r.zw" ≠ "r.ql" by decide),
      Function.update_of_ne (show "r.zw" ≠ "r.q" by decide)], kfE_zw]

/-! ### The length of the answers -/

/-- The constants with the width `W'`. -/
abbrev withW (W' : ℕ) : Consts := { C with W := W' }

theorem withW_L (W' : ℕ) : (withW C W').L = C.L := rfl
theorem withW_W (W' : ℕ) : (withW C W').W = W' := rfl
theorem withW_κ (W' : ℕ) : (withW C W').κ = C.κ := rfl
theorem withW_Nx (W' : ℕ) : (withW C W').Nx = C.Nx := by
  have h1 : (withW C W').S = C.S := rfl
  have h2 : (withW C W').κ = C.κ := rfl
  unfold Consts.Nx Consts.nRes Consts.nB Consts.D; rw [h1, h2]
theorem withW_inpLen (W' : ℕ) : (withW C W').inpLen = C.inpLen := by
  have h2 : (withW C W').κ = C.κ := rfl
  unfold Consts.inpLen Consts.inp; rw [h2]

theorem withW_Lsk (W' : ℕ) : (withW C W').Lsk = C.Lsk := by
  simp only [Consts.Lsk, oenv_Lsk, oenv_Lmpk, oenv_P, oenv_od, oenv_oAaut, oenv_oAin, oenv_oA0,
    oenv_oa, oenv_oH, oenv_BC, oenv_mb, oenv_N, oenv_e, oenv_b, oenv_S, oenv_K, oenv_u, oenv_J2,
    oenv_M4, oenv_C2, oenv_AD, oenv_KC, oenv_kL, oenv_kE, oenv_W, oenv_RB]

theorem withW_Lans (W' : ℕ) : (withW C W').Lans = C.Lans := by
  have h := withW_Lsk C W'
  simp only [Consts.Lans, oenv_Lans]
  simp only [Consts.Lsk] at h
  rw [h]
  simp only [oenv_Lct, oenv_Cc, oenv_ccm, oenv_cc0, oenv_cci, oenv_ccb, oenv_cca, oenv_ch,
    oenv_CD, oenv_BC, oenv_mb, oenv_N, oenv_e, oenv_b, oenv_S, oenv_K, oenv_u, oenv_J2,
    oenv_C2, oenv_RB]

theorem eq_of_Eg {C : Consts} {F G : String → List ℕ} {P : Store} (h : Eg C F ++ P = Eg C G ++ P)
    {b : String} (hb : b ∈ ownNames C) : F b = G b := by
  have := congrArg (List.lookup b) h
  rw [lookup_Eg C F P hb, lookup_Eg C G P hb] at this
  simpa using congrArg Array.toList (Option.some.inj this)

include A kA a il s in
/-- **The answers of `KeyLaw` fit `Lans`.** -/
theorem ans_len (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool))
    (hK : KeyLaw S hS keyW) (hC : C.S = S) (env : String → ℕ)
    (σ : Growing.Attribute C.κ × List Bool) (Cd : (PC S C.κ hS).Desc)
    (hκ : 1 ≤ C.κ) (hW : WideEnough C) (hG : Good C st) (hsec : st.sec = some σ)
    (he : (PC S C.κ hS).eval Cd σ.1 = false) (hlen : (bits Cd).length ≤ C.L)
    (ans : List Bool) (hans : ans ∈ (keyW C.κ (view S C.κ (hC ▸ inst) σ).1 Cd).support) :
    ans.length ≤ C.Lans := by
  subst hC
  obtain ⟨W', hW'⟩ : ∃ W', W' = C.W + ans.length + C.Lsk := ⟨_, rfl⟩
  have hpow : 2 ^ C.W ≤ 2 ^ W' := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hWE : WideEnough (withW C W') := by
    unfold WideEnough at hW ⊢
    rw [withW_L, withW_Lans, withW_Nx, withW_inpLen, withW_κ, withW_W]; omega
  have e := hK (withW C W') rfl A kA a inst il env st s σ Cd hκ hWE hG hsec he hlen
  have hmem : some (withAns (withW C W') ans (encS (withW C W') inst il st s)) ∈
      (Node.run (rcircuit (withW C W') A kA a) kA HB
        (.seq [ownNode (withW C W') "key", clear1 (withW C W')]) env
        (withQuery (withW C W') (bits Cd) (encS (withW C W') inst il st s))).run.support := by
    rw [e]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨ans, hans, rfl⟩
  rw [encS_eq, withQuery_Eg] at hmem
  obtain ⟨v, hv, G, rfl, -, -, hal⟩ :=
    good_support (seq_key_init (withW C W') A kA a s inst il st env hG hWE (bits Cd) hlen) _ hmem
  rw [withAns_Eg] at hv
  have h1 := eq_of_Eg (Option.some.inj hv) (b := "r.al") (mem_al (withW C W'))
  have hz : zero1 (withW C W') G "r.al" = G "r.al" := by
    simp only [zero1, kclr1_eq, show "r.al" ∉ kclrL by decide, if_false]
  rw [hz, hal] at h1
  simp only [ansU, Function.update_self] at h1
  have hlt : ans.length < 2 ^ W' :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hLsk : C.Lsk < 2 ^ W' :=
    lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hLans : C.Lsk ≤ C.Lans := by simp only [Consts.Lans, Consts.Lsk, oenv_Lans]; omega
  rw [withW_Lsk] at h1
  split_ifs at h1 with hc
  · have := List.singleton_inj.mp h1
    rw [Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hLsk] at this
    omega
  · have := List.singleton_inj.mp h1
    rw [Nat.mod_eq_of_lt hlt] at this
    omega

/-! ### The channel -/

/-- **Channel `1` (`key`) has the law of the experiment's oracle on key queries.** -/
theorem chanOK_key (S : ℕ) (hS : 0 < S)
    (keyW : ∀ κ, MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) :
    ChanOK S hS keyW 1 := by
  intro C hC A kA a inst il env st s w hκ hW hG hK hw
  subst hC
  have hca : chanAlg ((1 : Fin 3).val) = "key" := rfl
  rw [hca]
  rcases hat : st.attr with _ | x
  · refine chan_zero C A kA a s inst il st env hG hW w hw st (fun _ => rfl) ?_ _ ?_
    · simp [kVok, vokV, hat]
    · simp [oracleR, PE.selectOp, PE.keyGenOp, hat]
  · obtain ⟨σ, hsc⟩ : ∃ σ, st.sec = some σ := by
      have := hG.1
      rw [hat] at this
      cases h : st.sec with
      | none => rw [h] at this; simp at this
      | some σ => exact ⟨σ, rfl⟩
    have hx : x = σ.1 := by
      have := (hG.2 σ hsc).1
      rw [hat] at this
      exact Option.some.inj this
    subst hx
    have hxb : fE C inst il st "r.xb" = (List.ofFn σ.1).map Fin.val := by
      rw [kfE_xb, hsc]; rfl
    rcases hfb : (fromBits w : Option (PC C.S C.κ hS).Desc) with _ | Cd
    · refine chan_zero C A kA a s inst il st env hG hW w hw st (fun _ => rfl) ?_ _ ?_
      · have htp : tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w = 0 := by
          rw [oenv_S, oenv_kk]
          refine tpOk_nt hS fun ⟨F, hF⟩ => ?_
          have : (fromBits w : Option (PC C.S C.κ hS).Desc) = some F :=
            HasBits.fromBits_eq_some.mpr hF
          rw [hfb] at this
          cases this
        simp only [kVok, htp, vokV]
        split_ifs <;> omega
      · simp [oracleR, PE.selectOp, PE.keyGenOp, hat, hsc, specC, authOf, keyOf, hfb]
    · have hbits : bits Cd = w := HasBits.fromBits_eq_some.mp hfb
      by_cases he : (PC C.S C.κ hS).eval Cd σ.1 = true
      · refine chan_zero C A kA a s inst il st env hG hW w hw { st with bad := true }
          (fun _ => rfl) ?_ _ ?_
        · have hb : C.S * 256 ≤ 2 ^ C.oenv "b" := by
            rw [oenv_b, oenv_S]; exact Nat.le_pow_clog (by norm_num) _
          have hout : Growing.output hS C.κ Cd σ.1 = false := by
            have h' : (!Growing.output hS C.κ Cd σ.1) = true := he
            simpa using h'
          have hb0 := bp_zero hS (C.oenv "b") hb hκ Cd σ.1 hout
          have hw' : Growing.tableWord hS C.κ Cd = w := hbits
          rw [hw'] at hb0
          simp only [kVok, hxb, oenv_S, oenv_kk, hb0, vokV]
          simp
        · simp [oracleR, PE.selectOp, PE.keyGenOp, hat, hsc, specC, authOf, hfb, he]
      · have he' : (PC C.S C.κ hS).eval Cd σ.1 = false := by simpa using he
        have hlen : (bits Cd).length ≤ C.L := hbits ▸ hw
        have e := hK C rfl A kA a inst il env st s σ Cd hκ hW hG hsc he' hlen
        rw [hbits, encS_eq, withQuery_Eg] at e
        have hor : oracleR (specC C.S C.κ hS (keyW C.κ) inst) (1, w) st =
            (keyW C.κ (view C.S C.κ inst σ).1 Cd).map fun sk => (sk, st) := by
          simp [oracleR, PE.selectOp, PE.keyGenOp, hat, hsc, specC, authOf, keyOf, hfb, he']
        refine ⟨fun q => PMF.pure (some (Eg C (ansU C (fE C inst il st) q.1) ++ s.prefixed ap)),
          ?_, ?_⟩
        · rw [e, hor]
          simp only [PMF.map, PMF.bind_bind, PMF.pure_bind, Function.comp_def, encS_eq,
            withAns_Eg]
        · intro q hq o ho
          rw [hor, PMF.support_map] at hq
          obtain ⟨ans, hans, rfl⟩ := hq
          rw [PMF.support_pure, Set.mem_singleton_iff] at ho
          subst ho
          exact ⟨_, rfl, key_post_ans C inst il st ans (ans_len C A kA a s inst il st C.S hS keyW hK
            rfl env σ Cd hκ hW hG hsc he' hlen ans hans)⟩

end AdvancedCryptography.ExpLUT.Red.Oracle

end
