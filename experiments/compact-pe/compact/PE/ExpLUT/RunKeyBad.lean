import PE.ExpLUT.RunDecBad
import PE.ExpLUT.RunShortDotSafe
import PE.ExpLUT.RunKeyGenTrapSafe

/-!
# Key generation on malformed inputs

`keyGenBadSpec : KeyGenBadSpec`. The parsing of `keyGen` (`keyHead`) ends with `vok = 0` when the
public-key field is missing or has the wrong length, or the predicate word is not a table word
(`key_head_bad`); the computation (`keyMid`) cannot fail and never writes `vok`; the masking
(`keyEnd`) then outputs a zero key word with the length `1`, whose word is the empty tuple.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib
open AdvancedCryptography.PE.BranchingProgram

/-- The bit after two masks: zero if one of the masks or the bit is zero. -/
theorem sel2_eq_zero {a b v : ℕ} (h : a = 0 ∨ b = 0 ∨ v = 0) :
    (if b ≠ 0 then (if a ≠ 0 then v else a) else b) = 0 := by
  rcases h with h | h | h <;> simp [h] <;> split_ifs <;> omega

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **The parsing of a malformed input ends with `vok = 0`.** -/
theorem key_head_bad (x : List Bool) {s0 : Store} (hs0 : Fits (explutCircuit S) κ (envG S κ) s0)
    (hkin : s0.lookup "kin" = some (chunks (envG S κ "Kin") 1 x).toArray)
    (hklen : s0.lookup "klen" =
      some #[min x.length (envG S κ "Kin" * 1) % 2 ^ envG S κ "Wl"])
    (hbad : ∃ u w, x = encodeTuple [given κ, u, w] ∧
      (u.length = envG S κ "Lmsk" → tpOk (envG S κ "S") (envG S κ "b") κ w = 0)) :
    Good NF (fun s => Fits (explutCircuit S) κ (envG S κ) s ∧ s.lookup "vok" = some #[0])
      (Node.runAll (explutCircuit S) κ H keyHead (envG S κ) s0) := by
  have hall := safe_keyHead S κ
  simp only [keyHead, SafeAll] at hall
  obtain ⟨h1, h2, h3, hcp, hfr, hco, h4, h5, h6, h7, -⟩ := hall
  simp only [keyHead, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  obtain ⟨aS, haS, hzS⟩ := size_of_fits S κ hs0 (bufsf_wM S)
  obtain ⟨aO, haO, hzO⟩ := size_of_fits S κ hs0 (bufsf_fok S)
  have hw0 := ShortRead.initial (envG S κ "Kin") x
  refine good_bind NF (ShortRead.read_step S κ H NF hc h1 hs0 (by decide)
    hkin hw0 (by simp) (i := 2 * envG S κ "Lg" + 1) rfl
    (by rw [env_Kin]; omega) haO hzO haS hzS) fun s1 ⟨hs1, hk1, hwM1, hfok1⟩ => ?_
  -- `Pack`, `Pack`
  refine good_bind NF (good_call (explutCircuit S) κ H NF hc h2 hs1) fun s2 ⟨hs2, hk2⟩ => ?_
  refine good_bind NF (good_call (explutCircuit S) κ H NF hc h3 hs2) fun s3 ⟨hs3, hk3⟩ => ?_
  have hkin3 : s3.lookup "kin" = some (chunks (envG S κ "Kin") 1 x).toArray := by
    rw [hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hkin]
  have hcap : 2 * (envG S κ "W" * envG S κ "b") + 1 +
      (2 * envG S κ "Lt" + 1) ≤ (envG S κ "Kin") := by
    have := ShortRead.pad_le S κ
    rw [env_Kin,env_Lmsk]
    omega
  refine ShortRead.shift_step S κ H NF hc hcp hfr hs3 hkin3 hw0 (by simp)
    (i := 2 * envG S κ "Lg" + 2 * envG S κ "Lmsk" + 2) rfl
    (k := 2 * envG S κ "Lt" + 1) rfl
    (by rw [env_Kin]; omega) hcap (fun sa hsa hka p hp y hy hyz hv => ?_)
  refine good_bind NF (ShortRead.set_length S κ H NF hc hco hsa
    (lt_two_pow_Wl S κ _ (by rw [env_Din]; omega)))
    fun sb ⟨hsb,hkb,hfl⟩ => ?_
  have hyb := (hkb "kin" (by decide)).trans hy
  have hbound : 2 * p.length + 1 + (2 * envG S κ "Lt" + 1) ≤ y.size := by
    rw [hyz,hp]; exact hcap
  refine good_bind NF (ShortRead.field_step S κ H NF hc h4 hsb hyb hv
    (by omega) hbound hfl) fun s4 ⟨hs4, hk4, hwT4, hflen4, htok4⟩ => ?_
  -- `TableParse`
  obtain ⟨aV, haV, hzV⟩ := size_of_fits S κ hs4 (bufsf_vok S)
  refine good_bind NF (table_step S κ H NF hc h5 hs4 hwT4 (by rw [List.size_toArray, length_fieldOut0])
    hflen4 (by rw [List.size_toArray, length_fieldOut1]) haV hzV) fun s5 ⟨hs5, hk5, hvok5⟩ => ?_
  -- the selections
  have hfok5 := (hk5 "fok" (by decide)).trans ((hk4 "fok" (by decide)).trans
    ((hkb "fok" (by decide)).trans ((hka "fok" (by decide)).trans
      ((hk3 "fok" (by decide)).trans ((hk2 "fok" (by decide)).trans hfok1)))))
  refine good_bind NF (select_step S κ H NF hc h6 hs5 hvok5 hfok5 hvok5 hfok5)
    fun s6 ⟨hs6, hk6, hvok6⟩ => ?_
  have htok6 := (hk6 "tok" (by decide)).trans ((hk5 "tok" (by decide)).trans htok4)
  refine good_mono NF ?_ (select_step S κ H NF hc h7 hs6 hvok6 htok6 hvok6 htok6)
  rintro s7 ⟨hs7, -, hv7⟩
  refine ⟨hs7, hv7.trans ?_⟩
  apply congrArg (fun v => some #[v])
  apply sel2_eq_zero
  obtain ⟨u,w,rfl,hbad⟩ := hbad
  rw [ShortRead.after_given]
  by_cases hu : u.length = envG S κ "Lmsk"
  · simp only [ShortRead.after_key _ _ hu]
    generalize hq : ShortRead.extract (envG S κ "Lt")
      (frameBits p ++ (frameBits w ++ ShortRead.padded (envG S κ "Kin") (encodeTuple []))) = q
    right
    cases q with
    | none => left; rfl
    | some f =>
      right
      have eq := ShortRead.table_inv hq
      subst f
      rw [tableWord_of_field (field?_length_le hq) (Lt_lt S κ)]
      exact hbad hu
  · left
    by_contra h
    exact hu (ShortRead.cut_len (by simp only [ShortRead.padded, List.length_append,
      List.length_replicate,env_Kin]; omega) h)

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
set_option maxHeartbeats 4000000 in
/-- The computation of `keyGen` with the `VecMat` tensor rows is safe. -/
theorem safe_keyMidV : SafeAll (explutCircuit S) κ keyMidV (envG S κ) := by
  simp only [keyMidV, KGC2.applyTrap, KGC2.Words.applyTrapW, KGC2.Words.trapRowW, KGC2.rowRef,
    KGC2.addRows, KGC2.addRow, KGC2.boxRows, KGC2.boxRow, KGC2.keyRowRef]
  generalize hT : KGC2.Words.trapTermW = T
  sf_safe_trap

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
set_option maxHeartbeats 1000000 in
/-- The computation of `keyGen` is safe: `keyMid` differs from `keyMidV` only in the two tensor
rows of the evaluation, whose short versions are safe where the `VecMat` ones are
(`ShortDot.safe_tensorRowsS_of`). -/
theorem safe_keyMid : SafeAll (explutCircuit S) κ keyMid (envG S κ) := by
  have h := safe_keyMidV S κ
  unfold keyMidV at h
  unfold keyMid
  obtain ⟨h0, h1, h2, h3, h4, h5, hrest⟩ := h
  refine ⟨h0, h1, h2, h3, h4, ?_, hrest⟩
  obtain ⟨nb, hl⟩ := h5
  refine ⟨nb, fun i hi => ?_⟩
  obtain ⟨g1, g2, g3, ⟨nbt, gt⟩, g5, g6, -⟩ := hl i hi
  refine ⟨g1, ShortDot.safe_tensorRowsS_of g2 (ShortDot.noBufVar_zi S) (ShortDot.noBufVar_ci S)
    (ShortDot.noBufVar_cj S) (bufsf_Ak S) (by simpa [bindVar] using ShortDot.scratch_envG S κ)
    (by intro r c i' j; simp [Index.eval, Size.eval, bindVar]), g3, ⟨nbt, fun t ht => ?_⟩, g5, g6,
    trivial⟩
  obtain ⟨nbj, gj⟩ := gt t ht
  refine ⟨nbj, fun j hj => ?_⟩
  obtain ⟨a1, a2, a3, a4, a5, -⟩ := gj j hj
  exact ⟨a1, a2, ShortDot.safe_tensorRowsS_of a3 (ShortDot.noBufVar_zi S) (ShortDot.noBufVar_ci S)
    (ShortDot.noBufVar_cj S) (bufsf_Ak S) (by simpa [bindVar] using ShortDot.scratch_envG S κ)
    (by intro r c i' j'; simp [Index.eval, Size.eval, bindVar]), a4, a5, trivial⟩

/-- The size `2 x + 1`, evaluated (for any environment, so that no size is unfolded). -/
theorem size_eval_2x1 (κ : ℕ) (env : String → ℕ) (x : String) :
    Size.eval κ env (.add (.mul 2 (.var x)) 1) = 2 * env x + 1 := rfl

theorem size_eval_var' (κ : ℕ) (env : String → ℕ) (x : String) :
    Size.eval κ env (.var x) = env x := rfl

/-- The reads of `Mask⟨n, 1⟩` (for any `n`, so that no size is unfolded). -/
theorem mask_reads (κ : ℕ) (s : Store) (env : String → ℕ) (r1 r2 : Ref) (n : ℕ) :
    (Mask.inputs.zip [r1, r2]).map (fun q =>
      rdRef κ s env q.2 (q.1.count.eval 0 (Mask.env [n, 1]))) = [rdRef κ s env r1 1, rdRef κ s env r2 n] := by
  simp only [Mask, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
    Size.eval, Component.env, lookup_cons_ite]
  simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]

theorem mask_meaning_zero (n w : ℕ) (x : List ℕ) (cs : List Bool) :
    Mask.meaning [n, w] [[0], x] cs = [zeros n] := rfl

/-- A constant into a one-element buffer. -/
theorem const_val {s s' : Store} {b : String} {w c : ℕ} {cs : List Bool}
    (hval : ∀ q ∈ [({ buf := b } : Ref)].zip (Const.meaning [w, c] [] cs),
      ∃ a, s.lookup q.1.buf = some a ∧ s'.lookup q.1.buf = some (wr a (q.1.idx.eval κ (envG S κ)) q.2))
    {a : Array ℕ} (ha : s.lookup b = some a) (hz : a.size = 1) :
    s'.lookup b = some #[c % 2 ^ w] := by
  have hm : Const.meaning [w, c] [] cs = [[c % 2 ^ w]] := rfl
  rw [hm] at hval
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval
  exact lookup_full hval ha (by simp [hz])

include hc in
/-- **The masking of `keyGen`** with `vok = 0`: a zero key with the length `1`. -/
theorem key_end_bad {s : Store} (hs : Fits (explutCircuit S) κ (envG S κ) s)
    (hv : s.lookup "vok" = some #[0]) :
    Good NF (fun s' => s'.lookup "kout" = some (zeros (2 * envG S κ "Lsk" + 1)).toArray ∧
        s'.lookup "klo" = some #[1 % 2 ^ envG S κ "Wl"])
      (Node.runAll (explutCircuit S) κ H keyEnd (envG S κ) s) := by
  have hall : SafeAll (explutCircuit S) κ keyEnd (envG S κ) := by simp only [keyEnd]; sf_safe
  simp only [keyEnd, SafeAll] at hall
  obtain ⟨h1, h2, h3, h4, -⟩ := hall
  simp only [keyEnd, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  obtain ⟨aK, haK, hzK⟩ := size_of_fits S κ hs (bufsf_kout S)
  have hzK1 : aK.size = 2 * envG S κ "Lsk" + 1 := hzK.trans (size_eval_2x1 κ (envG S κ) "Lsk")
  -- `Mask`
  refine good_bind NF (good_call_vals (explutCircuit S) κ H NF hc h1 hs (by decide))
    fun s1 ⟨hs1, hk1, cs, hval⟩ => ?_
  have hko1 : s1.lookup "kout" = some (zeros (2 * envG S κ "Lsk" + 1)).toArray := by
    have hpv : ([.add (.mul 2 "Lsk") 1, 1] : List Size).map (·.eval κ (envG S κ)) =
        [2 * envG S κ "Lsk" + 1, 1] := by
      rw [List.map_cons, List.map_cons, List.map_nil, size_eval_2x1]; rfl
    rw [hpv, mask_reads, rdRef_full (c := 1) hv rfl, rdRef_full haK hzK1, mask_meaning_zero] at hval
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval
    exact lookup_full hval haK (by simp [hzK1, zeros])
  have hv1 : s1.lookup "vok" = some #[0] := (hk1 "vok" (by decide)).trans hv
  -- `Const`, `Const`
  obtain ⟨aL, haL, hzL⟩ := size_of_fits S κ hs1 (bufsf_klo S)
  refine good_bind NF (good_call_vals (explutCircuit S) κ H NF hc h2 hs1 (by decide))
    fun s2 ⟨hs2, hk2, cs2, hval2⟩ => ?_
  have hpv2 : (["Wl", .add (.mul 2 "Lsk") 1] : List Size).map (·.eval κ (envG S κ)) =
      [envG S κ "Wl", 2 * envG S κ "Lsk" + 1] := by
    rw [List.map_cons, List.map_cons, List.map_nil, size_eval_2x1, size_eval_var']
  rw [hpv2] at hval2
  have hlo2 := const_val S κ hval2 haL (by simpa [Size.eval] using hzL)
  obtain ⟨aF, haF, hzF⟩ := size_of_fits S κ hs2 (bufsf_flen S)
  refine good_bind NF (good_call_vals (explutCircuit S) κ H NF hc h3 hs2 (by decide))
    fun s3 ⟨hs3, hk3, cs3, hval3⟩ => ?_
  have hpv3 : (["Wl", 1] : List Size).map (·.eval κ (envG S κ)) = [envG S κ "Wl", 1] := by
    rw [List.map_cons, List.map_cons, List.map_nil, size_eval_var']; rfl
  rw [hpv3] at hval3
  have hfl3 := const_val S κ hval3 haF (by simpa [Size.eval] using hzF)
  have hlo3 : s3.lookup "klo" = some #[(2 * envG S κ "Lsk" + 1) % 2 ^ envG S κ "Wl"] :=
    (hk3 "klo" (by decide)).trans hlo2
  have hv3 : s3.lookup "vok" = some #[0] :=
    (hk3 "vok" (by decide)).trans ((hk2 "vok" (by decide)).trans hv1)
  -- the selection
  refine good_mono NF ?_ (select_step S κ H NF hc h4 hs3 hlo3 hv3 hlo3 hfl3)
  rintro s4 ⟨-, hk4, hlo4⟩
  refine ⟨?_, by rwa [if_neg (not_not.mpr rfl)] at hlo4⟩
  rw [hk4 "kout" (by decide), hk3 "kout" (by decide), hk2 "kout" (by decide), hko1]

include hc in
/-- **The body of `keyGen` on a malformed input.** -/
theorem key_body_bad (x : List Bool) {s0 : Store} (hs0 : Fits (explutCircuit S) κ (envG S κ) s0)
    (hkin : s0.lookup "kin" = some (chunks (envG S κ "Kin") 1 x).toArray)
    (hklen : s0.lookup "klen" =
      some #[min x.length (envG S κ "Kin" * 1) % 2 ^ envG S κ "Wl"])
    (hbad : ∃ u w, x = encodeTuple [given κ, u, w] ∧
      (u.length = envG S κ "Lmsk" → tpOk (envG S κ "S") (envG S κ "b") κ w = 0)) :
    Good NF (fun s' => s'.lookup "kout" = some (zeros (2 * envG S κ "Lsk" + 1)).toArray ∧
        s'.lookup "klo" = some #[1 % 2 ^ envG S κ "Wl"])
      (Node.run (explutCircuit S) κ H (.seq (keyHead ++ keyMid ++ keyEnd)) (envG S κ) s0) := by
  rw [Node.run_seq, Node.runAll_append, Node.runAll_append, bind_assoc]
  refine good_bind NF (key_head_bad S κ H NF hc x hs0 hkin hklen hbad) fun s1 ⟨hs1, hv1⟩ => ?_
  refine good_bind NF (safe_runAll (explutCircuit S) κ H NF hc keyMid _ s1 (safe_keyMid S κ) hs1)
    fun s2 ⟨hs2, hk2⟩ => ?_
  exact key_end_bad S κ H NF hc hs2 ((hk2 "vok" (by decide)).trans hv1)

end Run

/-! ### The program -/

theorem shapes_keyIn (S κ : ℕ) : Program.shapes (explutCircuit S) κ ["kin", "klen"] =
    [(envG S κ "Kin", 1), (1, envG S κ "Wl")] := by
  rw [Program.shapes_eq, List.map_cons, List.map_cons, List.map_nil, bufsf_kin, bufsf_klen]; rfl

theorem shapes_keyOut (S κ : ℕ) : Program.shapes (explutCircuit S) κ ["kout", "klo"] =
    [(2 * envG S κ "Lsk" + 1, 1), (1, envG S κ "Wl")] := by
  rw [Program.shapes_eq, List.map_cons, List.map_cons, List.map_nil, bufsf_kout, bufsf_klo]; rfl

theorem one_mod_two_pow {w : ℕ} (hw : 0 < w) : 1 % 2 ^ w = 1 :=
  Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))

theorem encodeTuple_nil_word : encodeTuple [[]] = [false] := by decide

/-- The word of a zero key with the length `1`. -/
theorem wordOf_key_bad (n w : ℕ) :
    Program.wordOf [(zeros (n + 1), 1), ([1], w)] = encodeTuple [[]] := by
  rw [encodeTuple_nil_word]
  simp only [Program.wordOf, zeros, List.replicate_succ, List.flatMap_cons]
  rw [show Circuit.Component.bitsBE 1 0 = [false] from rfl]
  rfl

/-- **`keyGen` on a malformed input word** outputs the empty tuple. -/
theorem key_run_bad (S κ : ℕ) (x : List Bool)
    (hbad : ∃ u w, x = encodeTuple [given κ, u, w] ∧
      (u.length = envG S κ "Lmsk" → tpOk (envG S κ "S") (envG S κ "b") κ w = 0)) :
    (⟨explutCircuit S, "keyGen", κ⟩ : Program).run x = PMF.pure (encodeTuple [[]]) := by
  obtain ⟨a, halg, hin, hout, hbody⟩ := algorithm?_keyGen S
  have hw : Program.wordIn (Program.shapes (explutCircuit S) κ a.inputs) x =
      [chunks (envG S κ "Kin") 1 x, [min x.length (envG S κ "Kin" * 1) % 2 ^ envG S κ "Wl"]] := by
    rw [hin, shapes_keyIn, wordIn_two]
  have hfit : (explutCircuit S).inputsFit κ a.inputs
      ((Program.wordIn (Program.shapes (explutCircuit S) κ a.inputs) x).map List.toArray) = true := by
    rw [hw, hin]
    simp only [Implementation.inputsFit, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, bufsf_kin, bufsf_klen, Bool.and_true]
    simp only [List.size_toArray, length_chunks, List.toList_toArray, Size.eval, beq_self_eq_true,
      Bool.true_and, all_chunks, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]
    rw [Bool.and_eq_true]
    exact ⟨all_chunks _ _ _, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  rw [program_run_eq_pure halg x (by rw [hw, hin]; rfl) hfit
    [(zeros (2 * envG S κ "Lsk" + 1)).toArray, #[1 % 2 ^ envG S κ "Wl"]]]
  · refine congrArg PMF.pure ?_
    rw [hout, shapes_keyOut, one_mod_two_pow (by rw [env_Wl]; omega)]
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
      List.toList_toArray]
    exact wordOf_key_bad (2 * envG S κ "Lsk") (envG S κ "Wl")
  rw [hbody, hw, hin]
  simp only [List.map_cons, List.map_nil]
  have hs0 := fits_initStore (explutCircuit S) κ _ _ hfit
  rw [hw, hin] at hs0
  simp only [List.map_cons, List.map_nil] at hs0
  refine good_mono _ (fun s h => ?_) (key_body_bad S κ Program.handler (nfOpt 0) nfOpt_coins x hs0
    (initStore_two_fst S κ _ _ (by decide) (by rw [bufsf_kin]; rfl))
    (initStore_two_snd S κ _ _ (by rw [bufsf_klen]; rfl)) hbad)
  rw [hout]
  simp [Store.get, h.1, h.2]

/-- **`KeyGenBadSpec`.** -/
theorem keyGenBadSpec : KeyGenBadSpec := by
  intro κ msg w hbad
  refine key_run_bad Sw κ _ ⟨msg, w, rfl, fun hu => ?_⟩
  rcases hbad with h | h | h
  · subst κ; exact tpOk_zero _ _ _
  · exact tpOk_not_table h
  · exact (h hu).elim

end AdvancedCryptography.ExpLUT.Arch
