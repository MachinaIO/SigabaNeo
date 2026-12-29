import PE.ExpLUT.RunHeadSafe
import PE.ExpLUT.RunDecShortSafe

/-!
# Decryption of malformed inputs

`decBadSpec : DecBadSpec`. The parsing of `dec` (`decHead`) ends with the bit `vok = 0` when a
field of the input tuple is missing or has the wrong length, or the predicate word is not a table
word (`dec_head_bad`); the computation (`decMid`) cannot fail and never writes `vok`
(`safe_runAll`); the masking (`decEnd`) then outputs the framed bit `0`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib
open AdvancedCryptography.PE.BranchingProgram

/-! ### Sizes of words -/

theorem lt_two_pow_Wl (S κ n : ℕ)
    (h : n ≤ envG S κ "Ein" + envG S κ "Kin" + envG S κ "Din") : n < 2 ^ envG S κ "Wl" := by
  rw [env_Wl, Nat.pow_succ]
  have := Nat.le_pow_clog (by norm_num : 1 < 2) (envG S κ "Ein" + envG S κ "Kin" + envG S κ "Din")
  have h2 : 0 < 2 ^ Nat.clog 2 (envG S κ "Ein" + envG S κ "Kin" + envG S κ "Din") :=
    Nat.two_pow_pos _
  omega

theorem Din_lt (S κ : ℕ) : envG S κ "Din" < 2 ^ envG S κ "Wl" := lt_two_pow_Wl S κ _ (by omega)

theorem Kin_lt (S κ : ℕ) : envG S κ "Kin" < 2 ^ envG S κ "Wl" := lt_two_pow_Wl S κ _ (by omega)

theorem Lt_lt (S κ : ℕ) : envG S κ "Lt" < 2 ^ envG S κ "Wl" :=
  lt_two_pow_Wl S κ _ (by rw [env_Din]; omega)

theorem length_fieldOut0 (o : Option (List Bool)) (M Wl : ℕ) :
    ((fieldOut o M Wl).getD 0 []).length = M := by
  cases o <;> simp [fieldOut, zeros]

theorem length_fieldOut1 (o : Option (List Bool)) (M Wl : ℕ) :
    ((fieldOut o M Wl).getD 1 []).length = 1 := by
  cases o <;> simp [fieldOut]

/-- The word `TableParse` reads after a `Field` call that found `f`. -/
theorem tableWord_of_field {M Wl : ℕ} {f : List Bool} (hf : f.length ≤ M) (hM : M < 2 ^ Wl) :
    (natsToBits (fit M ((fieldOut (some f) M Wl).getD 0 []).toArray.toList)).take
      (((fieldOut (some f) M Wl).getD 1 []).toArray.toList.headD 0) = f := by
  simp only [fieldOut, List.getD_cons_zero, List.getD_cons_succ, List.toList_toArray,
    List.headD_cons]
  exact tableWordRead M Wl f hf hM

theorem field?_length_le {n j M : ℕ} {w f : List Bool} (h : field? n j M 0 w = some f) :
    f.length ≤ M := by
  unfold field? at h
  split at h
  · simp only [Nat.zero_ne_one, ite_false, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨⟨-, -, h1⟩, rfl⟩ := h
    simpa using h1
  · simp at h

/-- The bit after three masks: zero if one of the masks or the bit is zero. -/
theorem sel3_eq_zero {a b c v : ℕ} (h : a = 0 ∨ b = 0 ∨ c = 0 ∨ v = 0) :
    (if c ≠ 0 then (if b ≠ 0 then (if a ≠ 0 then v else a) else b) else c) = 0 := by
  rcases h with h | h | h | h <;> simp [h] <;> split_ifs <;> omega

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **The parsing of a malformed input ends with `vok = 0`.** -/
theorem dec_head_bad (x : List Bool) {s0 : Store} (hs0 : Fits (explutCircuit S) κ (envG S κ) s0)
    (hdin : s0.lookup "din" = some (chunks (envG S κ "Din") 1 x).toArray)
    (hdlen : s0.lookup "dlen" =
      some #[min x.length (envG S κ "Din" * 1) % 2 ^ envG S κ "Wl"])
    (hbad : ∃ u w c, x = encodeTuple [given κ, u, w, c] ∧
      (u.length = envG S κ "Lsk" → c.length = envG S κ "Lct" → tpOk (envG S κ "S") (envG S κ "b") κ w = 0)) :
    Good NF (fun s => Fits (explutCircuit S) κ (envG S κ) s ∧ s.lookup "vok" = some #[0])
      (Node.runAll (explutCircuit S) κ H decHead (envG S κ) s0) := by
  have hall := safe_decHead S κ
  simp only [decHead, SafeAll] at hall
  obtain ⟨h1, h2, h3, hcp, hfr, hco, h4, h5, h6, h7, h8, h9, -⟩ := hall
  simp only [decHead, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  obtain ⟨aS, haS, hzS⟩ := size_of_fits S κ hs0 (bufsf_wS S)
  obtain ⟨aO, haO, hzO⟩ := size_of_fits S κ hs0 (bufsf_fok S)
  have hw0 := ShortRead.initial (envG S κ "Din") x
  refine good_bind NF (ShortRead.read_step S κ H NF hc h1 hs0 (by decide)
    hdin hw0 (by simp) (i := 2 * envG S κ "Lg" + 1) rfl
    (by rw [env_Din]; omega) haO hzO haS hzS) fun s1 ⟨hs1, hk1, hwS1, hfok1⟩ => ?_
  -- `Pack`, `Pack`
  refine good_bind NF (good_call (explutCircuit S) κ H NF hc h2 hs1) fun s2 ⟨hs2, hk2⟩ => ?_
  refine good_bind NF (good_call (explutCircuit S) κ H NF hc h3 hs2) fun s3 ⟨hs3, hk3⟩ => ?_
  have hdin3 : s3.lookup "din" = some (chunks (envG S κ "Din") 1 x).toArray := by
    rw [hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hdin]
  have hcap : 2 * (envG S κ "W" * envG S κ "b") + 1 +
      (2 * envG S κ "Lt" + 1 + (2 * envG S κ "Lct" + 1)) ≤ (envG S κ "Din") := by
    have := ShortRead.pad_le S κ
    rw [env_Din,env_Lsk]
    omega
  refine ShortRead.shift_step S κ H NF hc hcp hfr hs3 hdin3 hw0 (by simp)
    (i := 2 * envG S κ "Lg" + 2 * envG S κ "Lsk" + 2) rfl
    (k := 2 * envG S κ "Lt" + 1 + (2 * envG S κ "Lct" + 1)) rfl
    (by rw [env_Din]; omega) hcap (fun sa hsa hka p hp y hy hyz hv => ?_)
  refine good_bind NF (ShortRead.set_length S κ H NF hc hco hsa
    (lt_two_pow_Wl S κ _ (by rw [env_Din]; omega)))
    fun sb ⟨hsb,hkb,hfl⟩ => ?_
  have hyb := (hkb "din" (by decide)).trans hy
  have hbound : 2 * p.length + 1 + (2 * envG S κ "Lt" + 1 + (2 * envG S κ "Lct" + 1)) ≤ y.size := by
    rw [hyz,hp]; exact hcap
  refine good_bind NF (ShortRead.field_step S κ H NF hc h4 hsb hyb hv
    (by omega) hbound hfl) fun s4 ⟨hs4, hk4, hwT4, hflen4, htok4⟩ => ?_
  -- `TableParse`
  obtain ⟨aV, haV, hzV⟩ := size_of_fits S κ hs4 (bufsf_vok S)
  refine good_bind NF (table_step S κ H NF hc h5 hs4 hwT4 (by rw [List.size_toArray, length_fieldOut0]) hflen4
    (by rw [List.size_toArray, length_fieldOut1]) haV hzV) fun s5 ⟨hs5, hk5, hvok5⟩ => ?_
  -- the selections and the ciphertext frame
  have hfok5 := (hk5 "fok" (by decide)).trans ((hk4 "fok" (by decide)).trans
    ((hkb "fok" (by decide)).trans ((hka "fok" (by decide)).trans
      ((hk3 "fok" (by decide)).trans ((hk2 "fok" (by decide)).trans hfok1)))))
  refine good_bind NF (select_step S κ H NF hc h6 hs5 hvok5 hfok5 hvok5 hfok5)
    fun s6 ⟨hs6, hk6, hvok6⟩ => ?_
  have htok6 := (hk6 "tok" (by decide)).trans ((hk5 "tok" (by decide)).trans htok4)
  refine good_bind NF (select_step S κ H NF hc h7 hs6 hvok6 htok6 hvok6 htok6)
    fun s7 ⟨hs7, hk7, hvok7⟩ => ?_
  have hdin7 : s7.lookup "din" = some y := by
    rw [hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), hyb]
  obtain ⟨aC, haC, hzC⟩ := size_of_fits S κ hs7 (bufsf_wC S)
  obtain ⟨aO7, haO7, hzO7⟩ := size_of_fits S κ hs7 (bufsf_tok S)
  refine good_bind NF (ShortRead.read_step S κ H NF hc h8 hs7 (by decide)
    hdin7 hv hbound (i := 2 * envG S κ "Lt" + 2) rfl (by omega)
    haO7 hzO7 haC hzC) fun s8 ⟨hs8, hk8, hwC8, htok8⟩ => ?_
  have hvok8 := (hk8 "vok" (by decide)).trans hvok7
  refine good_mono NF ?_ (select_step S κ H NF hc h9 hs8 hvok8 htok8 hvok8 htok8)
  rintro s9 ⟨hs9, -, hv9⟩
  refine ⟨hs9, hv9.trans ?_⟩
  apply congrArg (fun v => some #[v])
  apply sel3_eq_zero
  obtain ⟨u,w,c,rfl,hbad⟩ := hbad
  rw [ShortRead.after_given]
  by_cases hu : u.length = envG S κ "Lsk"
  · simp only [ShortRead.after_key _ _ hu]
    generalize hq : ShortRead.extract (envG S κ "Lt")
      (frameBits p ++ (frameBits w ++ ShortRead.padded (envG S κ "Din") (encodeTuple [c]))) = q
    right
    cases q with
    | none => left; rfl
    | some f =>
      right
      have eq := ShortRead.table_inv hq
      subst f
      rw [tableWord_of_field (field?_length_le hq) (Lt_lt S κ)]
      by_cases ht : tpOk (envG S κ "S") (envG S κ "b") κ w = 0
      · exact Or.inr ht
      have hl := ShortRead.tp_len ht
      rw [← hp] at hl
      rw [ShortRead.after_table hl]
      left
      by_contra hc'
      exact ht (hbad hu (ShortRead.cut_len (by rw [List.length_replicate,env_Din]; omega) hc'))
  · left
    by_contra h
    exact hu (ShortRead.cut_len (by simp only [ShortRead.padded, List.length_append,
      List.length_replicate,env_Din]; omega) h)

include hc in
/-- **The masking of `dec`** with `vok = 0`: the framed bit `0`. -/
theorem dec_end_bad {s : Store} (hs : Fits (explutCircuit S) κ (envG S κ) s)
    (hv : s.lookup "vok" = some #[0]) :
    Good NF (fun s' => s'.lookup "dout" = some #[1, 0, 0])
      (Node.runAll (explutCircuit S) κ H decEnd (envG S κ) s) := by
  have hall : SafeAll (explutCircuit S) κ decEnd (envG S κ) := by simp only [decEnd]; sf_safe
  simp only [decEnd, SafeAll] at hall
  obtain ⟨h1, h2, -⟩ := hall
  simp only [decEnd, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  obtain ⟨aM, haM, hzM⟩ := size_of_fits S κ hs (bufsf_mu S)
  have hzM1 : aM.size = 1 := by simpa [Size.eval] using hzM
  refine good_bind NF (good_call_vals (explutCircuit S) κ H NF hc h1 hs (by decide))
    fun s1 ⟨hs1, _, cs, hval⟩ => ?_
  have hm : s1.lookup "mu" = some #[0] := by
    have hxs : (Mask.inputs.zip [({ buf := "vok" } : Ref), { buf := "mu" }]).map (fun q =>
        rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (Mask.env [1, 1]))) = [[0], aM.toList] := by
      simp only [Mask, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
        Size.eval, Component.env, lookup_cons_ite]
      simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
        rdRef_full (c := 1) hv rfl, rdRef_full (c := 1) haM hzM1]
    have hpv : ([1, 1] : List Size).map (·.eval κ (envG S κ)) = [1, 1] := rfl
    rw [hpv, hxs] at hval
    have hmean : Mask.meaning [1, 1] [[0], aM.toList] cs = [[0]] := rfl
    rw [hmean] at hval
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval
    exact lookup_full hval haM (by simpa using hzM)
  obtain ⟨aD, haD, hzD⟩ := size_of_fits S κ hs1 (bufsf_dout S)
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc h2 hs1 (by decide))
  rintro s2 ⟨-, -, cs', hval'⟩
  have hxs : (Frame.inputs.zip [({ buf := "mu" } : Ref)]).map (fun q =>
      rdRef κ s1 (envG S κ) q.2 (q.1.count.eval 0 (Frame.env [1]))) = [[0]] := by
    simp only [Frame, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
      rdRef_full (c := 1) hm rfl]
  have hpv : ([1] : List Size).map (·.eval κ (envG S κ)) = [1] := rfl
  rw [hpv, hxs] at hval'
  have hmean : Frame.meaning [1] [[0]] cs' = [[1, 0, 0]] := rfl
  rw [hmean] at hval'
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval'
  exact lookup_full hval' haD (by simpa [Size.eval] using hzD)

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
set_option maxHeartbeats 4000000 in
/-- The computation of `dec` is safe. -/
theorem safe_decMid : SafeAll (explutCircuit S) κ decMid (envG S κ) := by
  simp only [decMid, decDotBody]; sf_safe_short S κ

include hc in
/-- **The body of `dec` on a malformed input** ends with `dout` the framed bit `0`. -/
theorem dec_body_bad (x : List Bool) {s0 : Store} (hs0 : Fits (explutCircuit S) κ (envG S κ) s0)
    (hdin : s0.lookup "din" = some (chunks (envG S κ "Din") 1 x).toArray)
    (hdlen : s0.lookup "dlen" =
      some #[min x.length (envG S κ "Din" * 1) % 2 ^ envG S κ "Wl"])
    (hbad : ∃ u w c, x = encodeTuple [given κ, u, w, c] ∧
      (u.length = envG S κ "Lsk" → c.length = envG S κ "Lct" → tpOk (envG S κ "S") (envG S κ "b") κ w = 0)) :
    Good NF (fun s' => s'.lookup "dout" = some #[1, 0, 0])
      (Node.run (explutCircuit S) κ H (.seq (decHead ++ decMid ++ decEnd)) (envG S κ) s0) := by
  rw [Node.run_seq, Node.runAll_append, Node.runAll_append, bind_assoc]
  refine good_bind NF (dec_head_bad S κ H NF hc x hs0 hdin hdlen hbad) fun s1 ⟨hs1, hv1⟩ => ?_
  refine good_bind NF (safe_runAll (explutCircuit S) κ H NF hc decMid _ s1 (safe_decMid S κ) hs1)
    fun s2 ⟨hs2, hk2⟩ => ?_
  exact dec_end_bad S κ H NF hc hs2 ((hk2 "vok" (by decide)).trans hv1)

end Run

/-! ### The program -/

theorem shapes_dec (S κ : ℕ) : Program.shapes (explutCircuit S) κ ["din", "dlen"] =
    [(envG S κ "Din", 1), (1, envG S κ "Wl")] := by
  rw [Program.shapes_eq, List.map_cons, List.map_cons, List.map_nil, bufsf_din, bufsf_dlen]; rfl

theorem wordIn_two (n w l : ℕ) (x : List Bool) :
    Program.wordIn [(n, w), (1, l)] x = [chunks n w x, [min x.length (n * w) % 2 ^ l]] := rfl

theorem initStore_two_lookup (S κ : ℕ) {b1 b2 c : String} (x1 x2 : Array ℕ) (h1 : c ≠ b1) (h2 : c ≠ b2) :
    ((explutCircuit S).initStore κ [b1, b2] [x1, x2]).lookup c =
      ((explutCircuit S).buffer? c).map fun bf => Array.replicate (bf.length.eval κ (envG S κ)) 0 := by
  simp only [Implementation.initStore, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil]
  rw [lookup_put_ne' _ _ _ _ h2, lookup_put_ne' _ _ _ _ h1]
  exact lookup_initBuffers _ _ c

theorem initStore_two_fst (S κ : ℕ) {b1 b2 : String} (x1 x2 : Array ℕ) (h : b1 ≠ b2)
    (hb : ((explutCircuit S).buffer? b1).isSome) :
    ((explutCircuit S).initStore κ [b1, b2] [x1, x2]).lookup b1 = some x1 := by
  simp only [Implementation.initStore, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil]
  rw [lookup_put_ne' _ _ _ _ h]
  refine lookup_put_self' _ _ _ ?_
  rw [lookup_initBuffers]
  simpa using hb

theorem initStore_two_snd (S κ : ℕ) {b1 b2 : String} (x1 x2 : Array ℕ)
    (hb : ((explutCircuit S).buffer? b2).isSome) :
    ((explutCircuit S).initStore κ [b1, b2] [x1, x2]).lookup b2 = some x2 := by
  simp only [Implementation.initStore, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
    List.foldl_nil]
  refine lookup_put_self' _ _ _ (isSome_lookup_put _ _ _ _ ?_)
  rw [lookup_initBuffers]
  simpa using hb

/-- **`dec` on a malformed input word** outputs the bit `false`. -/
theorem dec_run_bad (S κ : ℕ) (x : List Bool)
    (hbad : ∃ u w c, x = encodeTuple [given κ, u, w, c] ∧
      (u.length = envG S κ "Lsk" → c.length = envG S κ "Lct" → tpOk (envG S κ "S") (envG S κ "b") κ w = 0)) :
    (⟨explutCircuit S, "dec", κ⟩ : Program).run x = PMF.pure (encodeTuple [[false]]) := by
  obtain ⟨a, halg, hin, hout, hbody⟩ := algorithm?_dec S
  have hw : Program.wordIn (Program.shapes (explutCircuit S) κ a.inputs) x =
      [chunks (envG S κ "Din") 1 x, [min x.length (envG S κ "Din" * 1) % 2 ^ envG S κ "Wl"]] := by
    rw [hin, shapes_dec, wordIn_two]
  have hfit : (explutCircuit S).inputsFit κ a.inputs
      ((Program.wordIn (Program.shapes (explutCircuit S) κ a.inputs) x).map List.toArray) = true := by
    rw [hw, hin]
    simp only [Implementation.inputsFit, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, bufsf_din, bufsf_dlen, Bool.and_true]
    simp only [List.size_toArray, length_chunks, List.toList_toArray, Size.eval, beq_self_eq_true,
      Bool.true_and, all_chunks, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]
    rw [Bool.and_eq_true]
    exact ⟨all_chunks _ _ _, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  rw [program_run_eq_pure halg x (by rw [hw, hin]; rfl) hfit [#[1, 0, 0]]]
  · rw [hout]; rfl
  rw [hbody, hw, hin]
  simp only [List.map_cons, List.map_nil]
  have hs0 := fits_initStore (explutCircuit S) κ _ _ hfit
  rw [hw, hin] at hs0
  simp only [List.map_cons, List.map_nil] at hs0
  refine good_mono _ (fun s h => ?_) (dec_body_bad S κ Program.handler (nfOpt 0) nfOpt_coins x hs0
    (initStore_two_fst S κ _ _ (by decide) (by rw [bufsf_din]; rfl))
    (initStore_two_snd S κ _ _ (by rw [bufsf_dlen]; rfl)) hbad)
  rw [hout]
  simp [Store.get, h]


/-! ### Malformed inputs -/

/-- A field of the right arity read from the prefix of a tuple, of the wrong length, is missing. -/
theorem field?_take_none {n j M D : ℕ} {ws : List (List Bool)} (hn : ws.length = n)
    (hl : (ws.getD j []).length ≠ M) : field? n j M 1 ((encodeTuple ws).take D) = none := by
  rcases h : field? n j M 1 ((encodeTuple ws).take D) with _ | f
  · rfl
  · obtain ⟨rfl, -, h3⟩ := field?_take_encodeTuple hn h
    exact absurd (by simpa using h3) hl

/-- The table bit of a word that is not a table word is `0`. -/
theorem tpOk_not_table {κ : ℕ} {w : List Bool}
    (hw : ¬ ∃ F : Growing.Program Sw κ, Growing.tableWord Growing.width_pos κ F = w) :
    tpOk (envG Sw κ "S") (envG Sw κ "b") κ w = 0 := by
  rw [env_S]
  cases κ with
  | zero => exact tpOk_zero _ _ _
  | succ t =>
    rw [tpOk_succ Growing.width_pos]
    by_cases h : Growing.layerTableWord Growing.width_pos
        (Growing.decodeLayerTable Growing.width_pos t w) = w
    · exact absurd ⟨Growing.decodeLayerTable Growing.width_pos t w, h⟩ hw
    · simp [h]

/-- **`DecBadSpec`.** -/
theorem decBadSpec : DecBadSpec := by
  intro κ s w c hbad
  refine dec_run_bad Sw κ _ ⟨s, w, c, rfl, fun hu hc => ?_⟩
  rcases hbad with h | h | h | h
  · subst κ; exact tpOk_zero _ _ _
  · exact tpOk_not_table h
  · exact (h hu).elim
  · exact (h hc).elim

end AdvancedCryptography.ExpLUT.Arch
