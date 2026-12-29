import PE.ExpLUT.RunKeyGenDefs

/-!
# The parsing and the end of `keyGen` on a well-formed input

* `headPart : HeadPart`: on `(given, mskWord msk, tableWord F)` at `κ = t + 1`, `keyHead` ends
  with `vok = 1`, the public key in `mpk`, the trapdoor in `tr`, the tables and modes of `F`;
* `endPart : EndPart S κ`: with `vok = 1`, `keyEnd` keeps the framed word and sets its length;
* `wordPart : WordPart`: the output word is then the tuple of the framed word.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

namespace KGH

theorem Lsk_lt (S κ : ℕ) : 2 * envG S κ "Lsk" + 1 < 2 ^ envG S κ "Wl" :=
  lt_two_pow_Wl S κ _ (by rw [env_Din]; omega)

theorem mask_meaning_one (n : ℕ) (x : List ℕ) (cs : List Bool) :
    Mask.meaning [n, 1] [[1], x] cs = [(fit n x).map (· % 2 ^ 1)] := rfl

theorem map_mod_two_bits (w : List Bool) :
    (bitsToNats w).map (· % 2 ^ 1) = bitsToNats w := by
  simp only [bitsToNats, List.map_map]
  congr 1; funext b; cases b <;> rfl

theorem length_given (κ : ℕ) : (given κ).length = 4 * κ + 3 := by
  simp only [given, encodeTuple_cons, encodeTuple_nil, List.append_nil, List.length_append,
    length_frameBits, List.length_replicate, List.length_nil]
  omega

theorem length_key_input {t : ℕ} (msk : MSKt (Dk (t + 1)) (t + 1)) (F : Growing.Program Sw (t + 1)) :
    (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
      Growing.tableWord Growing.width_pos (t + 1) F]).length ≤ envG Sw (t + 1) "Kin" := by
  have h1 : (mskWord (Dk (t + 1)) msk).length = envG Sw (t + 1) "Lmsk" := length_mskWord Sw (t + 1) msk
  have h2 : (Growing.tableWord Growing.width_pos (t + 1) F).length ≤ envG Sw (t + 1) "Lt" := by
    show (Growing.layerTableWord Growing.width_pos (show LayeredProgram (Symbol w8) Sw t from F)).length ≤ _
    rw [Growing.layerTableWord_length, env_Lt, env_W, env_b, env_S]
    show t * 2 ^ Growing.tableAddress Sw * Growing.tableAddress Sw + 2 ^ Growing.tableAddress Sw ≤
      (t + 1) * 2 ^ Growing.tableAddress Sw * Growing.tableAddress Sw + 2 ^ Growing.tableAddress Sw
    have := Nat.mul_le_mul_right (Growing.tableAddress Sw)
      (Nat.mul_le_mul_right (2 ^ Growing.tableAddress Sw) (show t ≤ t + 1 by omega))
    omega
  simp only [encodeTuple_cons, encodeTuple_nil, List.append_nil, List.length_append,
    length_frameBits, length_given]
  rw [env_Kin, env_Lg]
  omega

theorem mskWord_eq (D : Dims) {κ : ℕ} (msk : MSKt D κ) :
    mskWord D msk = unchunk D.K ((mpkList msk.mpk).flatMap (coefsOf D) ++
      (trList D msk.T).flatMap (coefsOf D)) := by
  simp only [mskWord, ringsWord, mskList, trList, List.flatMap_append]

theorem unchunk_append' (K : ℕ) (A B : List ℕ) : unchunk K (A ++ B) = unchunk K A ++ unchunk K B := by
  simp [unchunk, List.flatMap_append]

theorem natsToBits_take' (n : ℕ) (w : List Bool) : natsToBits ((bitsToNats w).take n) = w.take n := by
  simp only [bitsToNats, natsToBits, List.map_take, List.map_map]
  conv_rhs => rw [← List.map_id w]
  congr 2; funext b; cases b <;> rfl

theorem natsToBits_take_drop' (n d : ℕ) (w : List Bool) :
    natsToBits (((bitsToNats w).drop d).take n) = (w.drop d).take n := by
  rw [show (bitsToNats w).drop d = bitsToNats (w.drop d) by simp [bitsToNats, List.map_drop],
    natsToBits_take']

theorem pack_fst (K n : ℕ) (A B : List ℕ) (hA : A.length = n) (hlt : ∀ x ∈ A, x < 2 ^ K) :
    chunks n K (natsToBits ((bitsToNats (unchunk K (A ++ B))).take (n * K))) = A := by
  rw [natsToBits_take', unchunk_append', List.take_left' (by simp [hA])]
  exact chunks_unchunk n K A hA hlt

theorem pack_snd (K n : ℕ) (A B : List ℕ) (hB : B.length = n) (hlt : ∀ x ∈ B, x < 2 ^ K) :
    chunks n K (natsToBits (((bitsToNats (unchunk K (A ++ B))).drop (A.length * K)).take (n * K))) = B := by
  rw [natsToBits_take_drop', unchunk_append',
    List.drop_left' (by simp), List.take_of_length_le (by simp [hB])]
  exact chunks_unchunk n K B hB hlt

theorem flatMap_coefsOf_lt (D : Dims) (l : List (Rg D)) : ∀ x ∈ l.flatMap (coefsOf D), x < 2 ^ D.K := by
  intro x hx
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hx
  exact coefsOf_lt D a x ha

theorem rlist_lget (D : Dims) (l : List (Rg D)) :
    rlist D.N D.K l.length (lget D l) = l.flatMap (coefsOf D) := by
  rw [rlist_eq]
  congr 1
  apply List.ext_getElem (by simp)
  intro k h1 h2
  simp [lget, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h2]

theorem length_trList (D : Dims) (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) :
    (trList D T).length = D.mb * D.K := by
  simp [trList, List.length_flatMap]

theorem tabEntry_eq {t : ℕ} (F : LayeredProgram (Symbol w8) Sw t) {i u : ℕ} (hi : i < t + 1)
    (hu : u < 2 ^ addr Sw) :
    Growing.tableEntry Growing.width_pos F i u % 2 ^ addr Sw =
      (Predicate.bp Growing.width_pos F).table i u := by
  have hW := Predicate.S_mul_le_W Sw
  have hlt : Growing.tableEntry Growing.width_pos F i u < 2 ^ addr Sw := by
    by_cases h : i < t
    · have := Predicate.tableEntry_lt Growing.width_pos F h u
      change Sw * 256 ≤ 2 ^ addr Sw at hW
      simp only [Sw] at hW this ⊢
      omega
    · rw [Predicate.tableEntry_ge Growing.width_pos F (by omega)]
      have hS := Growing.width_pos
      change Sw * 256 ≤ 2 ^ addr Sw at hW
      simp only [Sw] at hW hS ⊢
      rcases Predicate.tableEntry_out_le Growing.width_pos F u with h' | h' <;> rw [h'] <;> omega
  rw [Nat.mod_eq_of_lt hlt]
  show _ = Growing.tableEntry Growing.width_pos F i ((u % Sw + Sw * (u / Sw)) % Predicate.Wd Sw)
  rw [Nat.mod_add_div, Nat.mod_eq_of_lt hu]

theorem tableParse_good {t : ℕ} (F : LayeredProgram (Symbol w8) Sw t) :
    tableParse Sw (addr Sw) (t + 1) (Growing.layerTableWord Growing.width_pos F) =
      [[1], tabL Sw (t + 1) (Predicate.bp Growing.width_pos F), modeL (t + 1)] := by
  unfold tableParse
  simp only [Growing.width_pos, dite_true]
  rw [Growing.decodeLayerTable_encode]
  simp only [decide_true, Bool.toNat_true, tabL, modeL]
  congr 2
  · refine List.flatMap_congr fun i hi => List.map_congr_left fun u hu => ?_
    exact tabEntry_eq F (List.mem_range.mp hi) (List.mem_range.mp hu)
  · refine congrArg (fun l => [l]) (List.map_congr_left fun i hi => ?_)
    have := List.mem_range.mp hi
    by_cases h : i = t
    · simp [h]
    · rw [if_neg h, if_pos (by omega)]

end KGH

open KGH in
/-- **The output word of `keyGen`** with `vok = 1`. -/
theorem wordPart : WordPart := by
  intro κ w hw
  simp only [Program.wordOf]
  rw [Nat.mod_eq_of_lt (Lsk_lt Sw κ)]
  have h1 : (bitsToNats (frameBits w)).flatMap (Component.bitsBE 1) = frameBits w :=
    unchunk_one_bitsToNats _
  rw [h1, List.take_of_length_le (by simp [hw]), encodeTuple_cons, encodeTuple_nil,
    List.append_nil]

section End

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]

open KGH in
/-- **The end of `keyGen`** with `vok = 1`. -/
theorem endPart (S κ : ℕ) : EndPart S κ := by
  intro m _ _ _ _ H NF hc w hw s hs hv hko
  have hall : SafeAll (explutCircuit S) κ keyEnd (envG S κ) := by simp only [keyEnd]; sf_safe
  simp only [keyEnd, SafeAll] at hall
  obtain ⟨h1, h2, h3, h4, -⟩ := hall
  simp only [keyEnd, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  have hlen : (bitsToNats (frameBits w)).length = 2 * envG S κ "Lsk" + 1 := by simp [hw]
  -- `Mask`
  refine good_bind NF (good_call_vals (explutCircuit S) κ H NF hc h1 hs (by decide))
    fun s1 ⟨hs1, hk1, cs, hval⟩ => ?_
  have hko1 : s1.lookup "kout" = some (bitsToNats (frameBits w)).toArray := by
    have hpv : ([.add (.mul 2 "Lsk") 1, 1] : List Size).map (·.eval κ (envG S κ)) =
        [2 * envG S κ "Lsk" + 1, 1] := by
      rw [List.map_cons, List.map_cons, List.map_nil, size_eval_2x1]; rfl
    rw [hpv, mask_reads, rdRef_full (c := 1) hv rfl, rdRef_full hko (by simp [hlen]),
      List.toList_toArray, mask_meaning_one, fit_of_length hlen, map_mod_two_bits] at hval
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval
    exact lookup_full hval hko (by simp [hlen])
  have hv1 : s1.lookup "vok" = some #[1] := (hk1 "vok" (by decide)).trans hv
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
  have hv3 : s3.lookup "vok" = some #[1] :=
    (hk3 "vok" (by decide)).trans ((hk2 "vok" (by decide)).trans hv1)
  -- the selection
  refine good_mono NF ?_ (select_step S κ H NF hc h4 hs3 hlo3 hv3 hlo3 hfl3)
  rintro s4 ⟨-, hk4, hlo4⟩
  refine ⟨?_, by simpa using hlo4⟩
  rw [hk4 "kout" (by decide), hk3 "kout" (by decide), hk2 "kout" (by decide), hko1]

end End

end AdvancedCryptography.ExpLUT.Arch

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

namespace KGH

/-! ### Steps of the parsing (as in `RunDecHeadLib`, which clashes with `RunKeyGenBuf`) -/

theorem head_length_flatMap_coefsOf (D : Dims) (L : List (Rg D)) :
    (L.flatMap (coefsOf D)).length = L.length * D.N := by
  induction L with
  | nil => simp
  | cons a L ih => simp only [List.flatMap_cons, List.length_append, length_coefsOf, ih,
      List.length_cons]; ring

theorem head_coefsOf_lt (D : Dims) (L : List (Rg D)) :
    ∀ x ∈ L.flatMap (coefsOf D), x < 2 ^ D.K := by
  intro x hx
  obtain ⟨a, -, ha⟩ := List.mem_flatMap.mp hx
  exact coefsOf_lt D a x ha

theorem head_natsToBits_slice (w : List Bool) (o c : ℕ) :
    natsToBits (((bitsToNats w).drop o).take c) = (w.drop o).take c := by
  have h := natsToBits_bitsToNats w
  unfold natsToBits bitsToNats at h ⊢
  rw [List.map_take, List.map_drop, h]

theorem head_word (D Wl : ℕ) (hD : D < 2 ^ Wl) (x : List Bool) (htake : x.take D = x) :
    (natsToBits (fit D (chunks D 1 x).toArray.toList)).take
      (#[min x.length (D * 1) % 2 ^ Wl].toList.headD 0) = x := by
  simp only [List.toList_toArray, List.headD_cons]
  rw [fieldWord D Wl hD x, htake]

theorem head_fieldOut0_some {f : List Bool} {M : ℕ} (Wl : ℕ) (h : f.length = M) :
    ((fieldOut (some f) M Wl).getD 0 []).toArray = (bitsToNats f).toArray := by
  simp only [fieldOut, List.getD_cons_zero]
  rw [fit_of_length (by rw [length_bitsToNats, h])]

theorem head_okv_some {α : Type} (a : α) : okv (some a) = 1 := rfl

theorem head_len_mpk (S κ : ℕ) (mpk : MPKt (dims S κ) κ) :
    envG S κ "P" * envG S κ "N" = ((mpkList mpk).flatMap (coefsOf (dims S κ))).length := by
  rw [head_length_flatMap_coefsOf, length_mpkList, envD_P, envD_N]

theorem head_len_Lmpk (S κ : ℕ) (mpk : MPKt (dims S κ) κ) :
    envG S κ "Lmpk" =
      (unchunk (dims S κ).K ((mpkList mpk).flatMap (coefsOf (dims S κ)))).length := by
  rw [length_unchunk, head_length_flatMap_coefsOf, length_mpkList, envD_Lmpk, Nat.mul_assoc]

section Steps

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **A `TableParse` call**: its three outputs. -/
theorem head_table_step {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"]
      [{ buf := "wT" }, { buf := "flen" }] [{ buf := "vok" }, { buf := "tab" }, { buf := "mode" }])
      (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s)
    {w : Array ℕ} (hw : s.lookup "wT" = some w) (hwz : w.size = envG S κ "Lt")
    {l : Array ℕ} (hl : s.lookup "flen" = some l) (hlz : l.size = 1)
    {a ta mo : Array ℕ} (ha : s.lookup "vok" = some a) (hta : s.lookup "tab" = some ta)
    (hmo : s.lookup "mode" = some mo) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ∉ ["vok", "tab", "mode"] → s'.lookup c = s.lookup c) ∧
      s'.lookup "vok" = some (wr a 0 ((tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))).getD 0 [])) ∧
      s'.lookup "tab" = some (wr ta 0 ((tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))).getD 1 [])) ∧
      s'.lookup "mode" = some (wr mo 0 ((tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))).getD 2 [])))
      (Node.run (explutCircuit S) κ H (.call ⟨TableParse, TableParse.tm⟩ ["S", "b", .kappa, "Lt", "Wl"]
        [{ buf := "wT" }, { buf := "flen" }] [{ buf := "vok" }, { buf := "tab" }, { buf := "mode" }])
        (envG S κ) s) := by
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc hsafe hs (by decide))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), ?_⟩
  have hxs : (TableParse.inputs.zip [({ buf := "wT" } : Ref), { buf := "flen" }]).map (fun q =>
      rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (TableParse.env
        [envG S κ "S", envG S κ "b", κ, envG S κ "Lt", envG S κ "Wl"]))) = [w.toList, l.toList] := by
    simp only [TableParse, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
      rdRef_full hw hwz, rdRef_full hl hlz]
  have hpv : (["S", "b", .kappa, "Lt", "Wl"] : List Size).map (·.eval κ (envG S κ)) =
      [envG S κ "S", envG S κ "b", κ, envG S κ "Lt", envG S κ "Wl"] := by
    simp [Size.eval]
  rw [hpv, hxs] at hval
  have hm : TableParse.meaning [envG S κ "S", envG S κ "b", κ, envG S κ "Lt", envG S κ "Wl"]
      [w.toList, l.toList] cs = tableParse (envG S κ "S") (envG S κ "b") κ
        ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0)) := rfl
  rw [hm] at hval
  obtain ⟨tab, mode, htp⟩ := tableParse_eq (envG S κ "S") (envG S κ "b") κ
    ((natsToBits (fit (envG S κ "Lt") w.toList)).take (l.toList.headD 0))
  rw [htp] at hval ⊢
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit,
    Nat.add_zero] at hval
  obtain ⟨⟨a1, h1, h1'⟩, ⟨a2, h2, h2'⟩, ⟨a3, h3, h3'⟩⟩ := hval
  rw [ha] at h1; rw [hta] at h2; rw [hmo] at h3
  cases h1; cases h2; cases h3
  exact ⟨h1', h2', h3'⟩

include hc in
/-- **A `Pack` call** on a bit buffer holding `pre ++ unchunk K xs ++ post`, read at
`|pre|`: the output buffer holds `xs`. -/
theorem head_pack_step {n o : Size} {src dst : String} {s : Store}
    (hsafe : Safe (explutCircuit S) κ (.call ⟨Pack, Pack.tm⟩ [n, "K"]
      [{ buf := src, idx := { base := o, terms := [] } }]
      [{ buf := dst, idx := { base := 0, terms := [] } }]) (envG S κ))
    (hs : Fits (explutCircuit S) κ (envG S κ) s) {pre post : List Bool} {xs : List ℕ} {K : ℕ}
    (hK : envG S κ "K" = K) (hn : n.eval κ (envG S κ) = xs.length)
    (ho : o.eval κ (envG S κ) = pre.length) (hx : ∀ x ∈ xs, x < 2 ^ K)
    {w : List Bool} (hsrc : s.lookup src = some (bitsToNats w).toArray)
    (hw : w = pre ++ unchunk K xs ++ post)
    {a : Array ℕ} (ha : s.lookup dst = some a) (hz : a.size = xs.length) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
      (∀ c, c ≠ dst → s'.lookup c = s.lookup c) ∧ s'.lookup dst = some xs.toArray)
      (Node.run (explutCircuit S) κ H (.call ⟨Pack, Pack.tm⟩ [n, "K"]
        [{ buf := src, idx := { base := o, terms := [] } }]
        [{ buf := dst, idx := { base := 0, terms := [] } }]) (envG S κ) s) := by
  subst hw
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), ?_⟩
  have hpv : ([n, "K"] : List Size).map (·.eval κ (envG S κ)) = [xs.length, K] := by
    simp only [List.map_cons, List.map_nil, hn]
    rw [show Size.eval κ (envG S κ) "K" = envG S κ "K" from rfl, hK]
  have hxs : (Pack.inputs.zip [({ buf := src, idx := { base := o, terms := [] } } : Ref)]).map
      (fun q => rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (Pack.env [xs.length, K]))) =
      [rdRef κ s (envG S κ) { buf := src, idx := { base := o, terms := [] } } (xs.length * K)] := by
    simp only [Pack, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  rw [hpv, hxs] at hval
  have hrd : natsToBits (rdRef κ s (envG S κ) { buf := src, idx := { base := o, terms := [] } }
      (xs.length * K)) = unchunk K xs := by
    simp only [rdRef, hsrc, getD_some_sf, List.toList_toArray, Index.eval, List.map_nil,
      List.sum_nil, Nat.add_zero, ho]
    rw [head_natsToBits_slice, List.append_assoc, List.drop_left,
      List.take_left' (length_unchunk K xs)]
  have hm : ∀ L : List ℕ, Pack.meaning [xs.length, K] [L] cs = [chunks xs.length K (natsToBits L)] :=
    fun _ => rfl
  rw [hm, hrd, chunks_unchunk _ _ _ rfl hx] at hval
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq] at hval
  obtain ⟨a', ha', h'⟩ := hval
  rw [ha] at ha'
  cases ha'
  simp only [Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at h'
  rw [h', wr_all _ _ hz.symm]

end Steps

/-- The table word of a predicate parses to its tables and modes. -/
theorem tableParse_tw (t : ℕ) (F : Growing.Program Sw (t + 1)) :
    tableParse (envG Sw (t + 1) "S") (envG Sw (t + 1) "b") (t + 1)
        (Growing.tableWord Growing.width_pos (t + 1) F) =
      [[1], tabL Sw (t + 1) (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)),
        modeL (t + 1)] := by
  rw [env_S, show envG Sw (t + 1) "b" = addr Sw from (envD_b Sw (t + 1)).trans rfl]
  exact tableParse_good (F : LayeredProgram (Symbol w8) Sw t)

theorem length_tabL (S κ : ℕ) (F : BP (Pos κ)) : (tabL S κ F).length = κ * 2 ^ (dims S κ).b := by
  simp [tabL, List.length_flatMap]

theorem length_modeL (κ : ℕ) : (modeL κ).length = κ := by simp [modeL]

/-- The ring elements of the public key as a list. -/
theorem rlist_mpk {κ : ℕ} (msk : MSKt (dims Sw κ) κ) :
    rlist (dims Sw κ).N (dims Sw κ).K (envG Sw κ "P") (mpkF (dims Sw κ) msk.mpk) =
      (mpkList msk.mpk).flatMap (coefsOf (dims Sw κ)) := by
  rw [envD_P, ← length_mpkList msk.mpk, mpkF, rlist_lget]

/-- The ring elements of the trapdoor as a list. -/
theorem rlist_tr {κ : ℕ} (msk : MSKt (dims Sw κ) κ) :
    rlist (dims Sw κ).N (dims Sw κ).K (envG Sw κ "Tn") (trF (dims Sw κ) msk.T) =
      (trList (dims Sw κ) msk.T).flatMap (coefsOf (dims Sw κ)) := by
  rw [env_Tn, envD_mb, envD_K, ← length_trList, trF, rlist_lget]

end KGH

section Head

open KGH in
/-- **The parsing of a well-formed input.** -/
theorem headPart : HeadPart := by
  intro t msk F m _ _ _ _ H NF hc s0 hs0 hkin hklen
  -- the words and their lengths
  have hmskl : (mskWord (Dk (t + 1)) msk).length = envG Sw (t + 1) "Lmsk" :=
    length_mskWord Sw (t + 1) msk
  have htwl : (Growing.tableWord Growing.width_pos (t + 1) F).length ≤ envG Sw (t + 1) "Lt" := by
    have := length_key_input msk F
    simp only [encodeTuple_cons, encodeTuple_nil, List.append_nil, List.length_append,
      length_frameBits, length_given] at this
    rw [env_Kin, env_Lg] at this
    have h' : (Growing.layerTableWord Growing.width_pos (show LayeredProgram (Symbol w8) Sw t from F)).length ≤
        envG Sw (t + 1) "Lt" := by
      rw [Growing.layerTableWord_length, env_Lt, env_W, env_b, env_S]
      show t * 2 ^ Growing.tableAddress Sw * Growing.tableAddress Sw + 2 ^ Growing.tableAddress Sw ≤
        (t + 1) * 2 ^ Growing.tableAddress Sw * Growing.tableAddress Sw + 2 ^ Growing.tableAddress Sw
      have := Nat.mul_le_mul_right (Growing.tableAddress Sw)
        (Nat.mul_le_mul_right (2 ^ Growing.tableAddress Sw) (show t ≤ t + 1 by omega))
      omega
    exact h'
  have hf1 := field?_encodeTuple (n := 3) (j := 1) (M := envG Sw (t + 1) "Lmsk") (x := 1)
    (ws := [given (t + 1), mskWord (Dk (t + 1)) msk, Growing.tableWord Growing.width_pos (t + 1) F])
    rfl (by decide)
    (by simp only [↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]; exact hmskl)
  have hf2 := field?_encodeTuple (n := 3) (j := 2) (M := envG Sw (t + 1) "Lt") (x := 0)
    (ws := [given (t + 1), mskWord (Dk (t + 1)) msk, Growing.tableWord Growing.width_pos (t + 1) F])
    rfl (by decide)
    (by simp only [↓reduceIte, OfNat.zero_ne_ofNat, List.getD_cons_succ, List.getD_cons_zero]
        exact htwl)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hf1 hf2
  have htake : (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
      Growing.tableWord Growing.width_pos (t + 1) F]).take (envG Sw (t + 1) "Kin") =
      encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
        Growing.tableWord Growing.width_pos (t + 1) F] :=
    List.take_of_length_le (length_key_input msk F)
  generalize encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
      Growing.tableWord Growing.width_pos (t + 1) F] = x at hkin hklen hf1 hf2 htake
  have hK : envG Sw (t + 1) "K" = (Dk (t + 1)).K := envD_K Sw (t + 1)
  -- safety
  have hall : SafeAll (explutCircuit Sw) (t + 1) keyHead (envG Sw (t + 1)) := by
    simp only [keyHead]; sf_safe
  simp only [keyHead, SafeAll] at hall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := hall
  have hword := head_word _ _ (Kin_lt Sw (t + 1)) x htake
  simp only [keyHead, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  -- `Field` 1
  obtain ⟨aS, haS, hzS⟩ := size_of_fits Sw (t + 1) hs0 (bufsf_wM Sw)
  obtain ⟨aF, haF, hzF⟩ := size_of_fits Sw (t + 1) hs0 (bufsf_flen Sw)
  obtain ⟨aO, haO, hzO⟩ := size_of_fits Sw (t + 1) hs0 (bufsf_fok Sw)
  refine good_bind NF (field_step Sw (t + 1) H NF hc h1 hs0 (by decide) hkin (by simp) hklen rfl
    haS hzS haF hzF haO hzO) fun s1 ⟨hs1, hk1, hwM1, _, hfok1⟩ => ?_
  rw [hword, hf1, head_fieldOut0_some _ hmskl] at hwM1
  rw [hword, hf1, head_okv_some] at hfok1
  -- `Pack` into `mpk`
  obtain ⟨aM, haM, hzM⟩ := size_of_fits Sw (t + 1) hs1 (bufsf_mpk Sw)
  have hnM : Size.eval (t + 1) (envG Sw (t + 1)) ((Size.var "P").mul (Size.var "N")) =
      ((mpkList msk.mpk).flatMap (coefsOf (Dk (t + 1)))).length := by
    simp only [Size.eval]; exact head_len_mpk Sw (t + 1) msk.mpk
  refine good_bind NF (head_pack_step Sw (t + 1) H NF hc h2 hs1 hK hnM (pre := [])
    (post := unchunk (Dk (t + 1)).K ((trList (Dk (t + 1)) msk.T).flatMap (coefsOf (Dk (t + 1)))))
    (by simp) (head_coefsOf_lt _ _) hwM1
    (by rw [mskWord_eq, unchunk_append', List.nil_append]) haM (hzM.trans hnM))
    fun s2 ⟨hs2, hk2, hmpk2⟩ => ?_
  -- `Pack` into `tr`
  obtain ⟨aT, haT, hzT⟩ := size_of_fits Sw (t + 1) hs2 (bufsf_tr Sw)
  have hnT : Size.eval (t + 1) (envG Sw (t + 1)) ((Size.var "Tn").mul (Size.var "N")) =
      ((trList (Dk (t + 1)) msk.T).flatMap (coefsOf (Dk (t + 1)))).length := by
    simp only [Size.eval]
    rw [head_length_flatMap_coefsOf, length_trList, env_Tn, envD_mb, envD_K, envD_N]
  have hoT : Size.eval (t + 1) (envG Sw (t + 1)) (Size.var "Lmpk") =
      (unchunk (Dk (t + 1)).K ((mpkList msk.mpk).flatMap (coefsOf (Dk (t + 1))))).length := by
    simp only [Size.eval]; exact head_len_Lmpk Sw (t + 1) msk.mpk
  refine good_bind NF (head_pack_step Sw (t + 1) H NF hc h3 hs2 hK hnT hoT (post := [])
    (head_coefsOf_lt _ _) ((hk2 "wM" (by decide)).trans hwM1)
    (by rw [mskWord_eq, unchunk_append', List.append_nil]) haT (hzT.trans hnT))
    fun s3 ⟨hs3, hk3, htr3⟩ => ?_
  -- `Field` 2
  have hkin3 : s3.lookup "kin" = some (chunks (envG Sw (t + 1) "Kin") 1 x).toArray := by
    rw [hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hkin]
  have hklen3 : s3.lookup "klen" =
      some #[min x.length (envG Sw (t + 1) "Kin" * 1) % 2 ^ envG Sw (t + 1) "Wl"] := by
    rw [hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hklen]
  obtain ⟨aW, haW, hzW⟩ := size_of_fits Sw (t + 1) hs3 (bufsf_wT Sw)
  obtain ⟨aF3, haF3, hzF3⟩ := size_of_fits Sw (t + 1) hs3 (bufsf_flen Sw)
  obtain ⟨aO3, haO3, hzO3⟩ := size_of_fits Sw (t + 1) hs3 (bufsf_tok Sw)
  refine good_bind NF (field_step Sw (t + 1) H NF hc h4 hs3 (by decide) hkin3 (by simp) hklen3 rfl
    haW hzW haF3 hzF3 haO3 hzO3) fun s4 ⟨hs4, hk4, hwT4, hflen4, htok4⟩ => ?_
  rw [hword, hf2] at hwT4 hflen4
  rw [hword, hf2, head_okv_some] at htok4
  -- `TableParse`
  obtain ⟨aV, haV, hzV⟩ := size_of_fits Sw (t + 1) hs4 (bufsf_vok Sw)
  obtain ⟨aTb, haTb, hzTb⟩ := size_of_fits Sw (t + 1) hs4 (bufsf_tab Sw)
  obtain ⟨aMo, haMo, hzMo⟩ := size_of_fits Sw (t + 1) hs4 (bufsf_mode Sw)
  refine good_bind NF (head_table_step Sw (t + 1) H NF hc h5 hs4 hwT4
    (by rw [List.size_toArray, length_fieldOut0]) hflen4
    (by rw [List.size_toArray, length_fieldOut1]) haV haTb haMo)
    fun s5 ⟨hs5, hk5, hvok5, htab5, hmode5⟩ => ?_
  rw [tableWord_of_field htwl (Lt_lt Sw (t + 1)), tableParse_tw] at hvok5 htab5 hmode5
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hvok5 htab5 hmode5
  have hzV' : aV.size = [1].length := by rw [hzV]; rfl
  have hzTb' : aTb.size = (tabL Sw (t + 1)
      (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t))).length := by
    rw [hzTb, length_tabL]; simp only [Size.eval]; rw [envD_W]
  have hzMo' : aMo.size = (modeL (t + 1)).length := by
    rw [hzMo, length_modeL]; rfl
  rw [wr_all _ _ hzV'.symm] at hvok5
  rw [wr_all _ _ hzTb'.symm] at htab5
  rw [wr_all _ _ hzMo'.symm] at hmode5
  -- the selections
  have hfok5 : s5.lookup "fok" = some #[1] := by
    rw [hk5 _ (by decide), hk4 _ (by decide), hk3 _ (by decide), hk2 _ (by decide), hfok1]
  refine good_bind NF (select_step Sw (t + 1) H NF hc h6 hs5 hvok5 hfok5 hvok5 hfok5)
    fun s6 ⟨hs6, hk6, hvok6⟩ => ?_
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hvok6
  have htok6 : s6.lookup "tok" = some #[1] := by
    rw [hk6 _ (by decide), hk5 _ (by decide), htok4]
  refine good_mono NF ?_ (select_step Sw (t + 1) H NF hc h7 hs6 hvok6 htok6 hvok6 htok6)
  rintro s7 ⟨hs7, hk7, hvok7⟩
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hvok7
  refine ⟨hs7, hvok7, ?_, ?_, ?_, ?_, ?_⟩
  · unfold HasR
    rw [hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide),
      hk3 _ (by decide), hmpk2, rlist_mpk]
  · unfold HasR
    rw [hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), htr3, rlist_tr]
  · rw [hk7 _ (by decide), hk6 _ (by decide), htab5]
  · rw [hk7 _ (by decide), hk6 _ (by decide), hmode5]
  · intro b hb
    simp only [writesAll, writes, keyHead, List.map_cons, List.map_nil, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.cons_append, List.nil_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or] at hb
    obtain ⟨n1, n2, n3, n4, n5, n6, n7, n8, n9, n10, n11, -⟩ := hb
    rw [hk7 b n9, hk6 b n9, hk5 b (by simp [n9, n10, n11]), hk4 b (by simp [n6, n7, n8]),
      hk3 b n5, hk2 b n4, hk1 b (by simp [n1, n2, n3])]

end Head

end AdvancedCryptography.ExpLUT.Arch
