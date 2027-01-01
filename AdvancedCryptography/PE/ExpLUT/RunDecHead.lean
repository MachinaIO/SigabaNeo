import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.RunInput
import PE.ExpLUT.RunDecState

/-!
# The parsing of a well-formed input of `dec`

`headSpec : HeadSpec`. On the input `(given, skWord mpk k, tableWord F, ctWord ct)` at
`κ = t + 1`, the three fields are found (`field?_encodeTuple`), the table word parses (`vok = 1`,
the tables of `F` in `tab`, the modes in `mode`), and the `Pack` calls put the ring elements of
`mpkList mpk`, `keyList k` and `ctList ct` into `mpk`, `key` and `ct`. The node-by-node structure
is that of `dec_head_bad`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Encode
open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### Lengths of the fields -/

theorem head_length_given (κ : ℕ) : (given κ).length = envG Sw κ "Lg" := by
  rw [env_Lg]
  simp only [given, encodeTuple_cons, encodeTuple_nil, List.length_append, length_frameBits,
    List.length_replicate, List.length_nil]
  omega

theorem head_length_tableWord (t : ℕ) (F : LayeredProgram (Symbol w8) Sw t) :
    (Growing.layerTableWord Growing.width_pos F).length ≤ envG Sw (t + 1) "Lt" := by
  have hb : envG Sw (t + 1) "b" = Growing.tableAddress Sw := by rw [env_b, env_S]; rfl
  rw [Growing.layerTableWord_length, env_Lt, env_W, hb]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ t))) _

/-- The entries of the tables of a predicate are its lookup tables. -/
theorem head_table_entry (t : ℕ) (F : LayeredProgram (Symbol w8) Sw t) {i u : ℕ}
    (hu : u < 2 ^ (Dk (t + 1)).b) :
    Growing.tableEntry Growing.width_pos F i u % 2 ^ (Dk (t + 1)).b =
      (Predicate.bp Growing.width_pos F).table i u := by
  have hW : 2 ^ (Dk (t + 1)).b = Predicate.Wd Sw := rfl
  rw [hW] at hu ⊢
  have hlt : Growing.tableEntry Growing.width_pos F i u < Predicate.Wd Sw := by
    have h256 := Predicate.S_mul_le_W Sw
    have hp := Growing.width_pos
    by_cases hi : i < t
    · have := Predicate.tableEntry_lt Growing.width_pos F hi u
      change Growing.tableEntry Growing.width_pos F i u < Sw at this
      have : Sw ≤ Sw * 256 := Nat.le_mul_of_pos_right _ (by norm_num)
      omega
    · rw [Predicate.tableEntry_ge Growing.width_pos F (by omega)]
      have := Predicate.tableEntry_out_le Growing.width_pos F u
      have : 1 * 256 ≤ Sw * 256 := Nat.mul_le_mul_right _ hp
      omega
  rw [Nat.mod_eq_of_lt hlt]
  show _ = Growing.tableEntry Growing.width_pos F i ((u % Sw + Sw * (u / Sw)) % Predicate.Wd Sw)
  rw [Nat.mod_add_div, Nat.mod_eq_of_lt hu]

/-- The tables in the store. -/
theorem head_tabAt (t : ℕ) (F : LayeredProgram (Symbol w8) Sw t) {s : Store}
    (h1 : s.lookup "tab" = some (head_tabs Growing.width_pos F (envG Sw (t + 1) "b")).toArray)
    (h2 : s.lookup "mode" = some (head_modes t).toArray) :
    TabAt (t + 1) (2 ^ (Dk (t + 1)).b) (Predicate.bp Growing.width_pos F).table s := by
  rw [envD_b] at h1
  refine ⟨_, _, h1, h2, fun i hi u hu => ?_, fun i hi => ?_⟩
  · rw [List.toList_toArray, head_tabs,
      getD_flatMap_uniform (List.range (t + 1)) (n := 2 ^ (Dk (t + 1)).b) (fun _ => by simp) 0
        (by simpa using hi) hu]
    simp only [List.getElem_range, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hu, Option.map_some, Option.getD_some]
    exact head_table_entry t F hu
  · simp only [List.toList_toArray, head_modes, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range hi, Option.map_some, Option.getD_some]
    split_ifs <;> omega

/-- The secret key word as two blocks of ring elements. -/
theorem head_skWord_split (D : Dims) {κ : ℕ} (m : MPKt D κ) (k : Keyt D) :
    skWord D m k = unchunk D.K ((mpkList m).flatMap (coefsOf D)) ++
      unchunk D.K ((keyList k).flatMap (coefsOf D)) := by
  simp only [skWord, ringsWord, unchunk, List.flatMap_append]

/-! ### The parsing -/

/-- **`HeadSpec`.** -/
theorem headSpec : HeadSpec := by
  intro m _ _ _ _ H NF hc t mpk k F ct s0 hs0 hdin hdlen
  -- the words and their lengths
  have hskl : (skWord (Dk (t + 1)) mpk k).length = envG Sw (t + 1) "Lsk" :=
    length_skWord Sw (t + 1) mpk k
  have hctl : (ctWord (Dk (t + 1)) ct).length = envG Sw (t + 1) "Lct" :=
    length_ctWord Sw (t + 1) ct
  have htwl : (Growing.tableWord Growing.width_pos (t + 1) F).length ≤ envG Sw (t + 1) "Lt" :=
    head_length_tableWord t F
  have hgl := head_length_given (t + 1)
  have hf1 := field?_encodeTuple (n := 4) (j := 1) (M := envG Sw (t + 1) "Lsk") (x := 1)
    (ws := [given (t + 1), skWord (Dk (t + 1)) mpk k, Growing.tableWord Growing.width_pos (t + 1) F,
      ctWord (Dk (t + 1)) ct]) rfl (by decide)
    (by simp only [↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]; exact hskl)
  have hf2 := field?_encodeTuple (n := 4) (j := 2) (M := envG Sw (t + 1) "Lt") (x := 0)
    (ws := [given (t + 1), skWord (Dk (t + 1)) mpk k, Growing.tableWord Growing.width_pos (t + 1) F,
      ctWord (Dk (t + 1)) ct]) rfl (by decide)
    (by simp only [↓reduceIte, OfNat.zero_ne_ofNat, List.getD_cons_succ, List.getD_cons_zero]; exact htwl)
  have hf3 := field?_encodeTuple (n := 4) (j := 3) (M := envG Sw (t + 1) "Lct") (x := 1)
    (ws := [given (t + 1), skWord (Dk (t + 1)) mpk k, Growing.tableWord Growing.width_pos (t + 1) F,
      ctWord (Dk (t + 1)) ct]) rfl (by decide)
    (by simp only [↓reduceIte, List.getD_cons_succ, List.getD_cons_zero]; exact hctl)
  simp only [List.getD_cons_succ, List.getD_cons_zero] at hf1 hf2 hf3
  have htake : (encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
      Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct]).take
      (envG Sw (t + 1) "Din") = encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
      Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct] := by
    apply List.take_of_length_le
    simp only [encodeTuple_cons, encodeTuple_nil, List.length_append, length_frameBits,
      List.length_nil]
    rw [env_Din]
    omega
  generalize encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
      Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct] = x
    at hdin hdlen hf1 hf2 hf3 htake
  -- the sizes
  have hN : envG Sw (t + 1) "N" = (Dk (t + 1)).N := envD_N Sw (t + 1)
  have hK : envG Sw (t + 1) "K" = (Dk (t + 1)).K := envD_K Sw (t + 1)
  -- safety
  have hall : SafeAll (explutCircuit Sw) (t + 1) decHead (envG Sw (t + 1)) := by
    simp only [decHead]; sf_safe
  simp only [decHead, SafeAll] at hall
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -⟩ := hall
  have hP : Safe (explutCircuit Sw) (t + 1) decPack (envG Sw (t + 1)) := by
    have h := safe_decMid Sw (t + 1)
    rw [decMid_eq, List.cons_append, SafeAll] at h
    exact h.1
  have hword := fieldWord_of_take _ _ (Din_lt Sw (t + 1)) x htake
  rw [Node.runAll_append]
  simp only [decHead, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure,
    bind_assoc]
  -- `Field` 1
  obtain ⟨aS, haS, hzS⟩ := fits_lookup _ (t + 1) hs0 (bufsf_wS Sw)
  obtain ⟨aF, haF, hzF⟩ := fits_lookup _ (t + 1) hs0 (bufsf_flen Sw)
  obtain ⟨aO, haO, hzO⟩ := fits_lookup _ (t + 1) hs0 (bufsf_fok Sw)
  refine good_bind NF (field_step Sw (t + 1) H NF hc h1 hs0 (by decide) hdin (by simp) hdlen rfl
    haS hzS haF hzF haO hzO) fun s1 ⟨hs1, hk1, hwS1, _, hfok1⟩ => ?_
  rw [hword, hf1, fieldOut_some _ hskl] at hwS1
  rw [hword, hf1, okv_some] at hfok1
  -- `Pack` into `mpk`
  obtain ⟨aM, haM, hzM⟩ := fits_lookup _ (t + 1) hs1 (bufsf_mpk Sw)
  have hnM : Size.eval (t + 1) (envG Sw (t + 1)) ((Size.var "P").mul (Size.var "N")) =
      ((mpkList mpk).flatMap (coefsOf (Dk (t + 1)))).length := by
    simp only [Size.eval]; exact head_len_mpk Sw (t + 1) mpk
  refine good_bind NF (head_pack_step Sw (t + 1) H NF hc h2 hs1 hK hnM (pre := []) (by simp)
    (lt_flatMap_coefsOf _ _) hwS1 (by rw [head_skWord_split, List.nil_append]) haM (hzM.trans hnM))
    fun s2 ⟨hs2, hk2, hmpk2⟩ => ?_
  -- `Pack` into `key`
  obtain ⟨aK, haK, hzK⟩ := fits_lookup _ (t + 1) hs2 (bufsf_key Sw)
  have hnK : Size.eval (t + 1) (envG Sw (t + 1)) ((Size.var "KC").mul (Size.var "N")) =
      ((keyList k).flatMap (coefsOf (Dk (t + 1)))).length := by
    simp only [Size.eval]; exact head_len_key Sw (t + 1) k
  have hoK : Size.eval (t + 1) (envG Sw (t + 1)) (Size.var "Lmpk") =
      (unchunk (Dk (t + 1)).K ((mpkList mpk).flatMap (coefsOf (Dk (t + 1))))).length := by
    simp only [Size.eval]; exact head_len_Lmpk Sw (t + 1) mpk
  refine good_bind NF (head_pack_step Sw (t + 1) H NF hc h3 hs2 hK hnK hoK (post := [])
    (lt_flatMap_coefsOf _ _) ((hk2 "wS" (by decide)).trans hwS1)
    (by rw [head_skWord_split, List.append_nil]) haK (hzK.trans hnK))
    fun s3 ⟨hs3, hk3, hkey3⟩ => ?_
  -- `Field` 2
  have hdin3 : s3.lookup "din" = some (chunks (envG Sw (t + 1) "Din") 1 x).toArray := by
    rw [hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hdin]
  have hdlen3 : s3.lookup "dlen" =
      some #[min x.length (envG Sw (t + 1) "Din" * 1) % 2 ^ envG Sw (t + 1) "Wl"] := by
    rw [hk3 _ (by decide), hk2 _ (by decide), hk1 _ (by decide), hdlen]
  obtain ⟨aT, haT, hzT⟩ := fits_lookup _ (t + 1) hs3 (bufsf_wT Sw)
  obtain ⟨aF3, haF3, hzF3⟩ := fits_lookup _ (t + 1) hs3 (bufsf_flen Sw)
  obtain ⟨aO3, haO3, hzO3⟩ := fits_lookup _ (t + 1) hs3 (bufsf_tok Sw)
  refine good_bind NF (field_step Sw (t + 1) H NF hc h4 hs3 (by decide) hdin3 (by simp) hdlen3 rfl
    haT hzT haF3 hzF3 haO3 hzO3) fun s4 ⟨hs4, hk4, hwT4, hflen4, htok4⟩ => ?_
  rw [hword, hf2] at hwT4 hflen4
  rw [hword, hf2, okv_some] at htok4
  -- `TableParse`
  obtain ⟨aV, haV, hzV⟩ := fits_lookup _ (t + 1) hs4 (bufsf_vok Sw)
  obtain ⟨aTb, haTb, hzTb⟩ := fits_lookup _ (t + 1) hs4 (bufsf_tab Sw)
  obtain ⟨aMo, haMo, hzMo⟩ := fits_lookup _ (t + 1) hs4 (bufsf_mode Sw)
  refine good_bind NF (head_table_step Sw (t + 1) H NF hc h5 hs4 hwT4
    (by rw [List.size_toArray, length_fieldOut0]) hflen4
    (by rw [List.size_toArray, length_fieldOut1]) haV haTb haMo)
    fun s5 ⟨hs5, hk5, hvok5, htab5, hmode5⟩ => ?_
  rw [tableWord_of_field htwl (Lt_lt Sw (t + 1)), head_tableParse_tw] at hvok5 htab5 hmode5
  simp only [List.getD_cons_zero, List.getD_cons_succ] at hvok5 htab5 hmode5
  have hzV' : aV.size = [1].length := by rw [hzV]; rfl
  have hzTb' : aTb.size = (head_tabs Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)
      (envG Sw (t + 1) "b")).length := by
    rw [hzTb]; dsimp only; simp only [Size.eval]; rw [env_W]
    exact (head_length_tabs Growing.width_pos _ _).symm
  have hzMo' : aMo.size = (head_modes t).length := by
    rw [hzMo, head_length_modes]; rfl
  rw [wr_all _ _ hzV'.symm] at hvok5
  rw [wr_all _ _ hzTb'.symm] at htab5
  rw [wr_all _ _ hzMo'.symm] at hmode5
  -- the selections and `Field` 3
  have hfok5 : s5.lookup "fok" = some #[1] := by
    rw [hk5 _ (by decide), hk4 _ (by decide), hk3 _ (by decide), hk2 _ (by decide), hfok1]
  refine good_bind NF (select_step Sw (t + 1) H NF hc h6 hs5 hvok5 hfok5 hvok5 hfok5)
    fun s6 ⟨hs6, hk6, hvok6⟩ => ?_
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hvok6
  have htok6 : s6.lookup "tok" = some #[1] := by
    rw [hk6 _ (by decide), hk5 _ (by decide), htok4]
  refine good_bind NF (select_step Sw (t + 1) H NF hc h7 hs6 hvok6 htok6 hvok6 htok6)
    fun s7 ⟨hs7, hk7, hvok7⟩ => ?_
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hvok7
  have hdin7 : s7.lookup "din" = some (chunks (envG Sw (t + 1) "Din") 1 x).toArray := by
    rw [hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), hdin3]
  have hdlen7 : s7.lookup "dlen" =
      some #[min x.length (envG Sw (t + 1) "Din" * 1) % 2 ^ envG Sw (t + 1) "Wl"] := by
    rw [hk7 _ (by decide), hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), hdlen3]
  obtain ⟨aC, haC, hzC⟩ := fits_lookup _ (t + 1) hs7 (bufsf_wC Sw)
  obtain ⟨aF7, haF7, hzF7⟩ := fits_lookup _ (t + 1) hs7 (bufsf_flen Sw)
  obtain ⟨aO7, haO7, hzO7⟩ := fits_lookup _ (t + 1) hs7 (bufsf_tok Sw)
  refine good_bind NF (field_step Sw (t + 1) H NF hc h8 hs7 (by decide) hdin7 (by simp) hdlen7 rfl
    haC hzC haF7 hzF7 haO7 hzO7) fun s8 ⟨hs8, hk8, hwC8, _, htok8⟩ => ?_
  rw [hword, hf3, fieldOut_some _ hctl] at hwC8
  rw [hword, hf3, okv_some] at htok8
  have hvok8 := (hk8 "vok" (by decide)).trans hvok7
  refine good_bind NF (select_step Sw (t + 1) H NF hc h9 hs8 hvok8 htok8 hvok8 htok8)
    fun s9 ⟨hs9, hk9, hvok9⟩ => ?_
  simp only [ne_eq, one_ne_zero, not_false_eq_true, ↓reduceIte] at hvok9
  -- `Pack` into `ct`
  obtain ⟨aC2, haC2, hzC2⟩ := fits_lookup _ (t + 1) hs9 (bufsf_ct Sw)
  have hnC : Size.eval (t + 1) (envG Sw (t + 1)) ((Size.var "Cc").mul (Size.var "N")) =
      ((ctList ct).flatMap (coefsOf (Dk (t + 1)))).length := by
    simp only [Size.eval]; exact head_len_ct Sw (t + 1) ct
  refine good_mono NF ?_ (head_pack_step Sw (t + 1) H NF hc hP hs9 hK hnC (pre := []) (post := [])
    (by simp) (lt_flatMap_coefsOf _ _) ((hk9 "wC" (by decide)).trans hwC8)
    (by rw [List.nil_append, List.append_nil]; rfl) haC2 (hzC2.trans hnC))
  rintro s10 ⟨hs10, hk10, hct10⟩
  have hmpk10 : s10.lookup "mpk" = some ((mpkList mpk).flatMap (coefsOf (Dk (t + 1)))).toArray := by
    rw [hk10 _ (by decide), hk9 _ (by decide), hk8 _ (by decide), hk7 _ (by decide),
      hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), hk3 _ (by decide), hmpk2]
  have hkey10 : s10.lookup "key" = some ((keyList k).flatMap (coefsOf (Dk (t + 1)))).toArray := by
    rw [hk10 _ (by decide), hk9 _ (by decide), hk8 _ (by decide), hk7 _ (by decide),
      hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), hkey3]
  have htab10 : s10.lookup "tab" = some (head_tabs Growing.width_pos
      (F : LayeredProgram (Symbol w8) Sw t) (envG Sw (t + 1) "b")).toArray := by
    rw [hk10 _ (by decide), hk9 _ (by decide), hk8 _ (by decide), hk7 _ (by decide),
      hk6 _ (by decide), htab5]
  have hmode10 : s10.lookup "mode" = some (head_modes t).toArray := by
    rw [hk10 _ (by decide), hk9 _ (by decide), hk8 _ (by decide), hk7 _ (by decide),
      hk6 _ (by decide), hmode5]
  refine ⟨hs10, (hk10 _ (by decide)).trans hvok9,
    ⟨fun p _ => head_rv_flatMap _ hmpk10 p, fun p _ => head_rv_flatMap _ hkey10 p,
      fun p _ => head_rv_flatMap _ hct10 p⟩, head_tabAt t F htab10 hmode10, ?_⟩
  intro b hb
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;>
    rw [hk10 _ (by decide), hk9 _ (by decide), hk8 _ (by decide), hk7 _ (by decide),
      hk6 _ (by decide), hk5 _ (by decide), hk4 _ (by decide), hk3 _ (by decide),
      hk2 _ (by decide), hk1 _ (by decide)]

end AdvancedCryptography.ExpLUT.Arch
