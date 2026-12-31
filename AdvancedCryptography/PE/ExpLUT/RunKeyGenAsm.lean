import PE.ExpLUT.RunKeyGenLaw

noncomputable section

/-!
# `KeyGenSpec` from its parts

`keyGenSpec_of`: the parts `HeadPart`, `PartA`, `PartC1`, `PartC2`, `EndPart` and `WordPart`,
with the exact run of `keyMidB` (`run_keyMidB`) and the law of its perturbation (`law_pB`), give
`KeyGenSpec`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Cslib.Probability Dim
open AdvancedCryptography.PE.BranchingProgram
open SigabaNeo.Lattices.Trapdoor.MP12

namespace KGB

section Store

variable (S κ : ℕ)

/-- A zero buffer of the initial store holds the zero ring elements. -/
theorem hasR_init {s : Store} {b : String} {X w : Size}
    (hb : (explutCircuit S).buffer? b = some ⟨b, .mul X "N", w⟩)
    (hs : s.lookup b = ((explutCircuit S).buffer? b).map fun bf =>
      Array.replicate (bf.length.eval κ (envG S κ)) 0) :
    HasR (dims S κ).N (dims S κ).K s b (X.eval κ (envG S κ)) 0 := by
  apply hasR_zeros
  rw [hs, hb]
  simp only [Option.map_some]
  rw [show (Size.mul X "N").eval κ (envG S κ) = X.eval κ (envG S κ) * envG S κ "N" from rfl, envD_N]

theorem sev_two' (env : String → ℕ) : (2 : Size).eval κ env = 2 := rfl

theorem hasR_of_lookup {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : s'.lookup b = s.lookup b) (hs : HasR N K s b n f) : HasR N K s' b n f := by
  unfold HasR at *; rw [h, hs]

end Store

/-! ### The program of a table word -/

theorem bp_read (t : ℕ) (F : Growing.Program Sw (t + 1)) (i : ℕ) (hi : i < t + 1) :
    ((Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)).read i : ℕ) = i :=
  Nat.mod_eq_of_lt hi

theorem bp_table (t : ℕ) (F : Growing.Program Sw (t + 1)) (i : ℕ) (hi : i < t + 1) (u : ℕ) :
    (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)).table i u <
      2 ^ (dims Sw (t + 1)).b := by
  have hW := Predicate.S_mul_le_W Sw
  have hS := Growing.width_pos
  show Growing.tableEntry Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t) i _ < 2 ^ addr Sw
  unfold Predicate.Wd at hW
  rcases Nat.lt_or_ge i t with h | h
  · exact lt_of_lt_of_le (Predicate.tableEntry_lt _ _ h _) (by nlinarith)
  · obtain rfl : i = t := by omega
    rcases Predicate.tableEntry_out_le Growing.width_pos (F : LayeredProgram (Symbol w8) Sw i) _
      with h0 | h0 <;> rw [h0] <;> nlinarith

/-! ### The assembly -/

theorem head_writes : writesAll keyHead =
    ["wM", "flen", "fok", "mpk", "tr", "wT", "flen", "tok", "vok", "tab", "mode", "vok", "vok"] :=
  rfl

theorem not_head {c : String}
    (h : c ∉ ["wM", "flen", "fok", "mpk", "tr", "wT", "flen", "tok", "vok", "tab", "mode", "vok",
      "vok"]) : c ∉ writesAll keyHead := by
  rw [head_writes]; exact h


/-- The store after `keyMidA` on a well-formed input. -/
def QA (t : ℕ) (msk : MSKt (Dk (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1))) (s : Store) : Prop :=
  Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) s ∧ s.lookup "vok" = some #[1] ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "mpk" (envG Sw (t + 1) "P") (mpkF (dims Sw (t + 1)) msk.mpk) ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "tr" (envG Sw (t + 1) "Tn") (trF (dims Sw (t + 1)) msk.T) ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "Acur" (envG Sw (t + 1) "M4")
    (matF (dims Sw (t + 1)) (keyPK (helperMap (dims Sw (t + 1))) msk.mpk Fb)) ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "g0" (envG Sw (t + 1) "C2") (g0F (dims Sw (t + 1))) ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "key" (envG Sw (t + 1) "KC") 0 ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "zero" (envG Sw (t + 1) "M4" + envG Sw (t + 1) "W") 0 ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "yk" (envG Sw (t + 1) "W") 0 ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "gk" (envG Sw (t + 1) "W") 0 ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "tg" (envG Sw (t + 1) "W") 0 ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "sB" (envG Sw (t + 1) "BC") 0 ∧
  HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s "sT" (envG Sw (t + 1) "Tn") 0

/-- The inputs of `keyGen` in the initial store. -/
abbrev initK (t : ℕ) (x : List Bool) : Store :=
  (explutCircuit Sw).initStore (t + 1) ["kin", "klen"]
    [(chunks (envG Sw (t + 1) "Kin") 1 x).toArray,
      #[min x.length (envG Sw (t + 1) "Kin" * 1) % 2 ^ envG Sw (t + 1) "Wl"]]

/-- **The parsing and the evaluation of `A_F`.** -/
theorem good_headA (hH : HeadPart) (t : ℕ) (hA : PartA Sw (t + 1)) (msk : MSKt (Dk (t + 1)) (t + 1))
    (F : Growing.Program Sw (t + 1))
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
    (hfit : Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1))
      (initK t (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
        Growing.tableWord Growing.width_pos (t + 1) F]))) :
    Good NF (QA t msk (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)))
      (Node.runAll (explutCircuit Sw) (t + 1) H keyHead (envG Sw (t + 1))
        (initK t (encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
          Growing.tableWord Growing.width_pos (t + 1) F])) >>= fun s =>
        Node.runAll (explutCircuit Sw) (t + 1) H keyMidA (envG Sw (t + 1)) s) := by
  have h0 : ∀ (x : List Bool) c, c ≠ "kin" → c ≠ "klen" → (initK t x).lookup c =
      ((explutCircuit Sw).buffer? c).map fun bf => Array.replicate (bf.length.eval (t + 1)
        (envG Sw (t + 1))) 0 := fun _ c h1 h2 => initStore_two_lookup Sw (t + 1) _ _ h1 h2
  refine good_bind NF (hH t msk F H NF hc _ hfit
    (initStore_two_fst Sw (t + 1) _ _ (by decide) (by rw [bufsf_kin]; rfl))
    (initStore_two_snd Sw (t + 1) _ _ (by rw [bufsf_klen]; rfl)))
    fun s1 ⟨hf1, hv1, hm1, ht1, htab1, hmode1, hk1⟩ => ?_
  have z1 : ∀ c, c ∉ writesAll keyHead → c ≠ "kin" → c ≠ "klen" → s1.lookup c =
      ((explutCircuit Sw).buffer? c).map fun bf => Array.replicate (bf.length.eval (t + 1)
        (envG Sw (t + 1))) 0 := fun c hc1 h1 h2 => (hk1 c hc1).trans (h0 _ c h1 h2)
  have hz : ∀ {b : String} {X w : Size} {n : ℕ}, (explutCircuit Sw).buffer? b = some ⟨b, .mul X "N", w⟩ →
      X.eval (t + 1) (envG Sw (t + 1)) = n →
      b ∉ writesAll keyHead → b ≠ "kin" → b ≠ "klen" →
      HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s1 b n 0 := by
    intro b X w n hb hn hw h1 h2
    rw [← hn]
    exact hasR_init Sw (t + 1) hb (z1 _ hw h1 h2)
  have hzbit : s1.lookup "zbit" = some #[0] := by
    rw [z1 _ (not_head (by decide)) (by decide) (by decide), bufsf_zbit]; rfl
  have hpre : PreA Sw (t + 1) msk.mpk
      (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)) s1 := by
    refine ⟨hf1, hm1, htab1, hmode1, hzbit, ?_, ?_, ?_, ?_, ?_⟩
    · exact hz (bufsf_e10 Sw) (by simp only [Size.eval, sev_two']) (not_head (by decide)) (by decide) (by decide)
    · exact hz (bufsf_e01 Sw) (by simp only [Size.eval, sev_two']) (not_head (by decide)) (by decide) (by decide)
    · exact hz (bufsf_zero Sw) (by simp only [Size.eval]) (not_head (by decide)) (by decide) (by decide)
    · exact ⟨0, hz (bufsf_Ar Sw) (by simp only [Size.eval]) (not_head (by decide)) (by decide) (by decide)⟩
    · exact ⟨0, hz (bufsf_aG Sw) (by simp only [Size.eval]) (not_head (by decide)) (by decide) (by decide)⟩
  have hgA := hA msk.mpk (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)) rfl
    (bp_read t F) (fun i hi u _ => bp_table t F i hi u) H NF hc s1 hpre
  refine good_mono NF (fun s2 h2 => ?_) hgA
  obtain ⟨hf2, hA2, hg2, hk2⟩ := h2
  have u2 : ∀ {b : String} {X w : Size} {n : ℕ}, (explutCircuit Sw).buffer? b = some ⟨b, .mul X "N", w⟩ →
      X.eval (t + 1) (envG Sw (t + 1)) = n →
      b ∉ writesA → b ∉ writesAll keyHead → b ≠ "kin" → b ≠ "klen" →
      HasR (dims Sw (t + 1)).N (dims Sw (t + 1)).K s2 b n 0 := by
    intro b X w n hb hn ha hw h1 h2
    exact hasR_of_lookup (hk2 _ ha) (hz hb hn hw h1 h2)
  refine ⟨hf2, (hk2 _ (by decide)).trans hv1, hasR_of_lookup (hk2 _ (by decide)) hm1,
    hasR_of_lookup (hk2 _ (by decide)) ht1, hA2, hg2, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact u2 (bufsf_key Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)
  · exact u2 (bufsf_zero Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)
  · exact u2 (bufsf_yk Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)
  · exact u2 (bufsf_gk Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)
  · exact u2 (bufsf_tg Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)
  · exact u2 (bufsf_sB Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)
  · exact u2 (bufsf_sT Sw) (by simp only [Size.eval]) (by decide) (not_head (by decide)) (by decide) (by decide)

/-- The rest of `keyMid` and `keyEnd`: the key word of the perturbation `p`. -/
theorem good_rest (t : ℕ) (hC1 : PartC1 Sw (t + 1)) (hC2 : PartC2 Sw (t + 1)) (hE : EndPart Sw (t + 1))
    (msk : MSKt (dims Sw (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1)))
    (p : Keyt (dims Sw (t + 1)))
    {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
    (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n)) (s : Store)
    (hP : PreC Sw (t + 1) msk Fb p s) (hv : s.lookup "vok" = some #[1]) :
    Good NF (fun s' => s'.lookup "kout" = some (koutOf Sw (t + 1) msk Fb p).toArray ∧
        s'.lookup "klo" = some #[(2 * envG Sw (t + 1) "Lsk" + 1) % 2 ^ envG Sw (t + 1) "Wl"])
      (Node.runAll (explutCircuit Sw) (t + 1) H keyMidC1 (envG Sw (t + 1)) s >>= fun s =>
        Node.runAll (explutCircuit Sw) (t + 1) H keyMidC2 (envG Sw (t + 1)) s >>= fun s =>
          Node.runAll (explutCircuit Sw) (t + 1) H keyEnd (envG Sw (t + 1)) s) := by
  refine good_bind NF (hC1 msk Fb p H NF hc s hP) fun s1 h1 => ?_
  obtain ⟨h1, hv1⟩ := h1
  refine good_bind NF (hC2 msk Fb p H NF hc s1 h1) fun s2 h2 => ?_
  obtain ⟨hf2, hv2, hk2⟩ := h2
  exact hE H NF hc _ (length_skWord Sw (t + 1) _ _) s2 hf2 (hv2.trans (hv1.trans hv)) hk2

/-- The coins of `keyMidB`: one tape for all the coefficients of the key. -/
noncomputable def Gk (t : ℕ) : ProbComp (List Bool) :=
  Program.coins (envG Sw (t + 1) "KC" * (dims Sw (t + 1)).N *
    Dyadic.tapeBits (14 * envG Sw (t + 1) "u"))

/-- **The perturbation stage**: `keyMidB` draws `Gk` and writes the perturbation `pB` into
`key`. -/
theorem stageB (t : ℕ) (msk : MSKt (dims Sw (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1))) (s : Store)
    (hQ : QA t msk Fb s) :
    ∃ σ : List Bool → Store,
      Node.runAll (explutCircuit Sw) (t + 1) (Program.handler (ops := 0)) keyMidB (envG Sw (t + 1)) s =
        (OptionT.lift (ProbOracleComp.sample (Gk t)) >>= fun b => pure (σ b) : PM 0 Store) ∧
      ∀ b, PreC Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (14 * envG Sw (t + 1) "u") b) (σ b) ∧
        (σ b).lookup "vok" = some #[1] := by
  obtain ⟨hf, hv, hm, htr, hA, hg, hkey, hz, hyk, hgk, htg, hsB, hsT⟩ := hQ
  obtain ⟨σ, hσ, hrun⟩ := run_keyMidB Sw (t + 1) (Program.handler (ops := 0)) (envD_N Sw (t + 1))
    (envD_K Sw (t + 1)) hf hkey
  refine ⟨σ, ?_, fun b => ?_⟩
  · rw [hrun]
    rfl
  · obtain ⟨h1, h2, h3⟩ := hσ b
    have hk' := hasR_congr h2 (fun r hr => (keyF_pB (dims Sw (t + 1)) _ b
      (by rw [← envD_KC]; exact hr)).symm)
    exact ⟨⟨h1, hasR_of_lookup (h3 _ (by decide)) hm, hasR_of_lookup (h3 _ (by decide)) htr,
      hasR_of_lookup (h3 _ (by decide)) hA, hasR_of_lookup (h3 _ (by decide)) hg, hk',
      hasR_of_lookup (h3 _ (by decide)) hz, ⟨0, hasR_of_lookup (h3 _ (by decide)) hyk⟩,
      ⟨0, hasR_of_lookup (h3 _ (by decide)) hgk⟩, ⟨0, hasR_of_lookup (h3 _ (by decide)) htg⟩,
      ⟨0, hasR_of_lookup (h3 _ (by decide)) hsB⟩, ⟨0, hasR_of_lookup (h3 _ (by decide)) hsT⟩⟩,
      (h3 _ (by decide)).trans hv⟩

theorem eval_coins_eq (n : ℕ) : ProbComp.eval (Program.coins n) = Samplers.coins n := by
  rw [eval_coins]; rfl

/-- The output word of `keyGen` on the perturbation `p`. -/
noncomputable def outWord (t : ℕ) (msk : MSKt (dims Sw (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1)))
    (p : Keyt (dims Sw (t + 1))) : List Bool :=
  encodeTuple [skWord (dims Sw (t + 1)) msk.mpk (keyOut Sw (t + 1) msk Fb p)]

/-- **The law of the coins of `keyMidB`, mapped to the output word.** -/
theorem gk_law (t : ℕ) (h : Keyt (dims Sw (t + 1)) → List Bool) :
    (ProbComp.eval (Gk t)).map (fun b => h (pB (dims Sw (t + 1)) (14 * envG Sw (t + 1) "u") b)) =
      (MP12.perturb (dims Sw (t + 1)) (MP12.level Sw (t + 1))).map h := by
  unfold Gk
  rw [envD_KC, envD_u, eval_coins_eq, ← law_pB (dims Sw (t + 1)) (MP12.level Sw (t + 1)),
    PMF.map_comp]
  rfl

/-- **The finished perturbation is `MP12.realLaw`.** -/
theorem law_final (S κ : ℕ) (msk : MSKt (dims S κ) κ) (Fb : BP (Pos κ)) :
    (MP12.perturb (dims S κ) (MP12.level S κ)).map (fun p =>
        encodeTuple [skWord (dims S κ) msk.mpk (keyOut S κ msk Fb p)]) =
      (MP12.realLaw (dims S κ) (MP12.level S κ) msk Fb).map fun k =>
        encodeTuple [skWord (dims S κ) msk.mpk k] := by
  unfold MP12.realLaw MP12.finiteLaw
  rw [PMF.map_comp]
  rfl

end KGB

open KGB in
/-- **`KeyGenSpec` from its parts.** -/
theorem keyGenSpec_of (hH : HeadPart) (hA : ∀ S κ, PartA S κ) (hC1 : ∀ S κ, PartC1 S κ)
    (hC2 : ∀ S κ, PartC2 S κ) (hE : ∀ S κ, EndPart S κ) (hW : WordPart) : KeyGenSpec := by
  intro t msk F
  dsimp only [Dk] at msk ⊢
  obtain ⟨a, halg, hin, hout, hbody⟩ := algorithm?_keyGen Sw
  generalize hx : encodeTuple [given (t + 1), mskWord (Dk (t + 1)) msk,
    Growing.tableWord Growing.width_pos (t + 1) F] = x
  have hw : Program.wordIn (Program.shapes (explutCircuit Sw) (t + 1) a.inputs) x =
      [chunks (envG Sw (t + 1) "Kin") 1 x,
        [min x.length (envG Sw (t + 1) "Kin" * 1) % 2 ^ envG Sw (t + 1) "Wl"]] := by
    rw [hin, shapes_keyIn, wordIn_two]
  have hfit : (explutCircuit Sw).inputsFit (t + 1) a.inputs
      ((Program.wordIn (Program.shapes (explutCircuit Sw) (t + 1) a.inputs) x).map List.toArray) =
        true := by
    rw [hw, hin]
    simp only [Implementation.inputsFit, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, bufsf_kin, bufsf_klen, Bool.and_true]
    simp only [List.size_toArray, length_chunks, List.toList_toArray, Size.eval, beq_self_eq_true,
      Bool.true_and, all_chunks, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]
    rw [Bool.and_eq_true]
    exact ⟨all_chunks _ _ _, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  have hs0 : (explutCircuit Sw).initStore (t + 1) a.inputs
      ((Program.wordIn (Program.shapes (explutCircuit Sw) (t + 1) a.inputs) x).map List.toArray) =
        initK t x := by
    rw [hw, hin]; rfl
  have hfit0 : Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) (initK t x) := by
    rw [← hs0]; exact fits_initStore (explutCircuit Sw) (t + 1) _ _ hfit
  set Fb := Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t) with hFb
  show (⟨explutCircuit Sw, "keyGen", t + 1⟩ : Program).run x = _
  rw [program_run_eq_law halg x (by rw [hw, hin]; rfl) hfit (Gk t)
    (fun b => [(koutOf Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (14 * envG Sw (t + 1) "u") b)).toArray,
      #[(2 * envG Sw (t + 1) "Lsk" + 1) % 2 ^ envG Sw (t + 1) "Wl"]])
    (Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyHead (envG Sw (t + 1)) (initK t x) >>=
      fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidA (envG Sw (t + 1)) s)
    (Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidB (envG Sw (t + 1)))
    (fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidC1 (envG Sw (t + 1)) s >>=
      fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidC2 (envG Sw (t + 1)) s >>=
        fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyEnd (envG Sw (t + 1)) s)
    ?_ (hx ▸ good_headA hH t (hA Sw (t + 1)) msk F Program.handler (nfOpt 0) nfOpt_coins
      (hx ▸ hfit0))
    (fun b s => PreC Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (14 * envG Sw (t + 1) "u") b) s ∧
      s.lookup "vok" = some #[1])
    (fun s hQ => stageB t msk Fb s hQ)
    (fun b s hP => good_mono _ (fun s' h => by rw [hout]; simp [Store.get, h.1, h.2])
      (good_rest t (hC1 Sw (t + 1)) (hC2 Sw (t + 1)) (hE Sw (t + 1)) msk Fb _ Program.handler
        (nfOpt 0) nfOpt_coins s hP.1 hP.2))]
  · rw [hout, shapes_keyOut]
    have hfun : (fun b : List Bool => Program.wordOf
        ((List.map Array.toList
          [(koutOf Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (14 * envG Sw (t + 1) "u") b)).toArray,
            #[(2 * envG Sw (t + 1) "Lsk" + 1) % 2 ^ envG Sw (t + 1) "Wl"]]).zip
          (List.map (fun x => x.2) [(2 * envG Sw (t + 1) "Lsk" + 1, 1), (1, envG Sw (t + 1) "Wl")]))) =
        fun b => outWord t msk Fb (pB (dims Sw (t + 1)) (14 * envG Sw (t + 1) "u") b) := by
      funext b
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
        List.toList_toArray]
      exact hW (t + 1) _ (length_skWord Sw (t + 1) _ _)
    rw [hfun, gk_law t (outWord t msk Fb)]
    exact law_final Sw (t + 1) msk Fb
  · rw [hbody, hs0, Node.run_seq, keyMid_split]
    simp only [Node.runAll_append, bind_assoc]

end AdvancedCryptography.ExpLUT.Arch
