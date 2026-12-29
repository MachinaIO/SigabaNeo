import PE.ExpLUT.RunKeyGenLaw

noncomputable section

/-!
# `KeyGenSpec` from its parts

`keyGenSpec_of`: the parts `HeadPart`, `PartA`, `PartC1`, `PartC2`, `EndPart` and `WordPart`,
with the exact run of `keyMidB` (`run_keyMidB`) and the law of its proposal (`law_pB`), give
`KeyGenSpec`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Cslib.Probability Dim
open AdvancedCryptography.PE.BranchingProgram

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
    ["fok", "wM", "mpk", "tr", "kin", "kin", "flen", "wT", "flen", "tok", "vok", "tab", "mode", "vok", "vok"] :=
  rfl

theorem not_head {c : String}
    (h : c ∉ ["fok", "wM", "mpk", "tr", "kin", "kin", "flen", "wT", "flen", "tok", "vok", "tab", "mode", "vok",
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

/-- The rest of `keyMid` and `keyEnd`: the key word of the proposal `p`. -/
theorem good_rest (t : ℕ) (hC1 : PartC1 Sw (t + 1)) (hC2 : PartC2 Sw (t + 1)) (hE : EndPart Sw (t + 1))
    (msk : MSKt (dims Sw (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1)))
    (p : Samplers.PI (dims Sw (t + 1)) → Rg (dims Sw (t + 1)))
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

/-- The coins of `keyMidB`: each block of `keyMidB` is `m̄` draws of `N B` coins, joined. -/
noncomputable def Gk (t : ℕ) : ProbComp ((ℕ → List Bool) × List Bool) :=
  drawsM (drawsM (Program.coins (1 * (dims Sw (t + 1)).N * envG Sw (t + 1) "bxB"))
      (envG Sw (t + 1) "mb") >>= fun h =>
        pure (joinB ((dims Sw (t + 1)).N * envG Sw (t + 1) "bxB") (envG Sw (t + 1) "mb") h))
      (envG Sw (t + 1) "W") >>= fun g =>
    Program.coins ((envG Sw (t + 1) "W" * envG Sw (t + 1) "J2" * envG Sw (t + 1) "C2" +
      envG Sw (t + 1) "C2") * (dims Sw (t + 1)).N * envG Sw (t + 1) "bxB") >>= fun c2 =>
    pure (g, c2)

theorem blkM_handler (N B mb : ℕ) :
    blkM (Program.handler (ops := 0)) N B mb =
      OptionT.lift (ProbOracleComp.sample (drawsM (Program.coins (1 * N * B)) mb >>= fun h =>
        pure (joinB (N * B) mb h))) := by
  unfold blkM
  show drawsM (OptionT.lift (ProbOracleComp.sample (Program.coins _))) _ >>= _ = _
  rw [drawsM_lift, drawsM_sample]
  simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, ← optionT_lift_bind,
    optionT_lift_pure]

/-- **The proposal stage**: `keyMidB` draws `Gk` and writes the proposal `pB` into `key`. -/
theorem stageB (t : ℕ) (msk : MSKt (dims Sw (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1))) (s : Store)
    (hQ : QA t msk Fb s) :
    ∃ σ : ((ℕ → List Bool) × List Bool) → Store,
      Node.runAll (explutCircuit Sw) (t + 1) (Program.handler (ops := 0)) keyMidB (envG Sw (t + 1)) s =
        (OptionT.lift (ProbOracleComp.sample (Gk t)) >>= fun b => pure (σ b) : PM 0 Store) ∧
      ∀ b, PreC Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (envG Sw (t + 1) "bxB") b.1 b.2) (σ b) ∧
        (σ b).lookup "vok" = some #[1] := by
  obtain ⟨hf, hv, hm, htr, hA, hg, hkey, hz, hyk, hgk, htg, hsB, hsT⟩ := hQ
  obtain ⟨σ, hσ, hrun⟩ := run_keyMidB Sw (t + 1) (Program.handler (ops := 0)) (envD_N Sw (t + 1))
    (envD_K Sw (t + 1)) hf hkey
  refine ⟨fun b => σ b.1 b.2, ?_, fun b => ?_⟩
  · rw [hrun, blkM_handler, drawsM_lift, drawsM_sample]
    show _ >>= (fun g => OptionT.lift (ProbOracleComp.sample (Program.coins _)) >>= _) = _
    rw [Gk]
    simp only [ProbOracleComp.sample_bind, ProbOracleComp.sample_pure, ← optionT_lift_bind,
      optionT_lift_pure, bind_assoc, pure_bind, LawfulFailure.pure_eq]
  · obtain ⟨h1, h2, h3⟩ := hσ b.1 b.2
    have e1 : envG Sw (t + 1) "BC" = nBC (dims Sw (t + 1)) := by
      rw [env_BC, envD_mb, envD_K]; rfl
    have e4 : envG Sw (t + 1) "kE" = kE (dims Sw (t + 1)) := by
      rw [env_kE, envD_W, e1]; rfl
    have e5 : envG Sw (t + 1) "W" * envG Sw (t + 1) "J2" * envG Sw (t + 1) "C2" +
        envG Sw (t + 1) "C2" = nE2 (dims Sw (t + 1)) := by
      rw [envD_W, env_J2, env_C2, envD_b, envD_K]; simp only [nE2, nJ2, nC2]; ring
    rw [e5, e4, e1, envD_mb, envD_W] at h2
    have hk' := hasR_congr h2 (fun r hr => keyB_eq (dims Sw (t + 1)) _ b.1 b.2 r
      (by rw [← envD_KC]; exact hr))
    exact ⟨⟨h1, hasR_of_lookup (h3 _ (by decide)) hm, hasR_of_lookup (h3 _ (by decide)) htr,
      hasR_of_lookup (h3 _ (by decide)) hA, hasR_of_lookup (h3 _ (by decide)) hg, hk',
      hasR_of_lookup (h3 _ (by decide)) hz, ⟨0, hasR_of_lookup (h3 _ (by decide)) hyk⟩,
      ⟨0, hasR_of_lookup (h3 _ (by decide)) hgk⟩, ⟨0, hasR_of_lookup (h3 _ (by decide)) htg⟩,
      ⟨0, hasR_of_lookup (h3 _ (by decide)) hsB⟩, ⟨0, hasR_of_lookup (h3 _ (by decide)) hsT⟩⟩,
      (h3 _ (by decide)).trans hv⟩

theorem eval_coins_eq (n : ℕ) : ProbComp.eval (Program.coins n) = Samplers.coins n := by
  rw [eval_coins]; rfl

/-- The output word of `keyGen` on the proposal `p`. -/
noncomputable def outWord (t : ℕ) (msk : MSKt (dims Sw (t + 1)) (t + 1)) (Fb : BP (Pos (t + 1)))
    (p : Samplers.PI (dims Sw (t + 1)) → Rg (dims Sw (t + 1))) : List Bool :=
  encodeTuple [skWord (dims Sw (t + 1)) msk.mpk (keyOfOutput (boxOut Sw (t + 1) msk Fb p))]

/-- **The law of the coins of `keyMidB`, mapped to the output word.** -/
theorem gk_law (t : ℕ) (h : (Samplers.PI (dims Sw (t + 1)) → Rg (dims Sw (t + 1))) → List Bool) :
    (ProbComp.eval (Gk t)).map (fun b => h (pB (dims Sw (t + 1)) (envG Sw (t + 1) "bxB") b.1 b.2)) =
      (PMF.uniformOfFinset (Samplers.Big Sw (t + 1)) (Samplers.Big_nonempty Sw (t + 1))).map h := by
  have e5 : envG Sw (t + 1) "W" * envG Sw (t + 1) "J2" * envG Sw (t + 1) "C2" +
      envG Sw (t + 1) "C2" = nE2 (dims Sw (t + 1)) := by
    rw [envD_W, env_J2, env_C2, envD_b, envD_K]; simp only [nE2, nJ2, nC2]; ring
  unfold Gk
  rw [e5, envD_mb, envD_W, envD_bxB]
  show _ = PMF.map h (PMF.uniformOfFinset (Samplers.bigBox (dims Sw (t + 1)) (boxBits Sw (t + 1))
      (Samplers.two_pow_boxBits_le_q Sw (t + 1))) (Samplers.bigBox_nonempty _ _ _))
  rw [← law_pB (dims Sw (t + 1)) (boxBits Sw (t + 1)) (Samplers.two_pow_boxBits_le_q Sw (t + 1))]
  simp only [ProbComp.eval_bind, eval_drawsM, ProbComp.eval_pure, eval_coins_eq, PMF.map_bind,
    PMF.pure_map, PMF.map_comp, drawsP_joinB']
  refine congrArg _ (funext fun g => ?_)
  rw [← PMF.bind_pure_comp]
  rfl

theorem map_three {α β γ δ : Type} (U : PMF α) (f : α → β) (g : β → γ) (h : γ → δ)
    (F : α → δ) (hF : ∀ a, F a = h (g (f a))) : U.map F = ((U.map f).map g).map h := by
  rw [_root_.PMF.map_comp, _root_.PMF.map_comp]
  exact congrArg (fun k => PMF.map k U) (funext hF)

/-- The pointwise step of one try of box rejection, with the instances of `boxSample`. -/
def bfn {P Y Z : Type} [AddCommGroup P] [AddCommGroup Y] [DecidableEq P] (Small : Finset P)
    (F : P →+ Y) (dec : Y → Z) (T : Z → P) (u : Y) (p : P) : Option (P × Z) :=
  if p - T (dec (u - F p)) ∈ Small then some (p - T (dec (u - F p)), dec (u - F p)) else none

theorem boxSample_eq {P Y Z : Type} [AddCommGroup P] [AddCommGroup Y] [DecidableEq P]
    (Big : Finset P) (hBig : Big.Nonempty) (Small : Finset P) (F : P →+ Y) (dec : Y → Z)
    (T : Z → P) (u : Y) :
    SigabaNeo.Lattices.boxSample Big hBig Small F dec T u =
      (PMF.uniformOfFinset Big hBig).map (bfn Small F dec T u) := rfl

/-- `boxOut` over an abstract `D` is `bfn` with the instances of `boxSample`. -/
theorem ite_bridgeD (D : Dims) {κ : ℕ} (Small : Finset (Samplers.PI D → Rg D))
    (dec : (Fin (setting D).E.W → Rg D) → Samplers.ZI D → Rg D) (msk : MSKt D κ)
    (Fb : BP (Pos κ)) (p : Samplers.PI D → Rg D) :
    (if p - realTrap msk.T (dec (keyTarget msk.mpk - pubShort (helperMap D) msk.mpk Fb p))
        ∈ Small then
      some (p - realTrap msk.T (dec (keyTarget msk.mpk - pubShort (helperMap D) msk.mpk Fb p)),
        dec (keyTarget msk.mpk - pubShort (helperMap D) msk.mpk Fb p))
    else none) =
      @bfn _ _ _ (@Pi.addCommGroup _ _ fun _ => @Ring.toAddCommGroup _ CommRing.toRing)
        (@Pi.addCommGroup _ _ fun _ => @Ring.toAddCommGroup _ CommRing.toRing) _
        Small (pubShort (helperMap D) msk.mpk Fb) dec (realTrap msk.T) (keyTarget msk.mpk) p := rfl

theorem boxOut_def (S κ : ℕ) (msk : MSKt (dims S κ) κ) (Fb : BP (Pos κ))
    (p : Samplers.PI (dims S κ) → Rg (dims S κ)) :
    boxOut S κ msk Fb p =
      if p - realTrap msk.T (Samplers.dec S κ (keyTarget msk.mpk -
          (pubShort (helperMap (dims S κ)) msk.mpk Fb) p)) ∈ Samplers.Small S κ then
        some (p - realTrap msk.T (Samplers.dec S κ (keyTarget msk.mpk -
            (pubShort (helperMap (dims S κ)) msk.mpk Fb) p)),
          Samplers.dec S κ (keyTarget msk.mpk - (pubShort (helperMap (dims S κ)) msk.mpk Fb) p))
      else none := rfl

/-- **One try of box rejection on the uniform proposal is `keyGenLaw`** (over abstract sizes). -/
theorem law_final (S κ : ℕ) (msk : MSKt (dims S κ) κ) (Fb : BP (Pos κ)) :
    (PMF.uniformOfFinset (Samplers.Big S κ) (Samplers.Big_nonempty S κ)).map (fun p =>
        encodeTuple [skWord (dims S κ) msk.mpk (keyOfOutput (boxOut S κ msk Fb p))]) =
      (keyGenLaw (Samplers.Big S κ) (Samplers.Small S κ) (Samplers.Big_nonempty S κ)
          (Samplers.dec S κ) (helperMap (dims S κ)) msk Fb).map fun k =>
        encodeTuple [skWord (dims S κ) msk.mpk k] := by
  simp only [keyGenLaw, keyLaw, boxSample_eq]
  refine map_three _ _ _ _ _ fun p => ?_
  rw [(boxOut_def S κ msk Fb p).trans (ite_bridgeD (dims S κ) (Samplers.Small S κ)
    (Samplers.dec S κ) msk Fb p)]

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
    (fun b => [(koutOf Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (envG Sw (t + 1) "bxB") b.1 b.2)).toArray,
      #[(2 * envG Sw (t + 1) "Lsk" + 1) % 2 ^ envG Sw (t + 1) "Wl"]])
    (Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyHead (envG Sw (t + 1)) (initK t x) >>=
      fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidA (envG Sw (t + 1)) s)
    (Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidB (envG Sw (t + 1)))
    (fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidC1 (envG Sw (t + 1)) s >>=
      fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyMidC2 (envG Sw (t + 1)) s >>=
        fun s => Node.runAll (explutCircuit Sw) (t + 1) Program.handler keyEnd (envG Sw (t + 1)) s)
    ?_ (hx ▸ good_headA hH t (hA Sw (t + 1)) msk F Program.handler (nfOpt 0) nfOpt_coins
      (hx ▸ hfit0))
    (fun b s => PreC Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (envG Sw (t + 1) "bxB") b.1 b.2) s ∧
      s.lookup "vok" = some #[1])
    (fun s hQ => stageB t msk Fb s hQ)
    (fun b s hP => good_mono _ (fun s' h => by rw [hout]; simp [Store.get, h.1, h.2])
      (good_rest t (hC1 Sw (t + 1)) (hC2 Sw (t + 1)) (hE Sw (t + 1)) msk Fb _ Program.handler
        (nfOpt 0) nfOpt_coins s hP.1 hP.2))]
  · rw [hout, shapes_keyOut]
    have hfun : (fun b : (ℕ → List Bool) × List Bool => Program.wordOf
        ((List.map Array.toList
          [(koutOf Sw (t + 1) msk Fb (pB (dims Sw (t + 1)) (envG Sw (t + 1) "bxB") b.1 b.2)).toArray,
            #[(2 * envG Sw (t + 1) "Lsk" + 1) % 2 ^ envG Sw (t + 1) "Wl"]]).zip
          (List.map (fun x => x.2) [(2 * envG Sw (t + 1) "Lsk" + 1, 1), (1, envG Sw (t + 1) "Wl")]))) =
        fun b => outWord t msk Fb (pB (dims Sw (t + 1)) (envG Sw (t + 1) "bxB") b.1 b.2) := by
      funext b
      simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left,
        List.toList_toArray]
      exact hW (t + 1) _ (length_skWord Sw (t + 1) _ _)
    rw [hfun, gk_law t (outWord t msk Fb)]
    exact law_final Sw (t + 1) msk Fb
  · rw [hbody, hs0, Node.run_seq, keyMid_split]
    simp only [Node.runAll_append, bind_assoc]

end AdvancedCryptography.ExpLUT.Arch
