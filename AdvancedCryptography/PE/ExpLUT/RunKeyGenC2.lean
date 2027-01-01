import PE.ExpLUT.RunKeyGenC2Steps

/-!
# Part C2 of `keyGen`: the key and the framed secret key word

* `run_out`: the two `Unpack`s and `Frame` write the framed secret key word into `kout`;
* `partC2`: the run of `keyMidC2` from `PreC2`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

namespace KGC2

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Keyt (dims S κ))

include hc in
/-- **The output**: the two unpacked words, framed into `kout`. -/
theorem run_out (k : Keyt (dims S κ)) {s : Store} (hfit : Fits (explutCircuit S) κ (envG S κ) s)
    (hmpk : HasR (dims S κ).N (dims S κ).K s "mpk" (envG S κ "P") (mpkF (dims S κ) msk.mpk))
    (hkey : HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC") (keyF (dims S κ) k)) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ c, c ≠ "wS" → c ≠ "kout" → s'.lookup c = s.lookup c) ∧
        s'.lookup "kout" = some (bitsToNats (frameBits (skWord (dims S κ) msk.mpk k))).toArray)
      (Node.run (explutCircuit S) κ H unp1 (envG S κ) s >>= fun s5 =>
        Node.run (explutCircuit S) κ H unp2 (envG S κ) s5 >>= fun s6 =>
          Node.run (explutCircuit S) κ H frameN (envG S κ) s6) := by
  have hsafe := safe_C2 S κ
  rw [keyMidC2_eq] at hsafe
  obtain ⟨-, hs1, hs2, hs3, -⟩ := hsafe
  have hN := envD_N S κ
  have hK := envD_K S κ
  have hP := envD_P S κ
  have hKC := envD_KC S κ
  have hLm := envD_Lmpk S κ
  have hLs := envD_Lsk S κ
  rw [hP] at hmpk
  rw [hKC] at hkey
  refine good_bind NF (call1_vals (explutCircuit S) κ H NF hc hs1 hfit
    (Y := bitsToNats (unchunk (dims S κ).K
      (rlist (dims S κ).N (dims S κ).K (nMPK (dims S κ) κ) (mpkF (dims S κ) msk.mpk))))
    fun cs => ?_) fun s5 ⟨hf5, hk5, hw5⟩ => ?_
  · simp only [List.map_cons, List.map_nil, Size.eval, hN, hK, hP]
    show Unpack.meaning _ ((Unpack.inputs.zip _).map _) cs = _
    rw [reads_Unpack, rdRef_hasR (o := 0) hmpk (by simp [Index.eval]) (by omega),
      meaning_Unpack _ _ _ (length_rlist _ _ _ _)]
    simp only [Nat.zero_add]
  have hkey5 := hasR_of_eq hkey (hk5 "key" (by decide))
  refine good_bind NF (call1_vals (explutCircuit S) κ H NF hc hs2 hf5
    (Y := bitsToNats (unchunk (dims S κ).K
      (rlist (dims S κ).N (dims S κ).K (nKey (dims S κ)) (keyF (dims S κ) k))))
    fun cs => ?_) fun s6 ⟨hf6, hk6, hw6⟩ => ?_
  · simp only [List.map_cons, List.map_nil, Size.eval, hN, hK, hKC]
    show Unpack.meaning _ ((Unpack.inputs.zip _).map _) cs = _
    rw [reads_Unpack, rdRef_hasR (o := 0) hkey5 (by simp [Index.eval]) (by omega),
      meaning_Unpack _ _ _ (length_rlist _ _ _ _)]
    simp only [Nat.zero_add]
  -- the word buffer holds both words
  obtain ⟨aW, haW, hzW, -⟩ := hfit "wS" _ (bufsf_wS S)
  have hwS : s6.lookup "wS" = some
      (bitsToNats (unchunk (dims S κ).K (rlist (dims S κ).N (dims S κ).K (nMPK (dims S κ) κ)
          (mpkF (dims S κ) msk.mpk))) ++
        bitsToNats (unchunk (dims S κ).K (rlist (dims S κ).N (dims S κ).K (nKey (dims S κ))
          (keyF (dims S κ) k)))).toArray := by
    rw [hw6 _ (hw5 aW haW)]
    rw [show ({ base := "Lmpk", terms := [] } : Index).eval κ (envG S κ) =
        (bitsToNats (unchunk (dims S κ).K (rlist (dims S κ).N (dims S κ).K (nMPK (dims S κ) κ)
          (mpkF (dims S κ) msk.mpk)))).length by
      simp only [Index.eval, List.map_nil, List.sum_nil, Size.eval, Nat.add_zero, hLm,
        length_bitsToNats, length_unchunk, length_rlist]
      ring, show ({ base := 0, terms := [] } : Index).eval κ (envG S κ) = 0 by simp [Index.eval]]
    refine congrArg some (wr_two aW _ _ ?_)
    rw [hzW]
    simp only [Size.eval, hLs, length_bitsToNats, length_unchunk, length_rlist]
    ring
  rw [bitsToNats_append, words_eq] at hwS
  have hlen : (skWord (dims S κ) msk.mpk k).length = envG S κ "Lsk" := by
    rw [← words_eq, hLs]
    simp only [List.length_append, length_unchunk, length_rlist]
    ring
  refine good_mono NF ?_ (call1_vals (explutCircuit S) κ H NF hc hs3 hf6
    (Y := bitsToNats (frameBits (skWord (dims S κ) msk.mpk k))) fun cs => ?_)
  · rintro s7 ⟨hf7, hk7, hw7⟩
    refine ⟨hf7, fun c h1 h2 => by rw [hk7 c h2, hk6 c h1, hk5 c h1], ?_⟩
    obtain ⟨aK, haK, hzK, -⟩ := hf6 "kout" _ (bufsf_kout S)
    rw [hw7 aK haK, show ({ base := 0, terms := [] } : Index).eval κ (envG S κ) = 0 by
      simp [Index.eval], wr_all _ _ (by
        rw [hzK]; simp only [Size.eval, length_bitsToNats, length_frameBits, hlen])]
  · simp only [List.map_cons, List.map_nil, Size.eval]
    show Frame.meaning _ ((Frame.inputs.zip _).map _) cs = _
    rw [reads_Frame]
    rw [show rdRef κ s6 (envG S κ) { buf := "wS", idx := { base := 0, terms := [] } } (envG S κ "Lsk") =
        bitsToNats (skWord (dims S κ) msk.mpk k) by
      simp [rdRef, hwS, Index.eval, hlen]]
    rw [meaning_Frame _ _ _ hlen]

end Run

end KGC2

/-- **Part C2**: `keyMidC2` computes the key and frames the secret key word. -/
theorem partC2 (S κ : ℕ) : PartC2 S κ := by
  intro msk F p m _ _ _ _ H NF hc s hpre
  have hmpk := hpre.2.1
  rw [KGC2.keyMidC2_eq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (KGC2.run_loop1 S κ H NF hc msk F p s hpre) fun s1 ⟨hf1, hk1, hkey1⟩ => ?_
  have hmpk1 := hasR_of_eq hmpk (hk1 "mpk" (by decide) (by decide) (by decide))
  refine good_mono NF ?_ (KGC2.run_out S κ H NF hc msk _ hf1 hmpk1 hkey1)
  rintro s' ⟨h1, h2, h3⟩
  refine ⟨h1, ?_, h3⟩
  rw [h2 "vok" (by decide) (by decide), hk1 "vok" (by decide) (by decide) (by decide)]

end AdvancedCryptography.ExpLUT.Arch
