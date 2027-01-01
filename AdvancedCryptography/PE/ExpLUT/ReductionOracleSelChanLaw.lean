import PE.ExpLUT.ReductionOracleSelChanRun

/-!
# The selection channel: the law of the run

`run_sel`: the run of `sel` and `clear1` from the encoding of a good state with the query word
`w` draws the selection coins and ends in `Eg C (selFin … cs)`.
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

variable (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (w : List Bool)

/-- The final contents for the coins `cs`, from the contents `G cs` after the middle. -/
def selFin (G : List Bool → String → List ℕ) (cs : List Bool) : String → List ℕ :=
  zero1 C (tailF C (G cs) (goV C.κ w (svOf C st)) (svOf C st))

/-- What the middle leaves for the coins `cs`. -/
def MidOK (G : List Bool → String → List ℕ) (cs : List Bool) : Prop :=
  G cs "r.mpk2" = coefsL C (mpkList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
    (fun t => (bytesOf C.κ w).getD t 0) cs).1) ∧
  G cs "r.ct2" = coefsL C (ctList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
    (fun t => (bytesOf C.κ w).getD t 0) cs).2) ∧
  G cs "r.Z2" = zmOf C cs ∧
  (∀ b ∈ ownNames C, b ∉ selMidWrites → G cs b = selF1 C inst il st w b) ∧
  (∀ b ∈ ownNames C, (G cs b).length = ownL C b)

theorem svOf_lt : svOf C st < 2 := by
  unfold svOf; exact lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)

theorem goV_lt (sv : ℕ) : goV C.κ w sv < 2 := by
  unfold goV; exact lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)

/-- The tail and `clear1` after the middle. -/
theorem run_after (A : Implementation) (kA : ℕ) (a : Algorithm) (env : String → ℕ) (s : Store)
    (hW : WideEnough C) (G : List Bool → String → List ℕ) (cs : List Bool)
    (hG : MidOK C inst il st w G cs) :
    Node.run (rcircuit C A kA a) kA HB (.seq (selTail C)) env (Eg C (G cs) ++ s.prefixed ap) >>=
        (fun s' => Node.run (rcircuit C A kA a) kA HB (clear1 C) env s') =
      pure (Eg C (selFin C st w G cs) ++ s.prefixed ap) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hG
  have m := mem_own_s C
  have fr : ∀ b, b ∈ ownNames C → b ∉ selMidWrites →
      b ∉ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"] → G cs b = fE C inst il st b :=
    fun b hb h h' => by rw [h4 b hb h, selF1_of C inst il st w b h']
  have hK : C.oenv "K" = C.D.K := oenv_K_eq C
  have wf : ∀ b, b ≠ "r.il" → ∀ v ∈ fE C inst il st b, v < 2 ^ ownW C b :=
    fun b hb => fE_wid C inst il st hW b hb
  rw [run_tail C A kA a env s (G cs) (goV C.κ w (svOf C st)) (svOf C st) (goV_lt C w _)
    (svOf_lt C st)
    (by rw [h4 _ (m _ (by simp)) (by decide), selF1_go])
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide), fE_sel]; rfl)
    h5
    (by rw [h1, hK]; exact lt_coefsL' C _)
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide)]
        have := wf "r.mpk" (by decide); rwa [sW_mpk] at this)
    (by rw [h2, hK]; exact lt_coefsL' C _)
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide)]
        have := wf "r.ct" (by decide); rwa [sW_ct] at this)
    (by rw [h3, hK]; exact lt_coefsL' C _)
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide)]
        have := wf "r.Zm" (by decide); rwa [sW_Zm] at this)
    (by rw [h4 _ (m _ (by simp)) (by decide), selF1_xb2]; exact lt_bytesOf _ _)
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide)]
        have := wf "r.xb" (by decide); rwa [sW_xb] at this)
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide)]
        have := wf "r.Mn" (by decide); rwa [sW_Mn, Size.eval, oenv_Wq] at this)
    (by rw [fr _ (m _ (by simp)) (by decide) (by decide)]
        have := wf "r.zw" (by decide); rwa [sW_zw, Size.eval, oenv_Wq] at this), pure_bind]
  rw [run_clear1 C A kA a env s _ (fun b hb => tailF_len C _ _ _ h5 b.name
    (List.mem_map_of_mem (mem_ownBuffers_of_scratch C hb)))
    (by rw [tailF_of C _ _ _ _ (by decide), fr _ (m _ (by simp)) (by decide) (by decide), fE_Z])]
  rfl

/-- **The run of `sel` and `clear1`**. -/
theorem run_sel (hM : SelMid') (A : Implementation) (kA : ℕ) (a : Algorithm)
    (env : String → ℕ) (s : Store) (hκ : 1 ≤ C.κ) (hW : WideEnough C) (hG : Good C st)
    (hw : w.length ≤ C.L) :
    ∃ G : List Bool → String → List ℕ,
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "sel", clear1 C]) env
          (Eg C (qk C (fE C inst il st) w) ++ s.prefixed ap)).run =
        (BitString.uniformList (selN C.D C.κ (floodBits C.S C.κ))).map
          (fun cs => some (Eg C (selFin C st w G cs) ++ s.prefixed ap)) ∧
      ∀ cs, cs.length = selN C.D C.κ (floodBits C.S C.κ) → MidOK C inst il st w G cs := by
  obtain ⟨G, hrun, hGf⟩ := selMid_at C inst il st w hM A kA a env s hκ hW hG
  refine ⟨G, ?_, hGf⟩
  have m := mem_own_s C
  have hH := run_head C A kA a env s (qk C (fE C inst il st) w) w (svOf C st) hw hW
    (by simp [qk]) (by simp [qk])
    (by rw [qk, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      fE_len C inst il st hG, sL_ok]; rfl)
    (by rw [qk, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      fE_len C inst il st hG, sL_xb2, Size.eval, oenv_kk])
    (by rw [qk, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      fE_len C inst il st hG, sL_go]; rfl)
    (by rw [qk, Function.update_of_ne (by decide), Function.update_of_ne (by decide), fE_sel]; rfl)
    (svOf_lt C st)
  rw [Node.run_seq] at hH hrun
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil, ownNode_sel, bind_pure]
  rw [Node.runAll_append, Node.runAll_append, hH, pure_bind, bind_assoc, OptionT.run_bind,
    show headF C (qk C (fE C inst il st) w) w (svOf C st) = selF1 C inst il st w from rfl, hrun]
  simp only [Option.elimM]
  change PMF.bind (PMF.map _ _) _ = _
  rw [PMF.bind_map, ← PMF.bind_pure_comp]
  refine Cslib.Probability.PMF.bind_congr_on_support _ _ _ fun cs hcs => ?_
  have ha := run_after C inst il st w A kA a env s hW G cs
    (hGf cs (BitString.length_of_mem_support_uniformList hcs))
  rw [Node.run_seq] at ha
  simp only [Function.comp_apply, Option.elim]
  rw [ha, OptionT.run_pure]
  rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
