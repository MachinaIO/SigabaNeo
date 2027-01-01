import PE.ExpLUT.ReductionOracleSelChanNames

/-!
# The selection channel: the run of `sel` and `clear1`

`run_sel`: from the encoding of a good state with the query word `w`, the own algorithm `sel` and
`clear1` draw the selection coins `cs` and end in the store `Eg C (selFin … cs)`; the contents
after the middle are those given by `SelMid'`.
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim

variable (C : Consts) (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ)

theorem fE_getD (b : String) :
    fE C inst il st b = (ownVal C inst il st b).getD (List.replicate (ownL C b) 0) := by
  unfold fE; cases ownVal C inst il st b <;> rfl

theorem fE_sel : fE C inst il st "r.sel" = [st.attr.isSome.toNat] := by simp [fE, ownVal]
theorem fE_Mn : fE C inst il st "r.Mn" = [C.Lmpk % 2 ^ C.W] := by simp [fE, ownVal]

theorem fE_zw : fE C inst il st "r.zw" = [0] := by
  rw [fE_none C inst il st _ (by decide), sL_zw]; rfl

theorem fE_scr (b : String) (hb : b ∈ scrL) : fE C inst il st b = List.replicate (ownL C b) 0 :=
  fE_none C inst il st b (scr_not_val b hb)

theorem fE_Z : fE C inst il st "r.Z" = List.replicate (Zlen C) 0 := by
  rw [fE_none C inst il st _ (by decide), ownL_Z]

theorem fE_xb : fE C inst il st "r.xb" =
    (st.sec.map fun σ => (List.ofFn σ.1).map Fin.val).getD (List.replicate (ownL C "r.xb") 0) := by
  rw [fE_getD]; simp [ownVal]

theorem fE_mpk : fE C inst il st "r.mpk" =
    (st.sec.map fun σ => coefsL C (mpkList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
      (Predicate.attr σ.1) σ.2).1)).getD (List.replicate (ownL C "r.mpk") 0) := by
  rw [fE_getD]; simp [ownVal]

theorem fE_ct : fE C inst il st "r.ct" =
    (st.sec.map fun σ => coefsL C (ctList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
      (Predicate.attr σ.1) σ.2).2)).getD (List.replicate (ownL C "r.ct") 0) := by
  rw [fE_getD]; simp [ownVal]

theorem fE_Zm : fE C inst il st "r.Zm" =
    (st.sec.map fun σ => zmOf C σ.2).getD (List.replicate (ownL C "r.Zm") 0) := by
  rw [fE_getD]; simp [ownVal]

/-- The encoding does not depend on the state except in `sel`, `used`, `xb`, `mpk`, `ct`, `Zm`. -/
theorem fE_congr (st' : St C.κ) (hm : st'.msg = st.msg) (b : String)
    (hb : b ∉ ["r.sel", "r.xb", "r.mpk", "r.ct", "r.Zm"]) :
    fE C inst il st' b = fE C inst il st b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  simp only [fE, ownVal, h1, h2, h3, h4, h5, if_false, hm]

/-! ### The contents before the middle -/

variable (w : List Bool)

/-- The attribute bit of the state. -/
def svOf : ℕ := st.attr.isSome.toNat

/-- The contents after the head. -/
def selF1 : String → List ℕ := headF C (qk C (fE C inst il st) w) w (svOf C st)

theorem selF1_of (b : String) (hb : b ∉ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"]) :
    selF1 C inst il st w b = fE C inst il st b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨h1, h2, h3, h4, h5⟩ := hb
  simp only [selF1, headF, qk, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4, Function.update_of_ne h5]

theorem selF1_len (hG : Good C st) (b : String) (hb : b ∈ ownNames C) :
    (selF1 C inst il st w b).length = ownL C b := by
  by_cases h : b ∈ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl <;>
      simp [selF1, headF, qk, ownL_q, ownL_ql, sL_ok, sL_xb2, sL_go, Size.eval, oenv_kk,
        length_bytesOf, fit]
  · rw [selF1_of C inst il st w b h, fE_len C inst il st hG]

theorem selF1_wid (hW : WideEnough C) (b : String) (hb : b ≠ "r.il") :
    ∀ v ∈ selF1 C inst il st w b, v < 2 ^ ownW C b := by
  by_cases h : b ∈ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl
    · simp only [selF1, headF, qk, Function.update_of_ne (show "r.q" ≠ "r.go" by decide),
        Function.update_of_ne (show "r.q" ≠ "r.xb2" by decide),
        Function.update_of_ne (show "r.q" ≠ "r.ok" by decide),
        Function.update_of_ne (show "r.q" ≠ "r.ql" by decide), Function.update_self, ownW_q]
      exact all_fit (by norm_num) (lt_bitsToNats w)
    · simp only [selF1, headF, qk, Function.update_of_ne (show "r.ql" ≠ "r.go" by decide),
        Function.update_of_ne (show "r.ql" ≠ "r.xb2" by decide),
        Function.update_of_ne (show "r.ql" ≠ "r.ok" by decide), Function.update_self, ownW_ql,
        List.mem_singleton, forall_eq]
      exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · simp only [selF1, headF, Function.update_of_ne (show "r.ok" ≠ "r.go" by decide),
        Function.update_of_ne (show "r.ok" ≠ "r.xb2" by decide), Function.update_self, sW_ok,
        Size.eval, List.mem_singleton, forall_eq, okV]
      exact lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)
    · simp only [selF1, headF, Function.update_of_ne (show "r.xb2" ≠ "r.go" by decide),
        Function.update_self, sW_xb2, Size.eval]
      exact lt_bytesOf _ _
    · simp only [selF1, headF, Function.update_self, sW_go, Size.eval, List.mem_singleton,
        forall_eq, goV]
      exact lt_of_le_of_lt (Bool.toNat_le _) (by norm_num)
  · rw [selF1_of C inst il st w b h]; exact fE_wid C inst il st hW b hb

theorem selF1_xb2 : selF1 C inst il st w "r.xb2" = bytesOf C.κ w := by
  simp [selF1, headF]

theorem selF1_go : selF1 C inst il st w "r.go" = [goV C.κ w (svOf C st)] := by
  simp [selF1, headF]

/-- **The middle applies**: `SelMid'` at the contents after the head. -/
theorem selMid_at (hM : SelMid') (A : Implementation) (kA : ℕ) (a : Algorithm)
    (env : String → ℕ) (s : Store) (hκ : 1 ≤ C.κ) (hW : WideEnough C) (hG : Good C st) :
    ∃ G : List Bool → String → List ℕ,
      (Node.run (rcircuit C A kA a) kA HB (.seq (selMid C)) env
          (Eg C (selF1 C inst il st w) ++ s.prefixed ap)).run =
        (BitString.uniformList (selN C.D C.κ (floodBits C.S C.κ))).map
          (fun cs => some (Eg C (G cs) ++ s.prefixed ap)) ∧
      ∀ cs, cs.length = selN C.D C.κ (floodBits C.S C.κ) →
        G cs "r.mpk2" = coefsL C (mpkList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
          (fun t => (bytesOf C.κ w).getD t 0) cs).1) ∧
        G cs "r.ct2" = coefsL C (ctList (redView C.D C.κ C.S (floodBits C.S C.κ) inst
          (fun t => (bytesOf C.κ w).getD t 0) cs).2) ∧
        G cs "r.Z2" = zmOf C cs ∧
        (∀ b ∈ ownNames C, b ∉ selMidWrites → G cs b = selF1 C inst il st w b) ∧
        (∀ b ∈ ownNames C, (G cs b).length = ownL C b) := by
  have v : ∀ b, b ∉ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"] → b ∉ valNames → b ∈ ownNames C →
      selF1 C inst il st w b = List.replicate (ownL C b) 0 := fun b h1 h2 _ => by
    rw [selF1_of C inst il st w b h1, fE_none C inst il st b h2]
  have e : ∀ b, b ∉ ["r.q", "r.ql", "r.ok", "r.xb2", "r.go"] →
      selF1 C inst il st w b = fE C inst il st b := selF1_of C inst il st w
  refine hM C A kA a env inst (selF1 C inst il st w) s (bytesOf C.κ w) hκ hW
    (fun b hb => selF1_len C inst il st w hG b hb)
    (fun b _ hb => selF1_wid C inst il st w hW b hb)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ (selF1_xb2 C inst il st w) (length_bytesOf _ _)
    (lt_bytesOf _ _)
  all_goals first
    | (rw [e _ (by decide)]; simp [fE, ownVal]; done)
    | skip
  intro b hb hb'
  have hown : b ∈ ownNames C := by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
    exact List.mem_map_of_mem (mem_ownBuffers_of_scratch C hx)
  rw [scratchNames_eq] at hb
  exact v b (by simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb' ⊢; tauto)
    (scr_not_val b hb) hown

/-! ### The contents after the tail -/

section TailF

variable (H : String → List ℕ) (gv sv : ℕ)

theorem tailF_of (b : String) (hb : b ∉ ["r.ans", "r.mpk", "r.ct", "r.Zm", "r.xb", "r.sel", "r.al"]) :
    tailF C H gv sv b = H b := by
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := hb
  simp only [tailF, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3,
    Function.update_of_ne h4, Function.update_of_ne h5, Function.update_of_ne h6,
    Function.update_of_ne h7]

theorem tailF_ans : tailF C H gv sv "r.ans" =
    fit (C.oenv "P" * C.oenv "N" * C.oenv "K") (bitsToNats (unchunk (C.oenv "K") (H "r.mpk2"))) ++
      (H "r.ans").drop (C.oenv "P" * C.oenv "N" * C.oenv "K") := by
  simp [tailF]

theorem tailF_mpk : tailF C H gv sv "r.mpk" = if gv != 0 then H "r.mpk2" else H "r.mpk" := by
  simp [tailF]
theorem tailF_ct : tailF C H gv sv "r.ct" = if gv != 0 then H "r.ct2" else H "r.ct" := by
  simp [tailF]
theorem tailF_Zm : tailF C H gv sv "r.Zm" = if gv != 0 then H "r.Z2" else H "r.Zm" := by
  simp [tailF]
theorem tailF_xb : tailF C H gv sv "r.xb" = if gv != 0 then H "r.xb2" else H "r.xb" := by
  simp [tailF]
theorem tailF_sel : tailF C H gv sv "r.sel" = [(sv != 0 || gv != 0).toNat] := by
  simp [tailF]
theorem tailF_al : tailF C H gv sv "r.al" = if gv ≠ 0 then H "r.Mn" else H "r.zw" := by
  simp [tailF]

theorem tailF_len (hlen : ∀ b ∈ ownNames C, (H b).length = ownL C b) (b : String)
    (hb : b ∈ ownNames C) : (tailF C H gv sv b).length = ownL C b := by
  have m := mem_own_s C
  have L : ∀ x, x ∈ ownNames C → (H x).length = ownL C x := hlen
  by_cases h : b ∈ ["r.ans", "r.mpk", "r.ct", "r.Zm", "r.xb", "r.sel", "r.al"]
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [tailF_ans, List.length_append, length_fit, List.length_drop, L _ hb, ownL_ans]
      have := PNK_le_Lans C
      omega
    · rw [tailF_mpk]; split
      · rw [L _ (m _ (by simp)), sL_mpk2, sL_mpk]
      · exact L _ hb
    · rw [tailF_ct]; split
      · rw [L _ (m _ (by simp)), sL_ct2, sL_ct]
      · exact L _ hb
    · rw [tailF_Zm]; split
      · rw [L _ (m _ (by simp)), sL_Z2, sL_Zm]
      · exact L _ hb
    · rw [tailF_xb]; split
      · rw [L _ (m _ (by simp)), sL_xb2, sL_xb]
      · exact L _ hb
    · rw [tailF_sel, sL_sel]; rfl
    · rw [tailF_al, ownL_al]; split
      · rw [L _ (m _ (by simp)), sL_Mn]; rfl
      · rw [L _ (m _ (by simp)), sL_zw]; rfl
  · rw [tailF_of C H gv sv b h]; exact L _ hb

end TailF

end AdvancedCryptography.ExpLUT.Red.Oracle

end
