import PE.ExpLUT.ReductionOracleKeyChRun

/-!
# The key channel: `key` and `clear1`, and the final contents

Names: the scratch buffers (`kscrL`), the buffers `clear1` zeroes (`kclrL`); the run of `key`
writes only buffers of `kclrL`, `r.ans` and `r.al`. `run_seq_key`: the run of `key` and `clear1`
from the encoding with a query word. `post_zero`: the final contents when `al` holds `zw`, for the
answer `[]`. `key_post_ans`: the contents `ansU` of an answer that fits `Lans`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch

/-- The names of the scratch buffers. -/
def kscrL : List String :=
  (rawNames.map (rp ++ ·)).filter (fun n => !(keptNames.map (rp ++ ·)).contains n) ++ ["r.l"]

/-- The names of the buffers `clear1` zeroes. -/
def kclrL : List String := kscrL.filter fun n => !ansNames.contains n

variable (C : Consts)

theorem kscratch_eq : (scratch C).map (·.name) = kscrL := by
  simp only [scratch, kscrL, ownBufs, rawNames, List.map_append, List.map_cons,
    List.map_nil, cbuf]
  congr 1

theorem kclr1_eq : (clr1 C).map (·.name) = kclrL := by
  rw [kclrL, ← kscratch_eq C, clr1, List.filter_map]
  rfl

theorem kscr_not_val : ∀ b ∈ kscrL, b ∉ valNames := by decide +kernel

theorem kscr_not_excl : ∀ b ∈ kscrL, b ∉ keyExcl := by decide +kernel

theorem kq_clr : ∀ b ∈ ["r.q", "r.ql"], b ∈ kclrL := by decide +kernel

theorem kkept_not_clr : ∀ b ∈ ["r.ans", "r.al", "r.zw", "r.Z"], b ∉ kclrL := by decide +kernel

theorem kclr_scr {b : String} (h : b ∈ kclrL) : b ∈ kscrL := (List.mem_filter.mp h).1

theorem kW_clr : ∀ c ∈ kW C, c ∈ kclrL ∨ c = "r.ans" ∨ c = "r.al" := by
  simp only [kW, keyMid, writesAll, writes, List.append_nil, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]
  decide +kernel

theorem Z_not_kW : "r.Z" ∉ kW C := by
  simp only [kW, keyMid, writesAll, writes, List.append_nil, List.cons_append, List.nil_append,
    List.map_cons, List.map_nil]
  decide

theorem kf_wid {F : String → List ℕ} (hF : KFits C F) {nm nm' : String} {l wd : ℕ}
    (h : (oimp C).buffer? nm = some ⟨nm', .const l, .const wd⟩) : ∀ v ∈ F nm, v < 2 ^ wd := by
  have hmem := List.mem_of_find?_eq_some h
  have hname : nm' = nm := by simpa using List.find?_some h
  subst hname
  have := (hF _ hmem).2
  have hf := find_own C _ (List.mem_filter.mp hmem).1
  simp only [ownW, hf] at this
  simpa [Size.eval] using this

/-- The contents with a scratch buffer have its length. -/
theorem scratchLen_of {G : String → List ℕ} (hG : KFits C G) : ScratchLen C G := by
  intro b hb
  have hname : b.name ∈ kscrL := kscratch_eq C ▸ List.mem_map_of_mem hb
  exact (hG b (List.mem_filter.mpr ⟨mem_ownBuffers_of_scratch C hb,
    by simpa using kscr_not_excl b.name hname⟩)).1

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- **The run of `key` and `clear1`.** -/
theorem run_seq_key (env : String → ℕ) (F : String → List ℕ) (hF : KFits C F) (w : List Bool)
    (hw : w.length ≤ C.L) (hL : C.L < 2 ^ C.W) (hq : F "r.q" = fit C.L (bitsToNats w))
    (hql : F "r.ql" = [w.length % 2 ^ C.W]) (sv : ℕ) (hsel : F "r.sel" = [sv])
    (hZ : F "r.Z" = List.replicate (Zlen C) 0) :
    Run.Good nfNB (fun s' => ∃ G, s' = Eg C (zero1 C G) ++ s.prefixed ap ∧ KFits C G ∧
        (∀ c, c ∉ kW C → G c = F c) ∧
        G "r.al" = if vokV (tpOk (C.oenv "S") (C.oenv "b") (C.oenv "kk") w)
          (decide (bpStates (C.oenv "S") (C.oenv "b")
            ((tableParse (C.oenv "S") (C.oenv "b") (C.oenv "kk") w).getD 1 []) (F "r.xb")
            (C.oenv "kk") ≠ 0)).toNat sv ≠ 0 then F "r.Kn" else F "r.zw")
      (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
        (Eg C F ++ s.prefixed ap)) := by
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  refine good_bind nfNB (run_key C A kA a s env F hF w hw hL hq hql sv hsel) fun s1 h1 => ?_
  obtain ⟨G, rfl, hG, hk, hal⟩ := h1
  rw [run_clear1 C A kA a env s G (scratchLen_of C hG) ((hk _ (Z_not_kW C)).trans hZ), pure_bind]
  exact good_pure nfNB ⟨G, rfl, hG, hk, hal⟩

variable (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ)

theorem kfE_zw : fE C inst il st "r.zw" = [0] := by
  rw [fE_none C inst il st _ (by decide), sL_zw]; rfl

theorem kfE_Z : fE C inst il st "r.Z" = List.replicate (Zlen C) 0 := by
  rw [fE_none C inst il st _ (by decide), ownL_Z]

theorem kfE_Kn : fE C inst il st "r.Kn" = [C.Lsk % 2 ^ C.W] := by simp [fE, ownVal]

theorem kfE_sel : fE C inst il st "r.sel" = [st.attr.isSome.toNat] := by simp [fE, ownVal]

theorem kfE_xb : fE C inst il st "r.xb" =
    (st.sec.map fun σ => (List.ofFn σ.1).map Fin.val).getD (List.replicate (ownL C "r.xb") 0) := by
  have : fE C inst il st "r.xb" =
      (ownVal C inst il st "r.xb").getD (List.replicate (ownL C "r.xb") 0) := by
    unfold fE; cases ownVal C inst il st "r.xb" <;> rfl
  rw [this]; simp [ownVal]

/-- **The encoding with a query word fits** the buffers of `key`. -/
theorem kfits_init (hG : Good C st) (hW : WideEnough C) (w : List Bool) :
    KFits C (qk C (fE C inst il st) w) := by
  intro b hb
  have hb' := (List.mem_filter.mp hb)
  have hown := hb'.1
  have hnx : b.name ≠ "r.il" := by
    intro h; have := hb'.2; rw [h] at this; exact absurd this (by decide)
  by_cases h1 : b.name = "r.ql"
  · rw [h1]
    refine ⟨by simp [qk, ownL_ql], fun v hv => ?_⟩
    simp only [qk, Function.update_self, List.mem_singleton] at hv
    rw [hv, ownW_ql]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · by_cases h2 : b.name = "r.q"
    · rw [h2]
      have e : qk C (fE C inst il st) w "r.q" = fit C.L (bitsToNats w) := by
        simp only [qk, Function.update_of_ne (show "r.q" ≠ "r.ql" by decide), Function.update_self]
      rw [e, ownL_q, ownW_q]
      exact ⟨length_fit _ _, of_eq_true (forall_lt_fit_bitsToNats C.L w)⟩
    · simp only [qk, Function.update_of_ne h1, Function.update_of_ne h2]
      exact ⟨fE_len C inst il st hG b.name, fE_wid C inst il st hW b.name hnx⟩

/-- **The final contents for the answer `[]`**, when `al` holds `zw`. -/
theorem post_zero (w : List Bool) (st' : St C.κ) (hst : ∀ b, fE C inst il st' b = fE C inst il st b)
    (G : String → List ℕ) (hG : KFits C G)
    (hk : ∀ c, c ∉ kW C → G c = qk C (fE C inst il st) w c)
    (hal : G "r.al" = qk C (fE C inst il st) w "r.zw") :
    Post C inst il [] st' (zero1 C G) := by
  have hq := kq_clr
  have hn := kkept_not_clr
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hq hn
  obtain ⟨hq1, hq2⟩ := hq
  obtain ⟨hn1, hn2, hn3, -⟩ := hn
  have hz : ∀ x, x ∉ kclrL → zero1 C G x = G x := by
    intro x hx; simp only [zero1, kclr1_eq, hx, if_false]
  have hqk : ∀ x, x ∉ kclrL → qk C (fE C inst il st) w x = fE C inst il st x := by
    intro x hx
    have h1 : x ≠ "r.ql" := fun h => hx (h ▸ hq2)
    have h2 : x ≠ "r.q" := fun h => hx (h ▸ hq1)
    simp only [qk, Function.update_of_ne h1, Function.update_of_ne h2]
  refine ⟨fun b _ hb1 hb2 => ?_, ?_, ?_, ?_, ?_⟩
  · by_cases hc : b ∈ kclrL
    · simp only [zero1, kclr1_eq, hc, if_true]
      exact (fE_none C inst il st' b (kscr_not_val b (kclr_scr hc))).symm
    · have hkW : b ∉ kW C := by
        intro h
        rcases kW_clr C b h with h' | h' | h'
        · exact hc h'
        · exact hb1 h'
        · exact hb2 h'
      rw [hz b hc, hk b hkW, hqk b hc, hst]
  · rw [hz _ hn2, hal, hqk _ hn3, kfE_zw]; rfl
  · rw [hz _ hn1, kf_len C hG (ob_ans C)]; rfl
  · rw [hz _ hn1]
    intro x hx
    simpa using kf_wid C hG (ob_ans C) x hx
  · simp

/-- **The final contents of an answer** that fits `Lans`. -/
theorem key_post_ans (ans : List Bool) (hle : ans.length ≤ C.Lans) :
    Post C inst il ans st (ansU C (fE C inst il st) ans) := by
  refine ⟨fun b _ hb1 hb2 => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [ansU, Function.update_of_ne hb2, Function.update_of_ne hb1]
  · simp [ansU]
  · simp [ansU, Function.update_of_ne (show "r.ans" ≠ "r.al" by decide)]
  · simp only [ansU, Function.update_of_ne (show "r.ans" ≠ "r.al" by decide),
      Function.update_self]
    intro x hx
    simpa using (of_eq_true (forall_lt_fit_bitsToNats C.Lans ans)) x hx
  · simp only [ansU, Function.update_of_ne (show "r.ans" ≠ "r.al" by decide),
      Function.update_self]
    have h := paddedWordRead C.Lans C.Lans ans hle Nat.lt_two_pow_self
    rwa [fit_of_length (length_fit _ _),
      Nat.mod_eq_of_lt (lt_of_le_of_lt hle Nat.lt_two_pow_self)] at h

end AdvancedCryptography.ExpLUT.Red.Oracle

end
