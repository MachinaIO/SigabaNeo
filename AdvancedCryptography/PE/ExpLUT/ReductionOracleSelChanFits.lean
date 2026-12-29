import PE.ExpLUT.ReductionOracleSelChanBufs
import PE.ExpLUT.ReductionOracleSelIface
import PE.ExpLUT.RunBits

/-!
# The selection channel: the encoding has the lengths and widths of the own buffers

`fE_len`: in a good state every own buffer of the encoding `fE` has its length; `fE_wid`: every
value fits the width of its buffer, except in `r.il` (the length `il` written by the setup, which
is not bounded here).
-/

set_option maxRecDepth 100000
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

variable (C : Consts)

theorem cb_own {x : String} {l w : ℕ} (h : cbuf x l w ∈ ownBuffers C) :
    ownL C x = l ∧ ownW C x = w := by
  have h2 := find_own C _ h
  simp only [cbuf] at h2
  exact ⟨by simp [ownL, h2, Size.eval], by simp [ownW, h2, Size.eval]⟩

theorem own_one1 : ownL C "r.one1" = 1 ∧ ownW C "r.one1" = 1 := cb_own C (by simp [ownBuffers])
theorem own_in : ownL C "r.in" = C.inpLen ∧ ownW C "r.in" = 1 := cb_own C (by simp [ownBuffers])
theorem own_inl : ownL C "r.inl" = 1 ∧ ownW C "r.inl" = C.W := cb_own C (by simp [ownBuffers])
theorem own_il : ownL C "r.il" = 1 ∧ ownW C "r.il" = C.W := cb_own C (by simp [ownBuffers])
theorem own_l : ownL C "r.l" = 1 ∧ ownW C "r.l" = C.W := cb_own C (by simp [ownBuffers])

/-! ### Sizes in terms of the dimensions -/

theorem oenv_C2_eq : C.oenv "C2" = 2 * C.D.K := by rw [oenv_C2, oenv_K_eq]
theorem oenv_BC_eq : C.oenv "BC" = C.D.mb + C.D.K := by rw [oenv_BC, oenv_mb_eq, oenv_K_eq]
theorem oenv_J2_eq : C.oenv "J2" = 2 * C.D.b := by rw [oenv_J2, oenv_b_eq]

theorem oenv_P_eq : C.oenv "P" = nMPK C.D C.κ := by
  simp only [oenv_P, oenv_od, oenv_oAaut, oenv_oAin, oenv_oA0, oenv_oa, oenv_oH, oenv_BC,
    oenv_J2, oenv_M4, oenv_C2, oenv_AD, oenv_K_eq, oenv_mb_eq, oenv_b_eq, nMPK]
  ring

theorem oenv_Cc_eq : C.oenv "Cc" = nCT C.D C.κ := by
  simp only [oenv_Cc, oenv_ccm, oenv_cc0, oenv_cci, oenv_ccb, oenv_cca, oenv_ch, oenv_BC,
    oenv_J2, oenv_C2, oenv_CD, oenv_K_eq, oenv_mb_eq, oenv_b_eq, nCT]
  ring

theorem length_prodL {α β : Type} (l₁ : List α) (l₂ : List β) :
    (prodL l₁ l₂).length = l₁.length * l₂.length := by
  induction l₁ with
  | nil => simp [prodL]
  | cons a l ih => simp only [prodL, List.flatMap_cons, List.length_append, List.length_map] at ih ⊢; rw [ih]; simp; ring

theorem length_fins' (n : ℕ) : (fins n).length = n := by simp [fins]

theorem length_prL : (prL C.D C.κ).length = C.oenv "nP" := by
  unfold prL
  rw [List.length_append, List.length_append, List.length_append, List.length_map, List.length_map,
    List.length_map, List.length_map]
  unfold einL edinL eautL digs
  rw [length_prodL, length_prodL, length_prodL, length_prodL, length_prodL, List.length_map,
    length_prodL, length_prodL]
  simp only [length_cols, setting_τ, setting_b, fins, List.length_finRange]
  simp only [oenv_nP, oenv_oAu, oenv_oIn, oenv_oR0, oenv_C2, oenv_CD, oenv_K_eq, oenv_b_eq]
  ring

/-! ### The values of the encoding -/

variable (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ)

theorem length_flatMap_const' {α : Type} (l : List α) (g : α → List ℕ) (L : ℕ)
    (h : ∀ x, (g x).length = L) : (l.flatMap g).length = l.length * L := by
  induction l with
  | nil => simp
  | cons x l ih => simp [List.flatMap_cons, ih, h]; ring

theorem length_coefsL (l : List (Rg C.D)) : (coefsL C l).length = l.length * C.D.N :=
  length_flatMap_const' _ _ _ fun _ => length_coefsOf _ _

theorem lt_coefsL' (l : List (Rg C.D)) : ∀ y ∈ coefsL C l, y < 2 ^ C.D.K := by
  intro y hy
  simp only [coefsL, List.mem_flatMap] at hy
  obtain ⟨c, -, hc⟩ := hy
  exact coefsOf_lt _ _ y hc

theorem length_instCoefs :
    ((instCoefs C.D inst).getD 0 []).length = C.oenv "BC" * C.oenv "N" ∧
    ((instCoefs C.D inst).getD 1 []).length = C.oenv "BC" * C.oenv "N" ∧
    ((instCoefs C.D inst).getD 2 []).length = C.oenv "N" ∧
    ((instCoefs C.D inst).getD 3 []).length = C.oenv "N" ∧
    ((instCoefs C.D inst).getD 4 []).length = C.oenv "J2" * C.oenv "C2" * C.oenv "N" ∧
    ((instCoefs C.D inst).getD 5 []).length = C.oenv "J2" * C.oenv "C2" * C.oenv "N" := by
  have hB : ∀ (g : BCol (Wb C.D) (setting C.D).τ → Rg C.D),
      ((bcols C.D).flatMap fun c => coefsOf C.D (g c)).length = C.oenv "BC" * C.oenv "N" := by
    intro g
    rw [length_flatMap_const' _ _ C.D.N (fun _ => length_coefsOf _ _), oenv_BC_eq, oenv_N_eq]
    simp [bcols]
  have hH : ∀ (g : Jh C.D → Col (setting C.D).τ → Rg C.D),
      ((jhs C.D).flatMap fun k => (cols (setting C.D).τ).flatMap fun c =>
        coefsOf C.D (g k c)).length = C.oenv "J2" * C.oenv "C2" * C.oenv "N" := by
    intro g
    rw [length_flatMap_const' _ _ (2 * C.D.K * C.D.N) (fun k => by
        rw [length_flatMap_const' _ _ C.D.N (fun _ => length_coefsOf _ _), length_cols, setting_τ]),
      oenv_J2_eq, oenv_C2_eq, oenv_N_eq, length_jhs]
    ring
  simp only [instCoefs, List.getD_cons_zero, List.getD_cons_succ]
  exact ⟨hB _, hB _, by rw [length_coefsOf, oenv_N_eq], by rw [length_coefsOf, oenv_N_eq],
    hH _, hH _⟩

theorem lt_instCoefs (i : ℕ) : ∀ y ∈ (instCoefs C.D inst).getD i [], y < 2 ^ C.D.K := by
  intro y hy
  simp only [instCoefs] at hy
  rcases i with _ | _ | _ | _ | _ | _ | i <;>
    simp only [List.getD_cons_zero, List.getD_cons_succ, List.getD_nil, List.not_mem_nil] at hy
  all_goals first
    | exact False.elim hy
    | (simp only [List.mem_flatMap] at hy
       first
        | (obtain ⟨c, -, hc⟩ := hy; exact coefsOf_lt _ _ y hc)
        | (obtain ⟨k, -, c, -, hc⟩ := hy; exact coefsOf_lt _ _ y hc))
    | exact coefsOf_lt _ _ y hy

theorem length_gRow (ρ : ℕ) : (gRow C ρ).length = C.oenv "C2" * C.oenv "N" := by
  rw [gRow, length_coefsL, List.length_map, List.length_range, oenv_C2_eq, oenv_N_eq]

theorem length_zmOf (cs : List Bool) (h : cs.length = selN C.D C.κ (floodBits C.S C.κ)) :
    (zmOf C cs).length = C.oenv "nP" * C.oenv "mb" * C.oenv "N" := by
  rw [zmOf, length_coefsL, List.length_map, List.length_take, List.length_drop, h, selN,
    oenv_N_eq, oenv_mb_eq, ← length_prL]
  congr 1
  omega

theorem ofBitsBE_one_lt (l : List Bool) (h : l.length = 1) : Program.ofBitsBE l < 2 := by
  match l, h with
  | [b], _ => cases b <;> decide

theorem fE_x : fE C inst il st "r.x" =
    (Program.wordIn [(C.Nx, 1), (1, C.W)] (Bridge.enc C.D inst)).getD 0 [] := by
  simp [fE, ownVal]
theorem fE_xl : fE C inst il st "r.xl" =
    (Program.wordIn [(C.Nx, 1), (1, C.W)] (Bridge.enc C.D inst)).getD 1 [] := by
  simp [fE, ownVal]

/-- The names with a value in the encoding. -/
def valNames : List String :=
  ["r.x", "r.xl", "r.iaB", "r.ivB", "r.iad", "r.ivd", "r.iaH", "r.ivH", "r.one", "r.e10",
   "r.e01", "r.g0", "r.g1", "r.Mn", "r.Cn", "r.Kn", "r.oneW", "r.sel", "r.used", "r.xb",
   "r.mpk", "r.ct", "r.Zm", "r.one1", "r.in", "r.inl", "r.il"]

theorem fE_none (b : String) (hb : b ∉ valNames) :
    fE C inst il st b = List.replicate (ownL C b) 0 := by
  simp only [valNames, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17, h18, h19,
    h20, h21, h22, h23, h24, h25, h26, h27⟩ := hb
  simp [fE, ownVal, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, h17,
    h18, h19, h20, h21, h22, h23, h24, h25, h26, h27]

theorem sec_len (hG : Good C st) (σ : Growing.Attribute C.κ × List Bool) (h : st.sec = some σ) :
    σ.2.length = selN C.D C.κ (floodBits C.S C.κ) := (hG.2 σ h).2

/-- **Lengths**: in a good state every own buffer of the encoding has its length. -/
theorem fE_len (hG : Good C st) (b : String) : (fE C inst il st b).length = ownL C b := by
  by_cases hb : b ∈ valNames
  · have hL := length_instCoefs C inst
    simp only [valNames, List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fE, ownVal, ite_true, String.reduceEq, ite_false, sL_x, sL_xl, sL_iaB, sL_ivB,
        sL_iad, sL_ivd, sL_iaH, sL_ivH, sL_one, sL_e10, sL_e01, sL_g0, sL_g1, sL_Mn, sL_Cn,
        sL_Kn, sL_oneW, sL_sel, sL_used, sL_xb, sL_mpk, sL_ct, sL_Zm, own_one1, own_in, own_inl,
        own_il, Size.eval, List.length_singleton]
    · simp [Program.wordIn, oenv_Nx]
    · simp [Program.wordIn]
    · exact hL.1
    · exact hL.2.1
    · exact hL.2.2.1
    · exact hL.2.2.2.1
    · exact hL.2.2.2.2.1
    · exact hL.2.2.2.2.2
    · rw [length_coefsOf, oenv_N_eq]
    · rw [length_coefsL, oenv_N_eq]; rfl
    · rw [length_coefsL, oenv_N_eq]; rfl
    · exact length_gRow C 0
    · exact length_gRow C 1
    · rcases hs : st.sec with _ | σ
      · simp only [Option.map_none, List.length_replicate]
      · simp [oenv_kk]
    · rcases hs : st.sec with _ | σ
      · simp only [Option.map_none, List.length_replicate]
      · simp only [Option.map_some]
        rw [length_coefsL, length_mpkList, oenv_P_eq, oenv_N_eq]
    · rcases hs : st.sec with _ | σ
      · simp only [Option.map_none, List.length_replicate]
      · simp only [Option.map_some]
        rw [length_coefsL, length_ctList, oenv_Cc_eq, oenv_N_eq]
    · rcases hs : st.sec with _ | σ
      · simp only [Option.map_none, List.length_replicate]
      · simp only [Option.map_some]
        exact length_zmOf C _ (sec_len C st hG σ hs)
    · simp [bitsToNats, Consts.inpLen]
  · rw [fE_none C inst il st b hb, List.length_replicate]

theorem lt_bitsToNats (w : List Bool) : ∀ v ∈ bitsToNats w, v < 2 := by
  intro v hv
  simp only [bitsToNats, List.mem_map] at hv
  obtain ⟨b, -, rfl⟩ := hv
  cases b <;> decide

/-- **Widths**: in the encoding every value fits the width of its buffer, except in `r.il`. -/
theorem fE_wid (hW : WideEnough C) (b : String) (hil : b ≠ "r.il") :
    ∀ v ∈ fE C inst il st b, v < 2 ^ ownW C b := by
  by_cases hb : b ∈ valNames
  · simp only [valNames, List.mem_cons, List.not_mem_nil, or_false] at hb
    have hK : C.oenv "K" = C.D.K := oenv_K_eq C
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp only [fE, ownVal, ite_true, String.reduceEq, ite_false, sW_x, sW_xl, sW_iaB, sW_ivB,
        sW_iad, sW_ivd, sW_iaH, sW_ivH, sW_one, sW_e10, sW_e01, sW_g0, sW_g1, sW_Mn, sW_Cn,
        sW_Kn, sW_oneW, sW_sel, sW_used, sW_xb, sW_mpk, sW_ct, sW_Zm, own_one1, own_in, own_inl,
        Size.eval, hK, oenv_Wq, List.mem_singleton, forall_eq]
    · intro v hv
      exact lt_of_mem_chunks (n := C.Nx) (w := 1) hv
    · intro v hv
      simp only [Program.wordIn, List.getD_cons_succ, List.getD_cons_zero, List.map_cons,
        List.map_nil, List.range_one, List.mem_cons, List.not_mem_nil, or_false, ite_true] at hv
      rw [hv]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact lt_instCoefs C inst 0
    · exact lt_instCoefs C inst 1
    · exact lt_instCoefs C inst 2
    · exact lt_instCoefs C inst 3
    · exact lt_instCoefs C inst 4
    · exact lt_instCoefs C inst 5
    · exact coefsOf_lt _ _
    · exact lt_coefsL' C _
    · exact lt_coefsL' C _
    · exact lt_coefsL' C _
    · exact lt_coefsL' C _
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · cases st.attr.isSome <;> decide
    · cases st.msg.isSome <;> decide
    · rcases st.sec with _ | σ
      · simp
      · simp only [Option.map_some, List.mem_map, List.mem_ofFn]
        rintro v ⟨a, ⟨i, rfl⟩, rfl⟩
        exact (σ.1 i).isLt
    · rcases st.sec with _ | σ
      · simp
      · exact lt_coefsL' C _
    · rcases st.sec with _ | σ
      · simp
      · exact lt_coefsL' C _
    · rcases st.sec with _ | σ
      · simp
      · exact lt_coefsL' C _
    · decide
    · exact lt_bitsToNats _
    · unfold WideEnough at hW
      exact lt_of_le_of_lt (by omega) hW
    · exact absurd rfl hil
  · rw [fE_none C inst il st b hb]
    intro v hv
    rw [List.eq_of_mem_replicate hv]
    exact Nat.two_pow_pos _

end AdvancedCryptography.ExpLUT.Red.Oracle

end
