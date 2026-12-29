import PE.ExpLUT.ReductionOracleSelMidSampV
import PE.ExpLUT.ReductionOracleSelMidViewC
import PE.ExpLUT.ReductionOracleSelMidCoins
import PE.ExpLUT.ReductionOracleSelChanNames

/-!
# The middle of `sel`: `SelMid'`

`selMid_ok'`: the middle of the own algorithm `sel` draws the selection coins and leaves the
reduction's view in `mpk2`, `ct2`, the programming rows in `Z2`, changes only the buffers
`selMidWrites` and keeps the lengths. The run is the samplers (`samp_phase`), then the deterministic
part (`det_run`); the eight draws are one uniform string (`run_coins8`); the final buffers are the
view (`view_mpk`, `view_ct`) by `viewHyp_sel`.
-/

set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim
  Arch.EncRun

variable {C : Consts}

/-! ### Lists of ring elements -/

theorem rlist_of_getD (D : Dims) {n : ℕ} {f : ℕ → Rg D} {l : List (Rg D)} (hl : l.length = n)
    (h : ∀ i < n, f i = l.getD i 0) : rlist D.N D.K n f = l.flatMap (coefsOf D) := by
  rw [flatMap_rlist, hl]; exact rlist_congr h

theorem nMPK_eq (D : Dims) (κ : ℕ) : nMPK D κ = EncRun.P D κ := by
  simp only [nMPK, EncRun.P, EncRun.od, EncRun.oAaut, EncRun.oAin, EncRun.oA0, EncRun.oa,
    EncRun.oH, BC, J2, M4, C2, AD]
  ring

theorem nCT_eq (D : Dims) (κ : ℕ) : nCT D κ = EncRun.Cc D κ := length_Cc

/-! ### What the deterministic part keeps -/

theorem det_keep {D : Dims} {κ Sw : ℕ} {xb : ℕ → ℕ} {σ σ' : SB → ℕ → Rg D}
    (h : DetFacts D κ Sw xb σ σ') (b : SB) (h1 : b ≠ .mpk2) (h2 : b ≠ .ct2) (h3 : b ≠ .x1)
    (h4 : b ≠ .hs0) (h5 : b ≠ .hs1) (h6 : b ≠ .hbz) (hc : wC b = false) (hd : wD b = false) :
    σ' b = σ b := by
  obtain ⟨σA, σC, -, hAf, hC, hD⟩ := h.ex
  rw [hD.keep b hd, hC.keep b hc, hAf b h1 h2 h3 h4 h5 h6]

theorem kept_of (x : SB) (h : x.name ∉ selMidWrites) :
    x ≠ .mpk2 ∧ x ≠ .hh2 ∧ x ≠ .ct2 ∧ x ≠ .Z2 ∧ x ≠ .x1 ∧ x ≠ .hs0 ∧ x ≠ .hs1 ∧ x ≠ .hbz ∧
      wC x = false ∧ wD x = false := by
  revert h; cases x <;> decide +kernel

theorem writes_not_head : ∀ n ∈ selMidWrites, n ∉ ["r.q", "r.ql", "r.ok", "r.go", "r.xb2"] := by
  decide +kernel

theorem xb2_not_sb : ∀ b : SB, b.name ≠ "r.xb2" := by
  intro b; cases b <;> decide

/-! ### The initial meaning -/

theorem srep_F0 (inst : Bridge.CInst C.D) (F0 : String → List ℕ)
    (hiaB : F0 "r.iaB" = (instCoefs C.D inst).getD 0 [])
    (hivB : F0 "r.ivB" = (instCoefs C.D inst).getD 1 [])
    (hiad : F0 "r.iad" = (instCoefs C.D inst).getD 2 [])
    (hivd : F0 "r.ivd" = (instCoefs C.D inst).getD 3 [])
    (hiaH : F0 "r.iaH" = (instCoefs C.D inst).getD 4 [])
    (hivH : F0 "r.ivH" = (instCoefs C.D inst).getD 5 [])
    (he10 : F0 "r.e10" = coefsL C [1, 0]) (he01 : F0 "r.e01" = coefsL C [0, 1])
    (hg0 : F0 "r.g0" = gRow C 0) (hg1 : F0 "r.g1" = gRow C 1)
    (hz : ∀ b ∈ scratchNames C, b ∉ ["r.q", "r.ql", "r.ok", "r.go", "r.xb2"] →
      F0 b = List.replicate (ownL C b) 0) :
    SRep C F0 (sigI F0) := by
  have hzs : ∀ b : SB, b.name ∈ selMidWrites →
      ∃ f, F0 b.name = rlist C.D.N C.D.K (b.len C.D C.κ) f := fun b hb =>
    ex_zero (by
      rw [hz _ (by rw [scratchNames_eq]; exact scr_of_clr (writes_clr _ hb))
        (writes_not_head _ hb), ownL_sb])
  apply srep_sigI
  intro b
  cases b
  all_goals first
    | exact hzs _ (by decide +kernel)
    | skip
  · exact ex_rlist (b := .iaB) (hiaB.trans (ic0 inst)) (length_bc _)
  · exact ex_rlist (b := .ivB) (hivB.trans (ic1 inst)) (length_bc _)
  · exact ex_rlist (b := .iad) (hiad.trans (ic2 inst)) rfl
  · exact ex_rlist (b := .ivd) (hivd.trans (ic3 inst)) rfl
  · exact ex_rlist (b := .iaH) (hiaH.trans (ic4 inst)) (length_hl _)
  · exact ex_rlist (b := .ivH) (hivH.trans (ic5 inst)) (length_hl _)
  · exact ex_rlist (b := .e10) (l := [1, 0]) he10 rfl
  · exact ex_rlist (b := .e01) (l := [0, 1]) he01 rfl
  · exact ex_rlist (b := .g0) (hg0.trans (gRow_gL 0)) (length_gL 0)
  · exact ex_rlist (b := .g1) (hg1.trans (gRow_gL 1)) (length_gL 1)

/-! ### The programming rows -/

theorem getD_map_take (L : List Bool) (g : Bool → Rg C.D) {n i : ℕ} (hi : i < n)
    (hL : i < L.length) : ((L.take n).map g).getD i 0 = g (L.getD i false) := by
  rw [List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map, List.getElem_take,
    List.getD_eq_getElem _ _ hL]

/-! ### `SelMid'` -/

/-- **The middle of `sel`.** -/
theorem selMid_ok' : SelMid' := by
  intro C A kA a env inst F0 s xb _hκ _hW hlen _hwid hiaB hivB hiad hivd hiaH hivH _hone he10 he01
    hg0 hg1 hz hxb hxbl h256
  have hrep : SRep C F0 (sigI F0) :=
    srep_F0 inst F0 hiaB hivB hiad hivd hiaH hivH he10 he01 hg0 hg1 hz
  have hdet : ∀ c1 c2 c3 c4 c5 c6 c7 c8 : List Bool, ∃ F',
      Node.runAll (rcircuit C A kA a) kA HB (detBody C) env
          (Eg C (sampP (F0, sigI F0) c1 c2 c3 c4 c5 c6 c7 c8).1 ++ s.prefixed ap) =
        pure (Eg C F' ++ s.prefixed ap) ∧
      ∃ σ', SRep C F' σ' ∧ DetFacts C.D C.κ C.S (fun t => xb.getD t 0)
        (sampP (F0, sigI F0) c1 c2 c3 c4 c5 c6 c7 c8).2 σ' ∧
      ∀ x, (∀ b : SB, b.name ≠ x) → F' x = (sampP (F0, sigI F0) c1 c2 c3 c4 c5 c6 c7 c8).1 x :=
    fun c1 c2 c3 c4 c5 c6 c7 c8 =>
      det_run A kA a s env (srep_sampP hrep c1 c2 c3 c4 c5 c6 c7 c8)
        ((sampP_other (F0, sigI F0) c1 c2 c3 c4 c5 c6 c7 c8 xb2_not_sb).trans hxb) hxbl h256
  choose R hR using hdet
  let D := C.D; let κ := C.κ; let f := floodBits C.S C.κ
  let G : List Bool → String → List ℕ := fun cs =>
    R (cs.take (sA1 D)) ((cs.drop (sA1 D)).take (sA2 D))
      ((cs.drop (sA1 D + sA2 D)).take (sA3 D)) ((cs.drop (sA1 D + sA2 D + sA3 D)).take (sA4 D f))
      ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f)).take (sA5 D κ f))
      ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f)).take (sA6 D κ f))
      ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f)).take (sA7 D f))
      (cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f + sA7 D f))
  refine ⟨G, ?_, ?_⟩
  · have hs := samp_phase A kA a s env (F0, sigI F0) hrep
    dsimp only at hs
    rw [Node.run_seq, selMid_eq, hs,
      run_coins8 _ _ _ _ _ _ _ _ (fun c1 c2 c3 c4 c5 c6 c7 c8 => Eg C (R c1 c2 c3 c4 c5 c6 c7 c8) ++
        s.prefixed ap) _ (fun c1 c2 c3 c4 c5 c6 c7 c8 => (hR c1 c2 c3 c4 c5 c6 c7 c8).1),
      selN_eq']
  · intro cs hcs
    obtain ⟨-, σ', hrep', hdf, hu⟩ := hR (cs.take (sA1 D)) ((cs.drop (sA1 D)).take (sA2 D))
      ((cs.drop (sA1 D + sA2 D)).take (sA3 D)) ((cs.drop (sA1 D + sA2 D + sA3 D)).take (sA4 D f))
      ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f)).take (sA5 D κ f))
      ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f)).take (sA6 D κ f))
      ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f)).take (sA7 D f))
      (cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f + sA7 D f))
    change DetFacts C.D C.κ C.S (fun t => xb.getD t 0) (selSt C F0 cs).2 σ' at hdf
    change ∀ x, (∀ b : SB, b.name ≠ x) → G cs x = (selSt C F0 cs).1 x at hu
    change SRep C (G cs) σ' at hrep'
    have hV := viewHyp_sel inst F0 hiaB hivB hiad hivd hiaH hivH he10 he01 hg0 hg1 cs hcs
    have hm := view_mpk C.D.K_pos hV hdf
    have hc := view_ct C.D.K_pos hV hdf
    have hF0 : ∀ x, (∀ b : SB, b.name ≠ x) → G cs x = F0 x := fun x hx =>
      (hu x hx).trans (sampP_other _ _ _ _ _ _ _ _ _ hx)
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [show "r.mpk2" = SB.mpk2.name from rfl, hrep' .mpk2]
      exact rlist_of_getD C.D (by rw [length_mpkList, nMPK_eq]; rfl) hm
    · rw [show "r.ct2" = SB.ct2.name from rfl, hrep' .ct2]
      exact rlist_of_getD C.D (by rw [length_ctList, nCT_eq]; rfl) hc
    · rw [show "r.Z2" = SB.Z2.name from rfl, hrep' .Z2]
      have hk : σ' .Z2 = (selSt C F0 cs).2 .Z2 :=
        det_keep hdf .Z2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
          rfl rfl
      rw [hk, selSt_Z2]
      have hlenZ : cs.length = offZ C.D C.κ (floodBits C.S C.κ) + nP C.D C.κ * C.D.mb := by
        rw [hcs, selN, sm_length_prL]
      refine rlist_of_getD C.D ?_ fun i hi => ?_
      · rw [List.length_map, List.length_take, List.length_drop, sm_length_prL]
        show min _ _ = nP C.D C.κ * C.D.mb
        omega
      · change i < nP C.D C.κ * C.D.mb at hi
        rw [upd0 hi, bitR_eq, ← offZ_eq, sm_length_prL]
        exact (getD_map_take _ _ hi (by rw [List.length_drop]; omega)).symm
    · intro b _ hb
      by_cases hx : ∃ x : SB, x.name = b
      · obtain ⟨x, rfl⟩ := hx
        obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩ := kept_of x hb
        rw [hrep' x, det_keep hdf x h1 h3 h5 h6 h7 h8 h9 h10, selSt_other F0 cs x h1 h2 h3 h4]
        exact (hrep x).symm
      · exact hF0 b fun x e => hx ⟨x, e⟩
    · intro b hbo
      by_cases hx : ∃ x : SB, x.name = b
      · obtain ⟨x, rfl⟩ := hx
        rw [sb_len_F hrep' x, ownL_sb]
      · rw [hF0 b fun x e => hx ⟨x, e⟩]
        exact hlen b hbo

end AdvancedCryptography.ExpLUT.Red.Oracle

end
