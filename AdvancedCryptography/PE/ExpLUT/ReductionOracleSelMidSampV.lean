import PE.ExpLUT.ReductionOracleSelMidInit
import PE.ExpLUT.ReductionOracleSelMidIdx2

/-!
# The middle of `sel`: the meaning after the samplers is the reduction's view

`selSt C F0 cs`: the contents and their meaning after the eight samplers, on the selection coins
`cs` cut into the blocks of the samplers. `viewHyp_sel`: its meaning satisfies `ViewHyp` for the
instance and the reduction's own coins `selView … cs`.
-/

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 200000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Encode

open SigabaNeo.CoinBlocks (slice famOf slice_eq_block)

open SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

/-! ### The blocks of the selection coins -/

section Sizes

variable (D : Dims) (κ f : ℕ)

abbrev sA1 : ℕ := BC D * D.N * D.K
abbrev sA2 : ℕ := J2 D * C2 D * D.N * D.K
abbrev sA3 : ℕ := 1 * D.N * D.K
abbrev sA4 : ℕ := D.b * CD D * D.N * f
abbrev sA5 : ℕ := κ * C2 D * D.N * f
abbrev sA6 : ℕ := κ * CD D * D.N * f
abbrev sA7 : ℕ := C2 D * D.N * f
abbrev sA8 : ℕ := nP D κ * D.mb

theorem offH_eq : offH D = sA1 D := by
  unfold offH rb; rw [length_bcols']; ring
theorem offD_eq : offD D = sA1 D + sA2 D := by
  unfold offD; rw [offH_eq, length_hcoords]; unfold rb; ring
theorem offEa_eq : offEa D f = sA1 D + sA2 D + sA3 D := by
  unfold offEa; rw [offD_eq]; unfold rb; ring
theorem offEi_eq : offEi D f = sA1 D + sA2 D + sA3 D + sA4 D f := by
  unfold offEi; rw [offEa_eq, length_eautL]; ring
theorem offEd_eq : offEd D κ f = sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f := by
  unfold offEd; rw [offEi_eq, length_einL]; ring
theorem offE0_eq : offE0 D κ f = sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f := by
  unfold offE0; rw [offEd_eq, length_edinL]; ring
theorem offZ_eq : offZ D κ f =
    sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f + sA7 D f := by
  unfold offZ; rw [offE0_eq, length_cols']; ring
theorem selN_eq' : selN D κ f =
    sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f + sA7 D f + sA8 D κ := by
  unfold selN; rw [offZ_eq, sm_length_prL]

end Sizes

variable {C : Consts}

/-- The contents and their meaning after the samplers, on the selection coins `cs`. -/
def selSt (C : Consts) (F0 : String → List ℕ) (cs : List Bool) :
    (String → List ℕ) × (SB → ℕ → Rg C.D) :=
  let D := C.D; let κ := C.κ; let f := floodBits C.S C.κ
  sampP (F0, sigI F0) (cs.take (sA1 D)) ((cs.drop (sA1 D)).take (sA2 D))
    ((cs.drop (sA1 D + sA2 D)).take (sA3 D)) ((cs.drop (sA1 D + sA2 D + sA3 D)).take (sA4 D f))
    ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f)).take (sA5 D κ f))
    ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f)).take (sA6 D κ f))
    ((cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f)).take (sA7 D f))
    (cs.drop (sA1 D + sA2 D + sA3 D + sA4 D f + sA5 D κ f + sA6 D κ f + sA7 D f))

theorem selSt_other (F0 : String → List ℕ) (cs : List Bool) (b : SB)
    (h1 : b ≠ .mpk2) (h2 : b ≠ .hh2) (h3 : b ≠ .ct2) (h4 : b ≠ .Z2) :
    (selSt C F0 cs).2 b = sigI F0 b := by
  simp only [selSt, sampP, wr1, Function.update_of_ne h1, Function.update_of_ne h2,
    Function.update_of_ne h3, Function.update_of_ne h4]

section Bufs

variable (F0 : String → List ℕ) (cs : List Bool)

local notation "D'" => C.D
local notation "f'" => floodBits C.S C.κ

theorem selSt_mpk2 : (selSt C F0 cs).2 .mpk2 =
    upd (upd (sigI F0 .mpk2) (BC D') (BC D') (uR D' (cs.take (sA1 D')))) (Arch.od D' C.κ + 1) 1
      (uR D' ((cs.drop (sA1 D' + sA2 D')).take (sA3 D'))) := by
  simp only [selSt, sampP, wr1, Function.update_apply, reduceCtorEq, if_false, if_true]

theorem selSt_hh2 : (selSt C F0 cs).2 .hh2 =
    upd (sigI F0 .hh2) 0 (J2 D' * C2 D') (uR D' ((cs.drop (sA1 D')).take (sA2 D'))) := by
  simp only [selSt, sampP, wr1, Function.update_apply, reduceCtorEq, if_false, if_true]

theorem selSt_ct2 : (selSt C F0 cs).2 .ct2 =
    upd (upd (upd (upd (sigI F0 .ct2) (Arch.cca D') (C.D.b * CD D')
      (flR D' f' ((cs.drop (sA1 D' + sA2 D' + sA3 D')).take (sA4 D' f'))))
      (Arch.ccb D') (C.κ * C2 D')
      (flR D' f' ((cs.drop (sA1 D' + sA2 D' + sA3 D' + sA4 D' f')).take (sA5 D' C.κ f'))))
      (Arch.cci D' C.κ) (C.κ * CD D')
      (flR D' f' ((cs.drop (sA1 D' + sA2 D' + sA3 D' + sA4 D' f' + sA5 D' C.κ f')).take
        (sA6 D' C.κ f'))))
      (Arch.cc0 D' C.κ) (C2 D')
      (flR D' f' ((cs.drop (sA1 D' + sA2 D' + sA3 D' + sA4 D' f' + sA5 D' C.κ f' +
        sA6 D' C.κ f')).take (sA7 D' f'))) := by
  simp only [selSt, sampP, wr1, Function.update_apply, reduceCtorEq, if_false, if_true]

theorem selSt_Z2 : (selSt C F0 cs).2 .Z2 =
    upd (sigI F0 .Z2) 0 (nP D' C.κ * C.D.mb)
      (bitR D' (cs.drop (sA1 D' + sA2 D' + sA3 D' + sA4 D' f' + sA5 D' C.κ f' + sA6 D' C.κ f' +
        sA7 D' f'))) := by
  simp only [selSt, sampP, wr1, Function.update_apply, reduceCtorEq, if_false, if_true]

end Bufs

theorem uR_eq (D : Dims) (cs : List Bool) (r : ℕ) :
    uR D cs r = Samplers.unifRing D (Samplers.block (D.N * D.K) cs r) := rfl
theorem flR_eq (D : Dims) (f : ℕ) (cs : List Bool) (r : ℕ) :
    flR D f cs r = Samplers.floodRingOf D f (Samplers.block (D.N * f) cs r) := rfl
theorem bitR_eq (D : Dims) (cs : List Bool) (r : ℕ) : bitR D cs r = bitVal (cs.getD r false) := rfl

theorem mem_prL (D : Dims) (κ : ℕ) (i : PrI (setting D) (Pos κ)) : i ∈ prL D κ := by
  rw [prL_eq']
  rcases i with p | c | p | p
  · exact List.mem_append_left _ (List.mem_map_of_mem (mem_einL D κ p))
  · exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem (mem_cols'' D c)))
  · exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_left _ (List.mem_map_of_mem (mem_edinL D κ p))))
  · exact List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_map_of_mem (mem_eautL D p))))

theorem take_block (k n : ℕ) (l : List Bool) (hk : k ≤ n) (hl : k ≤ l.length) :
    Samplers.block k (l.take n) 0 = l.take k := by
  rw [← slice_eq_block _ 0 k (by rw [List.length_take]; omega)]
  simp only [slice, Nat.zero_mul, List.drop_zero, List.take_take]
  congr 1; omega

/-- **The meaning after the samplers is the view of the reduction's coins.** -/
theorem viewHyp_sel (inst : CircInst (setting C.D) (Wb C.D) (Jh C.D)) (F0 : String → List ℕ)
    (hiaB : F0 "r.iaB" = (instCoefs C.D inst).getD 0 [])
    (hivB : F0 "r.ivB" = (instCoefs C.D inst).getD 1 [])
    (hiad : F0 "r.iad" = (instCoefs C.D inst).getD 2 [])
    (hivd : F0 "r.ivd" = (instCoefs C.D inst).getD 3 [])
    (hiaH : F0 "r.iaH" = (instCoefs C.D inst).getD 4 [])
    (hivH : F0 "r.ivH" = (instCoefs C.D inst).getD 5 [])
    (he10 : F0 "r.e10" = coefsL C [1, 0]) (he01 : F0 "r.e01" = coefsL C [0, 1])
    (hg0 : F0 "r.g0" = gRow C 0) (hg1 : F0 "r.g1" = gRow C 1)
    (cs : List Bool) (hcs : cs.length = selN C.D C.κ (floodBits C.S C.κ)) :
    ViewHyp C.D C.κ inst (selView C.D C.κ (floodBits C.S C.κ) cs).1
      (selView C.D C.κ (floodBits C.S C.κ) cs).2.1 (selView C.D C.κ (floodBits C.S C.κ) cs).2.2.1
      (selView C.D C.κ (floodBits C.S C.κ) cs).2.2.2.1
      (selView C.D C.κ (floodBits C.S C.κ) cs).2.2.2.2 (selSt C F0 cs).2 := by
  have hK := C.D.K_pos
  rw [selN_eq'] at hcs
  rw [Hide.selView_eq]
  constructor
  · intro col
    have hb := bIdx_lt col
    simp only [BC] at hb
    rw [selSt_other F0 cs .iaB (by decide) (by decide) (by decide) (by decide)]
    exact (sigI_val (b := .iaB) (hiaB.trans (ic0 inst)) (by rw [length_bc]; exact hb)).trans
      (getD_map_bcolsOf _ 0 col)
  · intro col
    have hb := bIdx_lt col
    simp only [BC] at hb
    rw [selSt_other F0 cs .ivB (by decide) (by decide) (by decide) (by decide)]
    exact (sigI_val (b := .ivB) (hivB.trans (ic1 inst)) (by rw [length_bc]; exact hb)).trans
      (getD_map_bcolsOf _ 0 col)
  · rw [selSt_other F0 cs .iad (by decide) (by decide) (by decide) (by decide)]
    exact sigI_val (b := .iad) (hiad.trans (ic2 inst)) (r := 0) (by simp)
  · rw [selSt_other F0 cs .ivd (by decide) (by decide) (by decide) (by decide)]
    exact sigI_val (b := .ivd) (hivd.trans (ic3 inst)) (r := 0) (by simp)
  · intro j col
    have hk := jIdx_lt j
    have hc := Arch.colIdx_lt col
    simp only [J2, C2] at hk hc
    rw [selSt_other F0 cs .iaH (by decide) (by decide) (by decide) (by decide)]
    exact (sigI_val (b := .iaH) (hiaH.trans (ic4 inst))
      (by rw [length_hl]; exact mul_add_lt_mul hk hc)).trans (getD_hl _ j col)
  · intro j col
    have hk := jIdx_lt j
    have hc := Arch.colIdx_lt col
    simp only [J2, C2] at hk hc
    rw [selSt_other F0 cs .ivH (by decide) (by decide) (by decide) (by decide)]
    exact (sigI_val (b := .ivH) (hivH.trans (ic5 inst))
      (by rw [length_hl]; exact mul_add_lt_mul hk hc)).trans (getD_hl _ j col)
  · intro col
    have hb := bIdx_lt col
    simp only [BC] at hb
    rw [selSt_mpk2, upd_out _ _ (Or.inl (by lom)), upd_at (by lom) (by lom),
      Nat.add_sub_cancel_left, uR_eq]
    show _ = famOf (bcols C.D) (rb C.D) (Samplers.unifRing C.D) cs col
    rw [famOf_bcols C.D _ cs (rb C.D) (by rw [show BC C.D * rb C.D = sA1 C.D by unfold rb; ring, hcs]; omega) col,
      show BC C.D * rb C.D = sA1 C.D by unfold rb; ring, show rb C.D = C.D.N * C.D.K from rfl]
  · intro j col
    have hk := jIdx_lt j
    have hc := Arch.colIdx_lt col
    simp only [J2, C2] at hk hc
    rw [selSt_hh2, upd_all _ _ _ (mul_add_lt_mul hk hc), uR_eq]
    show _ = famOf (hcoords C.D) (rb C.D) (Samplers.unifRing C.D) (cs.drop (offH C.D)) (j, col)
    rw [famOf_hcoords C.D _ _ (rb C.D) (by
        rw [List.length_drop, offH_eq, hcs,
          show J2 C.D * C2 C.D * rb C.D = sA2 C.D by unfold rb; ring]; omega) j col,
      offH_eq, show J2 C.D * C2 C.D * rb C.D = sA2 C.D by unfold rb; ring,
      show rb C.D = C.D.N * C.D.K from rfl]
  · rw [selSt_mpk2, upd_at (le_refl _) (by omega), Nat.sub_self, uR_eq]
    show _ = Samplers.unifRing C.D (slice cs (offD C.D) (rb C.D))
    have e3 : sA3 C.D = C.D.N * C.D.K := by simp only [sA3]; ring
    rw [take_block _ _ _ (by rw [e3])
      (by rw [List.length_drop, hcs]; omega), offD_eq,
      show rb C.D = C.D.N * C.D.K from rfl]
    rfl
  · intro t j ri col
    have hq := cdIdx_lt j ri col
    have h1 := mul_add_lt_mul (n := CD C.D) (j := cdIdx j ri col) t.isLt hq
    rw [selSt_ct2, upd_out _ _ (Or.inl (by lom)), upd_out _ _ (Or.inl (by lom)),
      upd_out _ _ (Or.inl (by lom)), upd_at (by lom) (by lom),
      show Arch.cca C.D + ↑t * CD C.D + cdIdx j ri col - Arch.cca C.D =
        ↑t * CD C.D + cdIdx j ri col by omega, flR_eq]
    show _ = famOf (eautL C.D) (C.D.N * floodBits C.S C.κ) (Samplers.floodRingOf C.D
      (floodBits C.S C.κ)) (cs.drop (offEa C.D (floodBits C.S C.κ))) (t, (ri.1, j, ri.2), col)
    rw [famOf_eautL C.D _ _ _ (by
        rw [List.length_drop, offEa_eq, hcs, show C.D.b * CD C.D * (C.D.N * floodBits C.S C.κ) = sA4 C.D (floodBits C.S C.κ) by
          simp only [sA4]; ring]; omega) t j ri col,
      offEa_eq, show C.D.b * CD C.D * (C.D.N * floodBits C.S C.κ) = sA4 C.D (floodBits C.S C.κ) by
        simp only [sA4]; ring]
  · intro t col
    have hc := Arch.colIdx_lt col
    have h1 := mul_add_lt_mul (n := C2 C.D) (j := colIdx col) t.isLt hc
    rw [selSt_ct2, upd_out _ _ (Or.inl (by lom)), upd_out _ _ (Or.inl (by lom)),
      upd_at (by lom) (by lom),
      show Arch.ccb C.D + ↑t * C2 C.D + colIdx col - Arch.ccb C.D =
        ↑t * C2 C.D + colIdx col by omega, flR_eq]
    show _ = famOf (einL C.D C.κ) (C.D.N * floodBits C.S C.κ) (Samplers.floodRingOf C.D
      (floodBits C.S C.κ)) (cs.drop (offEi C.D (floodBits C.S C.κ))) (t, col)
    rw [famOf_einL C.D C.κ _ _ _ (by
        rw [List.length_drop, offEi_eq, hcs, show C.κ * C2 C.D * (C.D.N * floodBits C.S C.κ) = sA5 C.D C.κ (floodBits C.S C.κ) by
          simp only [sA5]; ring]; omega) t col,
      offEi_eq, show C.κ * C2 C.D * (C.D.N * floodBits C.S C.κ) = sA5 C.D C.κ (floodBits C.S C.κ) by
        simp only [sA5]; ring]
  · intro t j ri col
    have hq := cdIdx_lt j ri col
    have h1 := mul_add_lt_mul (n := CD C.D) (j := cdIdx j ri col) t.isLt hq
    rw [selSt_ct2, upd_out _ _ (Or.inl (by lom)), upd_at (by lom) (by lom),
      show Arch.cci C.D C.κ + ↑t * CD C.D + cdIdx j ri col - Arch.cci C.D C.κ =
        ↑t * CD C.D + cdIdx j ri col by omega, flR_eq]
    show _ = famOf (edinL C.D C.κ) (C.D.N * floodBits C.S C.κ) (Samplers.floodRingOf C.D
      (floodBits C.S C.κ)) (cs.drop (offEd C.D C.κ (floodBits C.S C.κ))) (t, (ri.1, j, ri.2), col)
    rw [famOf_edinL C.D C.κ _ _ _ (by
        rw [List.length_drop, offEd_eq, hcs, show C.κ * CD C.D * (C.D.N * floodBits C.S C.κ) = sA6 C.D C.κ (floodBits C.S C.κ) by
          simp only [sA6]; ring]; omega) t j ri col,
      offEd_eq, show C.κ * CD C.D * (C.D.N * floodBits C.S C.κ) = sA6 C.D C.κ (floodBits C.S C.κ) by
        simp only [sA6]; ring]
  · intro col
    have hc := Arch.colIdx_lt col
    rw [selSt_ct2, upd_at (by lom) (by lom), Nat.add_sub_cancel_left, flR_eq]
    show _ = famOf (cols (setting C.D).τ) (C.D.N * floodBits C.S C.κ) (Samplers.floodRingOf C.D
      (floodBits C.S C.κ)) (cs.drop (offE0 C.D C.κ (floodBits C.S C.κ))) col
    rw [famOf_cols C.D _ _ _ (by
        rw [List.length_drop, offE0_eq, hcs, show C2 C.D * (C.D.N * floodBits C.S C.κ) = sA7 C.D (floodBits C.S C.κ) by
          simp only [sA7]; ring]; omega) col,
      offE0_eq, show C2 C.D * (C.D.N * floodBits C.S C.κ) = sA7 C.D (floodBits C.S C.κ) by
        simp only [sA7]; ring]
  · intro i w
    have hi := idxOf_lt_nP C.D C.κ i (mem_prL C.D C.κ i)
    have hw := w.isLt
    rw [selSt_Z2, upd_all _ _ _ (mul_add_lt_mul hi hw), bitR_eq]
    show _ = bitVal ((cs.drop (offZ C.D C.κ (floodBits C.S C.κ))).getD
      ((prL C.D C.κ).idxOf i * C.D.mb + w.val) false)
    rw [offZ_eq]
  · rw [selSt_other F0 cs .e10 (by decide) (by decide) (by decide) (by decide)]
    exact ⟨(sigI_val (b := .e10) he10 (r := 0) (by simp)).trans
        (by simp only [List.getD_cons_zero]),
      (sigI_val (b := .e10) he10 (r := 1) (by simp)).trans
        (by simp only [List.getD_cons_succ, List.getD_cons_zero])⟩
  · rw [selSt_other F0 cs .e01 (by decide) (by decide) (by decide) (by decide)]
    exact ⟨(sigI_val (b := .e01) he01 (r := 0) (by simp)).trans
        (by simp only [List.getD_cons_zero]),
      (sigI_val (b := .e01) he01 (r := 1) (by simp)).trans
        (by simp only [List.getD_cons_succ, List.getD_cons_zero])⟩
  · intro col
    rw [selSt_other F0 cs .g0 (by decide) (by decide) (by decide) (by decide)]
    exact sigI_g0 hg0 col
  · intro col
    rw [selSt_other F0 cs .g1 (by decide) (by decide) (by decide) (by decide)]
    exact sigI_g1 hg1 col

end AdvancedCryptography.ExpLUT.Red.Oracle

end
