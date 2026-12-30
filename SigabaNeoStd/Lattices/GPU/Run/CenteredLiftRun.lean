import SigabaNeoStd.GPU.PTX.Alu
import SigabaNeoStd.Lattices.GPU.Decode.CenteredLift
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Decoded Lachesis kernel properties for `bgv_rns_centered_lift_mod` -/

private theorem rnsCenteredLiftMod_ptx_decode :
    ∃ p : PtxProgram, decodePtx rnsCenteredLiftModArt = some p ∧
      p.decoded.ext = none ∧
      p.decoded.dirs = [] ∧
      p.decoded.peers = false ∧
      (p.decoded.params.length = 6 ∧ ∀ v ∈ p.decoded.params, v.size = 8) ∧
      p.decoded.body.length = 30 ∧
      bodyIsSimple p.decoded.body = true ∧
      (∀ v ∈ p.decoded.V.vars, v.space = .param) ∧
      (p.decoded.params.map (·.name) = [
        "bgv_rns_centered_lift_mod_param_0", "bgv_rns_centered_lift_mod_param_1",
        "bgv_rns_centered_lift_mod_param_2", "bgv_rns_centered_lift_mod_param_3",
        "bgv_rns_centered_lift_mod_param_4", "bgv_rns_centered_lift_mod_param_5"]) ∧
      (p.decoded.V.locate 0 0 .param 8 262144 = some (.byte "bgv_rns_centered_lift_mod_param_0" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (262144 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_0" none j)) ∧
      (p.decoded.V.locate 0 0 .param 8 524288 = some (.byte "bgv_rns_centered_lift_mod_param_1" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (524288 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_1" none j)) ∧
      (p.decoded.V.locate 0 0 .param 8 786432 = some (.byte "bgv_rns_centered_lift_mod_param_2" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (786432 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_2" none j)) ∧
      p.decoded.body = rnsCenteredLiftMod_kernel.body := by
  refine ⟨rnsCenteredLiftMod_prog, rnsCenteredLiftMod_ptx_decoded, rfl, rfl, rfl,
    ⟨rfl, by decide⟩, rfl, by decide, ?_, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  intro v hv
  simp [rnsCenteredLiftMod_prog, rnsCenteredLiftMod_kernel, abiV1Vars, abiV1Param] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. Complete `ptxSemantics.Terminates` proof for `bgv_rns_centered_lift_mod` -/

private theorem rnsCenteredLiftMod_exec (p : RnsConvParam) (hfits : rnsCenteredLiftModFits p)
    (inViews : Fin 1 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N)
    {prog : PtxProgram}
    (hExt : prog.decoded.ext = none)
    (hDirs : prog.decoded.dirs = [])
    (hPeers : prog.decoded.peers = false)
    (hParams : prog.decoded.params.length = 6 ∧ ∀ v ∈ prog.decoded.params, v.size = 8)
    (_hLen : prog.decoded.body.length = 30)
    (hSimple : bodyIsSimple prog.decoded.body = true)
    (hOnlyP : ∀ v ∈ prog.decoded.V.vars, v.space = .param)
    (hPNames : prog.decoded.params.map (·.name) = [
      "bgv_rns_centered_lift_mod_param_0", "bgv_rns_centered_lift_mod_param_1",
      "bgv_rns_centered_lift_mod_param_2", "bgv_rns_centered_lift_mod_param_3",
      "bgv_rns_centered_lift_mod_param_4", "bgv_rns_centered_lift_mod_param_5"])
    (hLoc0 : prog.decoded.V.locate 0 0 .param 8 262144 = some (.byte "bgv_rns_centered_lift_mod_param_0" none 0))
    (hLoc0B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (262144 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_0" none j))
    (hLoc1 : prog.decoded.V.locate 0 0 .param 8 524288 = some (.byte "bgv_rns_centered_lift_mod_param_1" none 0))
    (hLoc1B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (524288 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_1" none j))
    (hLoc2 : prog.decoded.V.locate 0 0 .param 8 786432 = some (.byte "bgv_rns_centered_lift_mod_param_2" none 0))
    (hLoc2B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (786432 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_2" none j))
    (hBody : prog.decoded.body = rnsCenteredLiftMod_kernel.body) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.qSrc, UInt64.ofNat p.qDst] 1 1
      inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawCenteredLiftOut p.N (UInt64.ofNat p.qSrc) (UInt64.ofNat p.qDst) (inViews ⟨0, by decide⟩)) := by
  rcases hfits with ⟨hN1, hNle, hqSrc3, hqDst3, hqLe, h2qSrc, h2qDst, hwSrc, hwDst⟩
  refine ⟨singleThreadPtxConfig, rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro L hL initScratch initOut
  set aView := inViews ⟨0, by decide⟩
  set outBa := rawCenteredLiftOut p.N (UInt64.ofNat p.qSrc) (UInt64.ofNat p.qDst) aView
  set params : List UInt64 := [UInt64.ofNat p.N, UInt64.ofNat p.qSrc, UInt64.ofNat p.qDst]
  set inAligns : Fin 1 → ℕ := fun _ => 8
  set outSizes : Fin 1 → ℕ := fun _ => 8 * p.N
  set outAligns : Fin 1 → ℕ := fun _ => 8
  let ℓ := abiLaunch singleThreadPtxConfig params inViews ByteArray.empty outSizes 0 L initScratch initOut
  have hNctas : ℓ.nctas = 1 := rfl
  have hNthr : ℓ.nthreads = 1 := rfl
  let : Inhabited (Fin ℓ.nctas × Fin ℓ.nthreads) :=
    ⟨(⟨0, by rw [hNctas]; decide⟩, ⟨0, by rw [hNthr]; decide⟩)⟩
  let : Subsingleton (Fin ℓ.nctas × Fin ℓ.nthreads) :=
    ⟨fun a b => by
      rcases a with ⟨⟨a1, ha1⟩, ⟨a2, ha2⟩⟩
      rcases b with ⟨⟨b1, hb1⟩, ⟨b2, hb2⟩⟩
      rw [hNctas] at ha1 hb1; rw [hNthr] at ha2 hb2
      congr <;> omega⟩
  let P := ℓ.prog prog.decoded
  have hAdm : ℓ.Admits prog.decoded :=
    abiLaunch_admits prog.decoded hParams hOnlyP hExt hDirs hPeers params inViews ByteArray.empty
      outSizes inAligns outAligns 0 L hL initScratch initOut
  -- Allocation facts
  obtain ⟨⟨A0, hA0, hA0Base, hA0Sz, hA0Init⟩,
          ⟨A1, hA1, hA1Base, hA1Sz, hA1Init⟩,
          ⟨A2, hA2, hA2Base, hA2Sz, hA2Init⟩,
          _, ⟨A5, hA5, _, _, hA5Init⟩, hAOut⟩ :=
    abiLaunch_alloc_fixed (d := prog.decoded) params inViews ByteArray.empty outSizes 0 L initScratch initOut
  obtain ⟨A6, hA6, hA6Base, hA6Sz⟩ := hAOut ⟨0, by decide⟩
  obtain ⟨A7, hA7, hA7Base, hA7Sz, hA7Init⟩ :=
    abiLaunch_alloc_in (d := prog.decoded) params inViews ByteArray.empty outSizes inAligns outAligns 0 L hL initScratch initOut ⟨0, by decide⟩
  -- Parameter initial values
  obtain ⟨hInitP0, hInitP1, hInitP2, _, _⟩ :=
    prog_init_params_six (d := prog.decoded) (ℓ := ℓ) hPNames rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Address bounds & alignments
  have hParamsLt : L.paramsAddr < 2 ^ 64 := by have := hL.params_bounds.2.1; omega
  have hParamsHi : L.paramsAddr + 24 < 2 ^ 48 := by simpa [params] using hL.params_bounds.2.1
  have hParamsAl : L.paramsAddr % 8 = 0 := hL.params_bounds.2.2
  have hInDescLt : L.inViewsDescAddr < 2 ^ 64 := by have := hL.inDesc_bounds.2.1; omega
  have hInDescAl : L.inViewsDescAddr % 8 = 0 := hL.inDesc_bounds.2.2
  have hOutDescLt : L.outViewsDescAddr < 2 ^ 64 := by have := hL.outDesc_bounds.2.1; omega
  have hOutDescAl : L.outViewsDescAddr % 8 = 0 := hL.outDesc_bounds.2.2
  have hIn0Hi : L.inAddrs ⟨0, by decide⟩ + 8 * p.N < 2 ^ 48 := by
    have := (hL.in_bounds ⟨0, by decide⟩).2.1; rw [hsz0] at this; exact this
  have hIn0Al : L.inAddrs ⟨0, by decide⟩ % 8 = 0 := (hL.in_bounds ⟨0, by decide⟩).2.2
  have hOutHi : L.outAddrs ⟨0, by decide⟩ + 8 * p.N < 2 ^ 48 := (hL.out_bounds ⟨0, by decide⟩).2.1
  have hOutAl : L.outAddrs ⟨0, by decide⟩ % 8 = 0 := (hL.out_bounds ⟨0, by decide⟩).2.2
  have hNLt : p.N < 2 ^ 64 := by omega
  have hQSrcLt : p.qSrc < 2 ^ 64 := by rw [hwSrc] at h2qSrc; omega
  have hQDstLt : p.qDst < 2 ^ 64 := by rw [hwDst] at h2qDst; omega
  have hNTo : (UInt64.ofNat p.N).toNat = p.N := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hNLt]
  have hQSrcTo : (UInt64.ofNat p.qSrc).toNat = p.qSrc := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hQSrcLt]
  have hQDstTo : (UInt64.ofNat p.qDst).toNat = p.qDst := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hQDstLt]
  -- Write locations: output buffer (alloc 6, offsets 0 .. 8*p.N - 1)
  let writeLocs : Loc → Prop := fun l => ∃ off < 8 * p.N, l = .heap 6 off
  have hNoWrParam : ∀ v j, ¬ writeLocs (.byte v none j) := fun _ _ ⟨_, _, h⟩ => by cases h
  have hNoWrHeap : ∀ k, k ≠ 6 → ∀ off, ¬ writeLocs (.heap k off) := fun k hk _ ⟨_, _, h⟩ => by
    injection h with hk'; exact hk hk'
  have hEnvEq : P.env default = ℓ.env prog.decoded 0 0 := rfl
  have hCodeEq : (P.env default).code = prog.decoded.body := rfl
  -- Param addressing
  have hElP0 : (P.env default).elems (.sp .param) 8 1 262144 =
      some [(List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_0" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc0, hLoc0B]
  have hElP1 : (P.env default).elems (.sp .param) 8 1 524288 =
      some [(List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_1" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc1, hLoc1B]
  have hElP2 : (P.env default).elems (.sp .param) 8 1 786432 =
      some [(List.range 8).map fun j => .byte "bgv_rns_centered_lift_mod_param_2" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc2, hLoc2B]
  have hElParam : ∀ idx : ℕ, idx < 3 →
      (P.env default).elems (.sp .global) 8 1 (L.paramsAddr + 8 * idx) =
        some [(List.range 8).map fun j => .heap 0 (8 * idx + j)] := fun idx hidx => by
    rw [hEnvEq]
    have h := env_elems_global_alloc hOnlyP hExt hAdm hA0 (width := 8) (addr := L.paramsAddr + 8 * idx)
      (by decide) (by omega) (by rw [hA0Base]; omega) (by rw [hA0Base, hA0Sz]; simp [params]; omega)
    simpa [hA0Base, Nat.add_sub_cancel_left] using h
  have hElInD0 : (P.env default).elems (.sp .global) 8 1 L.inViewsDescAddr =
      some [(List.range 8).map fun j => .heap 1 (0 + j)] := by
    rw [hEnvEq]
    simpa [hA1Base] using env_elems_global_alloc hOnlyP hExt hAdm hA1 (width := 8) (addr := L.inViewsDescAddr)
      (by decide) hInDescAl (by omega) (by rw [hA1Base, hA1Sz]; omega)
  have hElOutD0 : (P.env default).elems (.sp .global) 8 1 L.outViewsDescAddr =
      some [(List.range 8).map fun j => .heap 2 (0 + j)] := by
    rw [hEnvEq]
    simpa [hA2Base] using env_elems_global_alloc hOnlyP hExt hAdm hA2 (width := 8) (addr := L.outViewsDescAddr)
      (by decide) hOutDescAl (by omega) (by rw [hA2Base, hA2Sz]; omega)
  -- Prologue: PCs 0 .. 16 → PC 17
  let delta : UInt64 := UInt64.ofNat p.qDst - UInt64.ofNat p.qSrc
  let s0 := (P.env default).start
  have hs0_pc : s0.pc = 0 := rfl
  have hs0_flt : s0.fault = false := rfl
  have seg0 : PtxSeg P 1 writeLocs s0 (s0.set 0 L.paramsAddr).adv (fun _ => False) :=
    PtxSeg.ldParam64 hs0_flt (by rw [hCodeEq, hBody, hs0_pc]; rfl) rfl hElP0
      (fun j _ => hNoWrParam _ _) hParamsLt (fun j _ => hInitP0 j)
  let s1 := (s0.set 0 L.paramsAddr).adv
  have seg1 : PtxSeg P 1 writeLocs s1 (s1.set 1 L.inViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.ldParam64 rfl (by rw [hCodeEq, hBody]; rfl) rfl hElP1
      (fun j _ => hNoWrParam _ _) hInDescLt (fun j _ => hInitP1 j)
  let s2 := (s1.set 1 L.inViewsDescAddr).adv
  have seg2 : PtxSeg P 1 writeLocs s2 (s2.set 2 L.outViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.ldParam64 rfl (by rw [hCodeEq, hBody]; rfl) rfl hElP2
      (fun j _ => hNoWrParam _ _) hOutDescLt (fun j _ => hInitP2 j)
  let s3 := (s2.set 2 L.outViewsDescAddr).adv
  have seg3 : PtxSeg P 1 writeLocs s3 (s3.set 3 L.paramsAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s3, s2, s1, s0]; rfl) rfl rfl
  let s4 := (s3.set 3 L.paramsAddr).adv
  have seg4 : PtxSeg P 1 writeLocs s4 (s4.set 4 p.qSrc).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s4]; exact ofInt_add_nat_u64 L.paramsAddr 8 (by omega))
      (by simpa only [Nat.mul_one] using hElParam 1 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) hQSrcLt
      (fun j hj => by simpa [params, hQSrcTo] using hA0Init 1 (by simp [params]) j hj)
  let s5 := (s4.set 4 p.qSrc).adv
  have seg5 : PtxSeg P 1 writeLocs s5 (s5.set 5 p.N).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s5, s4]; simpa using ofInt_add_nat_u64 L.paramsAddr 0 (by omega))
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hElParam 0 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) hNLt
      (fun j hj => by simpa [params, hNTo] using hA0Init 0 (by simp [params]) j hj)
  let s6 := (s5.set 5 p.N).adv
  have hEq0 : AluOp.apply (.setp .eq 64 true) [p.N, 0] = 0 := by
    have := alu_setp_eq_u64 (UInt64.ofNat p.N) 0
    rw [hNTo] at this; simpa [show p.N ≠ 0 by omega] using this
  have seg6 : PtxSeg P 1 writeLocs s6 (s6.set 6 0).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s6]) rfl hEq0
  let s7 := (s6.set 6 0).adv
  have seg7 : PtxSeg P 1 writeLocs s7 s7.adv (fun _ => False) :=
    PtxSeg.braFall rfl (by rw [hCodeEq, hBody]; rfl) (by simp [Guard.eval, TState.val, s7])
  let s8 := s7.adv
  have seg8 : PtxSeg P 1 writeLocs s8 (s8.set 7 L.inViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s8, s7, s6, s5, s4, s3, s2]; rfl) rfl rfl
  let s9 := (s8.set 7 L.inViewsDescAddr).adv
  have seg9 : PtxSeg P 1 writeLocs s9 (s9.set 8 (L.inAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s9]; simpa using ofInt_add_nat_u64 L.inViewsDescAddr 0 (by omega))
      hElInD0 (fun j _ => hNoWrHeap 1 (by decide) _) (by omega)
      (fun j hj => by simpa using hA1Init ⟨0, by decide⟩ j hj)
  let s10 := (s9.set 8 (L.inAddrs ⟨0, by decide⟩)).adv
  have seg10 : PtxSeg P 1 writeLocs s10 (s10.set 9 0).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s10]; rfl) rfl rfl
  let s11 := (s10.set 9 0).adv
  have seg11 : PtxSeg P 1 writeLocs s11 (s11.set 10 L.outViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3]; rfl) rfl rfl
  let s12 := (s11.set 10 L.outViewsDescAddr).adv
  have seg12 : PtxSeg P 1 writeLocs s12 (s12.set 11 (L.outAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s12]; simpa using ofInt_add_nat_u64 L.outViewsDescAddr 0 (by omega))
      hElOutD0 (fun j _ => hNoWrHeap 2 (by decide) _) (by omega)
      (fun j hj => by simpa using hA2Init ⟨0, by decide⟩ j hj)
  let s13 := (s12.set 11 (L.outAddrs ⟨0, by decide⟩)).adv
  have seg13 : PtxSeg P 1 writeLocs s13 (s13.set 12 p.qDst).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]; exact ofInt_add_nat_u64 L.paramsAddr 16 (by omega))
      (by simpa only [show (8 : ℕ) * 2 = 16 from rfl] using hElParam 2 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) hQDstLt
      (fun j hj => by simpa [params, hQDstTo] using hA0Init 2 (by simp [params]) j hj)
  let s14 := (s13.set 12 p.qDst).adv
  have seg14 : PtxSeg P 1 writeLocs s14 (s14.set 13 delta.toNat).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl
      (by simp [s14, s13, s12, s11, s10, s9, s8, s7, s6, s5]; try rfl) rfl
      (by have := alu_sub_u64 (UInt64.ofNat p.qDst) (UInt64.ofNat p.qSrc); rwa [hQDstTo, hQSrcTo] at this)
  let s15 := (s14.set 13 delta.toNat).adv
  have seg15 : PtxSeg P 1 writeLocs s15 (s15.set 14 (L.outAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s15, s14, s13]; rfl) rfl rfl
  let s16 := (s15.set 14 (L.outAddrs ⟨0, by decide⟩)).adv
  have seg16 : PtxSeg P 1 writeLocs s16 (s16.set 15 (L.inAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s16, s15, s14, s13, s12, s11, s10]; rfl) rfl rfl
  let s17 := (s16.set 15 (L.inAddrs ⟨0, by decide⟩)).adv
  have segPrologue : PtxSeg P 1 writeLocs s0 s17 (fun _ => False) :=
    seg0.thenNoWr seg1 |>.thenNoWr seg2 |>.thenNoWr seg3 |>.thenNoWr seg4
      |>.thenNoWr seg5 |>.thenNoWr seg6 |>.thenNoWr seg7 |>.thenNoWr seg8
      |>.thenNoWr seg9 |>.thenNoWr seg10 |>.thenNoWr seg11 |>.thenNoWr seg12
      |>.thenNoWr seg13 |>.thenNoWr seg14 |>.thenNoWr seg15 |>.thenNoWr seg16
  -- Loop state sequence `S : ℕ → TState Reg` (PCs 17 .. 27)
  let aWord (k : ℕ) : UInt64 := (readU64LE aView (8 * k)).getD 0
  let twoWord (k : ℕ) : UInt64 := aWord k + aWord k
  let addWord (k : ℕ) : UInt64 := if (twoWord k).toNat < p.qSrc then 0 else delta
  let resWord (k : ℕ) : UInt64 := aWord k + addWord k
  have hResEq : ∀ k, resWord k = rawCenteredLiftWord (UInt64.ofNat p.qSrc) (UInt64.ofNat p.qDst) (aWord k) := fun k => by
    simp [resWord, addWord, twoWord, delta, rawCenteredLiftWord, hQSrcTo]
  let stepState (k : ℕ) (sk : TState Reg) : TState Reg :=
    let t1 := (sk.set 16 (aWord k).toNat).adv
    let t2 := (t1.set 17 (twoWord k).toNat).adv
    let t3 := (t2.set 18 (if (twoWord k).toNat < p.qSrc then 1 else 0)).adv
    let t4 := (t3.set 19 (addWord k).toNat).adv
    let t5 := (t4.set 20 (resWord k).toNat).adv
    let t6 := t5.adv
    let t7 := (t6.set 15 (L.inAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    let t8 := (t7.set 14 (L.outAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    let t9 := (t8.set 9 (k + 1)).adv
    let t10 := (t9.set 21 (if k + 1 < p.N then 1 else 0)).adv
    if k + 1 < p.N then { t10 with pc := 17 } else t10.adv
  let S : ℕ → TState Reg := Nat.rec s17 stepState
  have hSInv : ∀ k ≤ p.N,
      (S k).fault = false ∧
      (S k).pc = (if k < p.N then 17 else 28) ∧
      (S k).regs 4 = some p.qSrc ∧
      (S k).regs 5 = some p.N ∧
      (S k).regs 9 = some k ∧
      (S k).regs 13 = some delta.toNat ∧
      (S k).regs 14 = some (L.outAddrs ⟨0, by decide⟩ + 8 * k) ∧
      (S k).regs 15 = some (L.inAddrs ⟨0, by decide⟩ + 8 * k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl,
        by simp [S, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, hs0_pc, show 0 < p.N by omega],
        by simp [S, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5],
        by simp [S, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6],
        by simp [S, s17, s16, s15, s14, s13, s12, s11],
        by simp [S, s17, s16, s15],
        by simp [S, s17, s16],
        by simp [S, s17]⟩
    | succ k ih =>
      obtain ⟨hflt, hpc, hr4, hr5, hr9, hr13, hr14, hr15⟩ := ih (Nat.le_of_succ_le hk)
      rw [ite_eq_left (by omega : k < p.N)] at hpc
      have hStep : S (k + 1) = stepState k (S k) := rfl
      rw [hStep]
      by_cases hlt1 : k + 1 < p.N
      · refine ⟨by simp [stepState, hlt1, hflt], by simp [stepState, hlt1],
          by simp [stepState, hlt1, hr4], by simp [stepState, hlt1, hr5],
          by simp [stepState, hlt1], by simp [stepState, hlt1, hr13],
          by simp [stepState, hlt1], by simp [stepState, hlt1]⟩
      · refine ⟨by simp [stepState, hlt1, hflt], by simp [stepState, hlt1, hpc],
          by simp [stepState, hlt1, hr4], by simp [stepState, hlt1, hr5],
          by simp [stepState, hlt1], by simp [stepState, hlt1, hr13],
          by simp [stepState, hlt1], by simp [stepState, hlt1]⟩
  -- Loop body segment for iteration `k < p.N`
  let W (k : ℕ) (l : Loc) : Prop := ∃ j < 8, l = .heap 6 (8 * k + j)
  have hLoopStep : ∀ k, k < p.N →
      { seg : PtxSeg P 1 writeLocs (S k) (S (k + 1)) (W k) //
        ∀ j < 8, HasWrite seg.tr 6 (8 * k + j)
          (((resWord k >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) } := fun k hk => by
    obtain ⟨hflt, hpc, hr4, hr5, hr9, hr13, hr14, hr15⟩ := hSInv k (Nat.le_of_lt hk)
    rw [ite_eq_left hk] at hpc
    have hRdA : readU64LE aView (8 * k) = some (aWord k) := by
      unfold aWord readU64LE
      have hle : 8 * k + 8 ≤ aView.data.size := by change 8 * k + 8 ≤ aView.size; omega
      rw [dite_eq_left hle]; rfl
    have hElSrc : (P.env default).elems (.sp .global) 8 1 (L.inAddrs ⟨0, by decide⟩ + 8 * k) =
        some [(List.range 8).map fun j => .heap 7 (8 * k + j)] := by
      rw [hEnvEq]
      have h := env_elems_global_alloc hOnlyP hExt hAdm hA7 (width := 8) (addr := L.inAddrs ⟨0, by decide⟩ + 8 * k)
        (by decide) (by omega) (by rw [hA7Base]; omega) (by rw [hA7Base, hA7Sz, hsz0]; omega)
      simpa [hA7Base, Nat.add_sub_cancel_left] using h
    have hElDst : (P.env default).elems (.sp .global) 8 1 (L.outAddrs ⟨0, by decide⟩ + 8 * k) =
        some [(List.range 8).map fun j => .heap 6 (8 * k + j)] := by
      rw [hEnvEq]
      have h := env_elems_global_alloc hOnlyP hExt hAdm hA6 (width := 8) (addr := L.outAddrs ⟨0, by decide⟩ + 8 * k)
        (by decide) (by omega) (by rw [hA6Base]; omega) (by rw [hA6Base, hA6Sz]; simp [outSizes]; omega)
      simpa [hA6Base, Nat.add_sub_cancel_left] using h
    -- 17: ld.global.u64 16, [15+0]
    let t1 := ((S k).set 16 (aWord k).toNat).adv
    have g17 : PtxSeg P 1 writeLocs (S k) t1 (fun _ => False) :=
      PtxSeg.ldHeap 8 hflt (by rw [hCodeEq, hBody, hpc]; rfl)
        (by simp [hr15]; simpa using ofInt_add_nat_u64 (L.inAddrs ⟨0, by decide⟩ + 8 * k) 0 (by omega))
        hElSrc (fun j _ => hNoWrHeap 7 (by decide) _) (aWord k).toNat_lt
        (fun j hj => by
          have hb := (readU64LE_byte_bits hRdA j hj).2
          exact (hA7Init (8 * k + j) (by rw [hsz0]; omega)).trans (congrArg Val.num hb))
    -- 18: shl.b64 17, 16, 1
    let t2 := (t1.set 17 (twoWord k).toNat).adv
    have g18 : PtxSeg P 1 writeLocs t1 t2 (fun _ => False) :=
      PtxSeg.alu (by simp [t1, hflt]) (by rw [hCodeEq, hBody, show t1.pc = 18 by simp [t1, hpc]]; rfl) rfl
        (by simp [t1]; try rfl) rfl (by simpa [twoWord] using alu_shl_one_u64 (aWord k))
    -- 19: setp.lt.u64 18, 17, 4
    let t3 := (t2.set 18 (if (twoWord k).toNat < p.qSrc then 1 else 0)).adv
    have g19 : PtxSeg P 1 writeLocs t2 t3 (fun _ => False) :=
      PtxSeg.alu (by simp [t2, t1, hflt]) (by rw [hCodeEq, hBody, show t2.pc = 19 by simp [t2, t1, hpc]]; rfl) rfl
        (by simp [t2, t1, hr4]; try rfl) rfl
        (by have := alu_setp_lt_u64 (twoWord k) (UInt64.ofNat p.qSrc); rwa [hQSrcTo] at this)
    -- 20: selp 19, 0, 13, 18
    let t4 := (t3.set 19 (addWord k).toNat).adv
    have g20 : PtxSeg P 1 writeLocs t3 t4 (fun _ => False) :=
      PtxSeg.alu (by simp [t3, t2, t1, hflt]) (by rw [hCodeEq, hBody, show t3.pc = 20 by simp [t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t3, t2, t1, hr13]; try rfl) rfl
        (by
          have := alu_selp_prop 0 delta.toNat ((twoWord k).toNat < p.qSrc)
          by_cases hlt : (twoWord k).toNat < p.qSrc <;> simp [addWord, hlt] at this ⊢ <;> exact this)
    -- 21: add.u64 20, 16, 19
    let t5 := (t4.set 20 (resWord k).toNat).adv
    have g21 : PtxSeg P 1 writeLocs t4 t5 (fun _ => False) :=
      PtxSeg.alu (by simp [t4, t3, t2, t1, hflt]) (by rw [hCodeEq, hBody, show t4.pc = 21 by simp [t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t4, t3, t2, t1]; try rfl) rfl (by simpa [resWord] using alu_add_u64 (aWord k) (addWord k))
    -- 22: st.global.u64 [14+0], 20
    let t6 := t5.adv
    have hIn0Hi0 : L.inAddrs 0 + 8 * p.N < 2 ^ 48 := hIn0Hi
    have hOutHi0 : L.outAddrs 0 + 8 * p.N < 2 ^ 48 := hOutHi
    have h22flt : t5.fault = false := by simp [t5, t4, t3, t2, t1, hflt]
    have h22code : (P.env default).code[t5.pc]? = some (none, .st .weak (.sp .global) 8 (.disp 14 64 0) [.reg 20]) := by
      rw [hCodeEq, hBody, show t5.pc = 22 by simp [t5, t4, t3, t2, t1, hpc]]; rfl
    have h22addr : t5.val (P.env default) (.disp 14 64 0) = some (L.outAddrs ⟨0, by decide⟩ + 8 * k) := by
      simp [t5, t4, t3, t2, t1, hr14]; simpa using ofInt_add_nat_u64 (L.outAddrs ⟨0, by decide⟩ + 8 * k) 0 (by omega)
    have h22val : t5.val (P.env default) (.reg 20) = some (resWord k).toNat := by simp [t5]
    let g22 : PtxSeg P 1 writeLocs t5 t6 (W k) :=
      PtxSeg.stHeap64 h22flt h22code h22addr h22val hElDst (by decide) (fun j hj => ⟨8 * k + j, by omega, rfl⟩)
    have hW22 : ∀ j < 8, HasWrite g22.tr 6 (8 * k + j)
        (((resWord k >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) := fun j hj => by
      simpa [g22, UInt64.ofNat_toNat] using PtxSeg.stHeap64_hasWrite (P := P) (numOut := 1) (writeLocs := writeLocs)
        (resWord k).toNat_lt h22flt h22code h22addr h22val hElDst (by decide) (fun j hj => ⟨8 * k + j, by omega, rfl⟩) j hj
    -- 23: add.u64 15, 15, 8
    let t7 := (t6.set 15 (L.inAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    have g23 : PtxSeg P 1 writeLocs t6 t7 (fun _ => False) :=
      PtxSeg.alu (by simp [t6, t5, t4, t3, t2, t1, hflt])
        (by rw [hCodeEq, hBody, show t6.pc = 23 by simp [t6, t5, t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t6, t5, t4, t3, t2, t1, hr15]; try rfl) rfl
        (by rw [alu_add_nat_lt (by omega)]; change L.inAddrs 0 + 8 * k + 8 = L.inAddrs 0 + 8 * (k + 1); omega)
    -- 24: add.u64 14, 14, 8
    let t8 := (t7.set 14 (L.outAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    have g24 : PtxSeg P 1 writeLocs t7 t8 (fun _ => False) :=
      PtxSeg.alu (by simp [t7, t6, t5, t4, t3, t2, t1, hflt])
        (by rw [hCodeEq, hBody, show t7.pc = 24 by simp [t7, t6, t5, t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t7, t6, t5, t4, t3, t2, t1, hr14]; try rfl) rfl
        (by rw [alu_add_nat_lt (by omega)]; change L.outAddrs 0 + 8 * k + 8 = L.outAddrs 0 + 8 * (k + 1); omega)
    -- 25: add.u64 9, 9, 1
    let t9 := (t8.set 9 (k + 1)).adv
    have g25 : PtxSeg P 1 writeLocs t8 t9 (fun _ => False) :=
      PtxSeg.alu (by simp [t8, t7, t6, t5, t4, t3, t2, t1, hflt])
        (by rw [hCodeEq, hBody, show t8.pc = 25 by simp [t8, t7, t6, t5, t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t8, t7, t6, t5, t4, t3, t2, t1, hr9]) rfl (alu_add_nat_lt (by omega))
    -- 26: setp.lt.u64 21, 9, 5
    let t10 := (t9.set 21 (if k + 1 < p.N then 1 else 0)).adv
    have hLtRes : AluOp.apply (.setp .lt 64 false) [k + 1, p.N] = if k + 1 < p.N then 1 else 0 := by
      have h := alu_setp_lt_u64 (UInt64.ofNat (k + 1)) (UInt64.ofNat p.N)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hNTo] at h; exact h
    have g26 : PtxSeg P 1 writeLocs t9 t10 (fun _ => False) :=
      PtxSeg.alu (by simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hflt])
        (by rw [hCodeEq, hBody, show t9.pc = 26 by simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t9, t8, t7, t6, t5, t4, t3, t2, t1, hr5]) rfl hLtRes
    -- 27: @21 bra 17
    have g27 : PtxSeg P 1 writeLocs t10 (S (k + 1)) (fun _ => False) := by
      change PtxSeg P 1 writeLocs t10 (if k + 1 < p.N then { t10 with pc := 17 } else t10.adv) (fun _ => False)
      by_cases hlt1 : k + 1 < p.N
      · rw [ite_eq_left hlt1]
        exact PtxSeg.braTaken (by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hflt])
          (by rw [hCodeEq, hBody, show t10.pc = 27 by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hpc]]; rfl)
          (by simpa [hlt1] using guard_eval_pred (P.env default) t10 21 (k + 1 < p.N) (by simp [t10]))
      · rw [ite_eq_right hlt1]
        exact PtxSeg.braFall (by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hflt])
          (by rw [hCodeEq, hBody, show t10.pc = 27 by simp [t10, t9, t8, t7, t6, t5, t4, t3, t2, t1, hpc]]; rfl)
          (by simpa [hlt1] using guard_eval_pred (P.env default) t10 21 (k + 1 < p.N) (by simp [t10]))
    let head := g17.thenNoWr g18 |>.thenNoWr g19 |>.thenNoWr g20 |>.thenNoWr g21
    let tail := g23.thenNoWr g24 |>.thenNoWr g25 |>.thenNoWr g26 |>.thenNoWr g27
    let body := ((head.trans g22 (fun _ h => h.elim)).trans tail (fun _ _ h => h.elim)).weakenWritten
      (fun _ h => h.elim (fun h1 => h1.elim False.elim id) False.elim)
    exact ⟨body, fun j hj => HasWrite.append_left (HasWrite.append_right (hW22 j hj))⟩
  -- Stitch full loop `0 .. p.N`
  have hWDisj : ∀ k₁ k₂, k₁ < p.N → k₂ < p.N → k₁ ≠ k₂ → ∀ l, W k₁ l → ¬ W k₂ l := by
    intro k₁ k₂ _ _ hne l ⟨j₁, hj₁, h1⟩ ⟨j₂, hj₂, h2⟩
    rw [h2] at h1; injection h1 with _ hoff; omega
  let segLoop := PtxSeg.loop S W (fun k hk => (hLoopStep k hk).1) hWDisj p.N (le_refl _)
  -- Final exit step at pc = 28
  obtain ⟨hfltEnd, hpcEnd, _, _, _, _, _, _⟩ := hSInv p.N (le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl p.N)] at hpcEnd
  have segExit : PtxSeg P 1 writeLocs (S p.N) { S p.N with pc := (P.env default).code.length } (fun _ => False) :=
    PtxSeg.exit hfltEnd (by rw [hCodeEq, hBody, hpcEnd]; rfl)
  let segAll := (segPrologue.trans segLoop (fun _ h => h.elim)).trans segExit (fun _ _ h => h.elim)
  -- Convert `segAll` into `SingleThreadPtxSpec` and conclude via `to_exec_bundle`
  have hOutBaSz : outBa.size = 8 * p.N := rawCenteredLiftOut_size p.N (UInt64.ofNat p.qSrc) (UInt64.ofNat p.qDst) aView
  have spec : SingleThreadPtxSpec P 1 outSizes 0 (fun _ => outBa) :=
    segAll.toSpec (by rw [hCodeEq]; exact hSimple) rfl
      (fun k => Or.inr ⟨hNoWrHeap 5 (by decide) _, by
        have h0 : ((0 : UInt32) >>> UInt32.ofNat (8 * k.val) &&& 255).toUInt8.toNat = 0 := by
          have hk4 := k.isLt; interval_cases k.val <;> decide
        rw [h0]; exact hA5Init k.val k.isLt⟩)
      (fun ⟨j, hj⟩ => by
        have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨hOutBaSz, fun off hoff => Or.inl ?_⟩
        have hoffN : off < 8 * p.N := hoff
        set k := off / 8
        set b := off % 8
        have hk : k < p.N := by omega
        have hb : b < 8 := by omega
        have hoffEq : 8 * k + b = off := by omega
        have hByteEq : (((resWord k >>> UInt64.ofNat (8 * b)) &&& 0xFF).toUInt8) =
            outBa.data[off]'(by change off < outBa.size; omega) := by
          rw [hResEq k]
          simp only [outBa, rawCenteredLiftOut, ofWords, Array.getElem_ofFn, aWord, k, b]
        have hwLoop := PtxSeg.loop_hasWrite S W (fun k hk => (hLoopStep k hk).1) hWDisj
          (le_refl p.N) hk ((hLoopStep k hk).2 b hb)
        rw [hoffEq, hByteEq] at hwLoop
        exact HasWrite.append_left (HasWrite.append_right hwLoop))
      (prog_init_ok prog.decoded ℓ)
      (prog_space_ok prog.decoded ℓ)
  exact ⟨hAdm, spec.to_exec_bundle⟩

set_option maxRecDepth 4096 in
theorem rnsCenteredLiftMod_ptx_terminates (p : RnsConvParam) (hfits : rnsCenteredLiftModFits p)
    (inViews : Fin 1 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N) :
    ptxSemantics.Terminates rnsCenteredLiftMod_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, UInt64.ofNat p.qSrc, UInt64.ofNat p.qDst] 1 1
      inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawCenteredLiftOut p.N (UInt64.ofNat p.qSrc) (UInt64.ofNat p.qDst) (inViews ⟨0, by decide⟩)) := by
  obtain ⟨prog, hDec, hExt, hDirs, hPeers, hParams, hLen, hSimple, hOnlyP, hPNames,
    hLoc0, hLoc0B, hLoc1, hLoc1B, hLoc2, hLoc2B, hBody⟩ := rnsCenteredLiftMod_ptx_decode
  rw [rnsCenteredLiftMod_ptx_decoded] at hDec
  cases Option.some.inj hDec
  exact rnsCenteredLiftMod_exec p hfits inViews hsz0 hExt hDirs hPeers hParams hLen hSimple
    hOnlyP hPNames hLoc0 hLoc0B hLoc1 hLoc1B hLoc2 hLoc2B hBody

end SigabaNeo.Lattices.GPU
