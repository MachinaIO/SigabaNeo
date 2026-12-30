import SigabaNeoStd.GPU.PTX.Alu
import SigabaNeoStd.GPU.PTX.Rem
import SigabaNeoStd.Lattices.GPU.Decode.BaseLift
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

attribute [local irreducible] RemPtxRegs.endState

/-! ## 1. Decoded Lachesis kernel properties for `bgv_rns_base_lift` -/

private def baseLiftRemRegs : RemPtxRegs :=
  { rU0 := 20, rU1 := 21, rD := 8, rV := 9, rS := 18,
    t0 := 22, t1 := 23, t2 := 24, t3 := 25, t4 := 26, t5 := 27, t6 := 28,
    t7 := 29, t8 := 30, t9 := 31, t10 := 32, t11 := 33, t12 := 34, t13 := 35,
    t14 := 36, t15 := 37, t16 := 38, t17 := 39, t18 := 40, t19 := 41, t20 := 42,
    t21 := 43, t22 := 44, t23 := 45, t24 := 46, t25 := 47, t26 := 48 }

private theorem baseLiftRemRegs_valid : baseLiftRemRegs.valid = true := by decide

private theorem baseLiftRemRegs_body :
    ∀ j (hj : j < 27), rnsBaseLift_kernel.body[23 + j]? = some (baseLiftRemRegs.instrs[j]'(by simpa [RemPtxRegs.instrs] using hj)) := by
  intro j hj
  interval_cases j <;> rfl

private theorem rnsBaseLift_ptx_decode :
    ∃ p : PtxProgram, decodePtx rnsBaseLiftArt = some p ∧
      p.decoded.ext = none ∧
      p.decoded.dirs = [] ∧
      p.decoded.peers = false ∧
      (p.decoded.params.length = 6 ∧ ∀ v ∈ p.decoded.params, v.size = 8) ∧
      p.decoded.body.length = 58 ∧
      bodyIsSimple p.decoded.body = true ∧
      (∀ v ∈ p.decoded.V.vars, v.space = .param) ∧
      (p.decoded.params.map (·.name) = [
        "bgv_rns_base_lift_param_0", "bgv_rns_base_lift_param_1",
        "bgv_rns_base_lift_param_2", "bgv_rns_base_lift_param_3",
        "bgv_rns_base_lift_param_4", "bgv_rns_base_lift_param_5"]) ∧
      (p.decoded.V.locate 0 0 .param 8 262144 = some (.byte "bgv_rns_base_lift_param_0" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (262144 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_base_lift_param_0" none j)) ∧
      (p.decoded.V.locate 0 0 .param 8 524288 = some (.byte "bgv_rns_base_lift_param_1" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (524288 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_base_lift_param_1" none j)) ∧
      (p.decoded.V.locate 0 0 .param 8 786432 = some (.byte "bgv_rns_base_lift_param_2" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (786432 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_base_lift_param_2" none j)) ∧
      p.decoded.body = rnsBaseLift_kernel.body := by
  refine ⟨rnsBaseLift_prog, rnsBaseLift_ptx_decoded, rfl, rfl, rfl,
    ⟨rfl, by decide⟩, rfl, by decide, ?_, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  intro v hv
  simp [rnsBaseLift_prog, rnsBaseLift_kernel, abiV1Vars, abiV1Param] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. Complete `ptxSemantics.Terminates` proof for `bgv_rns_base_lift` -/

set_option maxHeartbeats 800000 in
private theorem rnsBaseLift_exec (p : RnsConvParam) (hfits : rnsBaseLiftFits p)
    (inViews : Fin 1 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N)
    {prog : PtxProgram}
    (hExt : prog.decoded.ext = none)
    (hDirs : prog.decoded.dirs = [])
    (hPeers : prog.decoded.peers = false)
    (hParams : prog.decoded.params.length = 6 ∧ ∀ v ∈ prog.decoded.params, v.size = 8)
    (_hLen : prog.decoded.body.length = 58)
    (hSimple : bodyIsSimple prog.decoded.body = true)
    (hOnlyP : ∀ v ∈ prog.decoded.V.vars, v.space = .param)
    (hPNames : prog.decoded.params.map (·.name) = [
      "bgv_rns_base_lift_param_0", "bgv_rns_base_lift_param_1",
      "bgv_rns_base_lift_param_2", "bgv_rns_base_lift_param_3",
      "bgv_rns_base_lift_param_4", "bgv_rns_base_lift_param_5"])
    (hLoc0 : prog.decoded.V.locate 0 0 .param 8 262144 = some (.byte "bgv_rns_base_lift_param_0" none 0))
    (hLoc0B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (262144 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_base_lift_param_0" none j))
    (hLoc1 : prog.decoded.V.locate 0 0 .param 8 524288 = some (.byte "bgv_rns_base_lift_param_1" none 0))
    (hLoc1B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (524288 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_base_lift_param_1" none j))
    (hLoc2 : prog.decoded.V.locate 0 0 .param 8 786432 = some (.byte "bgv_rns_base_lift_param_2" none 0))
    (hLoc2B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (786432 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_base_lift_param_2" none j))
    (hBody : prog.decoded.body = rnsBaseLift_kernel.body) :
    ptxSemantics.Terminates prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, (modNormParams p.qDst).pow2s, (modNormParams p.qDst).s,
       (modNormParams p.qDst).d, (modNormParams p.qDst).v] 1 1
      inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawBaseLiftOut p.N (modNormParams p.qDst).pow2s (modNormParams p.qDst).s
        (modNormParams p.qDst).d (modNormParams p.qDst).v (inViews ⟨0, by decide⟩)) := by
  rcases hfits with ⟨hN1, hNle, hqSrc3, hqDst3, h2qSrc, h2qDst, hwSrc, hwDst⟩
  refine ⟨singleThreadPtxConfig, rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro L hL initScratch initOut
  set aView := inViews ⟨0, by decide⟩
  set mp := modNormParams p.qDst
  set pow2s := mp.pow2s
  set sParam := mp.s
  set dParam := mp.d
  set vParam := mp.v
  set outBa := rawBaseLiftOut p.N pow2s sParam dParam vParam aView
  set params : List UInt64 := [UInt64.ofNat p.N, pow2s, sParam, dParam, vParam]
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
  have hParamsHi : L.paramsAddr + 40 < 2 ^ 48 := by simpa [params] using hL.params_bounds.2.1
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
  have hNTo : (UInt64.ofNat p.N).toNat = p.N := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hNLt]
  -- Write locations: output buffer (alloc 6, offsets 0 .. 8*p.N - 1)
  let writeLocs : Loc → Prop := fun l => ∃ off < 8 * p.N, l = .heap 6 off
  have hNoWrParam : ∀ v j, ¬ writeLocs (.byte v none j) := fun _ _ ⟨_, _, h⟩ => by cases h
  have hNoWrHeap : ∀ k, k ≠ 6 → ∀ off, ¬ writeLocs (.heap k off) := fun k hk _ ⟨_, _, h⟩ => by
    injection h with hk'; exact hk hk'
  have hEnvEq : P.env default = ℓ.env prog.decoded 0 0 := rfl
  have hCodeEq : (P.env default).code = prog.decoded.body := rfl
  -- Param addressing
  have hElP0 : (P.env default).elems (.sp .param) 8 1 262144 =
      some [(List.range 8).map fun j => .byte "bgv_rns_base_lift_param_0" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc0, hLoc0B]
  have hElP1 : (P.env default).elems (.sp .param) 8 1 524288 =
      some [(List.range 8).map fun j => .byte "bgv_rns_base_lift_param_1" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc1, hLoc1B]
  have hElP2 : (P.env default).elems (.sp .param) 8 1 786432 =
      some [(List.range 8).map fun j => .byte "bgv_rns_base_lift_param_2" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc2, hLoc2B]
  have hElParam : ∀ idx : ℕ, idx < 5 →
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
  -- Prologue: PCs 0 .. 19 → PC 20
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
  have seg4 : PtxSeg P 1 writeLocs s4 (s4.set 4 p.N).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s4]; simpa using ofInt_add_nat_u64 L.paramsAddr 0 (by omega))
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hElParam 0 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) hNLt
      (fun j hj => by simpa [params, hNTo] using hA0Init 0 (by simp [params]) j hj)
  let s5 := (s4.set 4 p.N).adv
  have seg5 : PtxSeg P 1 writeLocs s5 (s5.set 5 0).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s5]; try rfl) rfl
      (by have h := alu_setp_eq_u64 (UInt64.ofNat p.N) 0; rw [hNTo] at h; simpa [show p.N ≠ 0 by omega] using h)
  let s6 := (s5.set 5 0).adv
  have seg6 : PtxSeg P 1 writeLocs s6 s6.adv (fun _ => False) :=
    PtxSeg.braFall rfl (by rw [hCodeEq, hBody]; rfl) (by simp [Guard.eval, TState.val, s6])
  let s7 := s6.adv
  have seg7 : PtxSeg P 1 writeLocs s7 (s7.set 6 pow2s.toNat).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s7, s6, s5, s4]; exact ofInt_add_nat_u64 L.paramsAddr 8 (by omega))
      (by simpa only [Nat.mul_one] using hElParam 1 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) pow2s.toNat_lt
      (fun j hj => by simpa [params] using hA0Init 1 (by simp [params]) j hj)
  let s8 := (s7.set 6 pow2s.toNat).adv
  have seg8 : PtxSeg P 1 writeLocs s8 (s8.set 7 0).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s8]; rfl) rfl rfl
  let s9 := (s8.set 7 0).adv
  have seg9 : PtxSeg P 1 writeLocs s9 (s9.set 8 dParam.toNat).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s9, s8, s7, s6, s5, s4]; exact ofInt_add_nat_u64 L.paramsAddr 24 (by omega))
      (by simpa using hElParam 3 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) dParam.toNat_lt
      (fun j hj => by simpa [params] using hA0Init 3 (by simp [params]) j hj)
  let s10 := (s9.set 8 dParam.toNat).adv
  have seg10 : PtxSeg P 1 writeLocs s10 (s10.set 9 vParam.toNat).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s10, s9, s8, s7, s6, s5, s4]; exact ofInt_add_nat_u64 L.paramsAddr 32 (by omega))
      (by simpa using hElParam 4 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) vParam.toNat_lt
      (fun j hj => by simpa [params] using hA0Init 4 (by simp [params]) j hj)
  let s11 := (s10.set 9 vParam.toNat).adv
  have seg11 : PtxSeg P 1 writeLocs s11 (s11.set 10 L.inViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1]; rfl) rfl rfl
  let s12 := (s11.set 10 L.inViewsDescAddr).adv
  have seg12 : PtxSeg P 1 writeLocs s12 (s12.set 11 (L.inAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s12]; simpa using ofInt_add_nat_u64 L.inViewsDescAddr 0 (by omega))
      hElInD0 (fun j _ => hNoWrHeap 1 (by decide) _) (by omega)
      (fun j hj => by simpa using hA1Init ⟨0, by decide⟩ j hj)
  let s13 := (s12.set 11 (L.inAddrs ⟨0, by decide⟩)).adv
  have seg13 : PtxSeg P 1 writeLocs s13 (s13.set 12 L.outViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2]; rfl) rfl rfl
  let s14 := (s13.set 12 L.outViewsDescAddr).adv
  have seg14 : PtxSeg P 1 writeLocs s14 (s14.set 13 (L.outAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s14]; simpa using ofInt_add_nat_u64 L.outViewsDescAddr 0 (by omega))
      hElOutD0 (fun j _ => hNoWrHeap 2 (by decide) _) (by omega)
      (fun j hj => by simpa using hA2Init ⟨0, by decide⟩ j hj)
  let s15 := (s14.set 13 (L.outAddrs ⟨0, by decide⟩)).adv
  have seg15 : PtxSeg P 1 writeLocs s15 (s15.set 14 sParam.toNat).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4]; exact ofInt_add_nat_u64 L.paramsAddr 16 (by omega))
      (by simpa using hElParam 2 (by decide)) (fun j _ => hNoWrHeap 0 (by decide) _) sParam.toNat_lt
      (fun j hj => by simpa [params] using hA0Init 2 (by simp [params]) j hj)
  let s16 := (s15.set 14 sParam.toNat).adv
  have seg16 : PtxSeg P 1 writeLocs s16 (s16.set 15 (sParam &&& 63).toNat).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s16]; try rfl) rfl
      (by simpa using alu_and_u64 sParam 63)
  let s17 := (s16.set 15 (sParam &&& 63).toNat).adv
  have seg17 : PtxSeg P 1 writeLocs s17 (s17.set 16 (L.outAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s17, s16, s15]; rfl) rfl rfl
  let s18 := (s17.set 16 (L.outAddrs ⟨0, by decide⟩)).adv
  have seg18 : PtxSeg P 1 writeLocs s18 (s18.set 17 (L.inAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s18, s17, s16, s15, s14, s13]; rfl) rfl rfl
  let s19 := (s18.set 17 (L.inAddrs ⟨0, by decide⟩)).adv
  have hs63Lt : (sParam &&& 63).toNat < 2 ^ 32 := by
    have hlt64 : (sParam &&& 63).toNat < 64 := by
      rw [UInt64.toNat_and, show (63 : UInt64).toNat = 2 ^ 6 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)
    omega
  have seg19 : PtxSeg P 1 writeLocs s19 (s19.set 18 (sParam &&& 63).toNat).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s19, s18, s17]) rfl
      (alu_cvt_u32_u64_lt hs63Lt)
  let s20 := (s19.set 18 (sParam &&& 63).toNat).adv
  let segPrologue : PtxSeg P 1 writeLocs s0 s20 (fun _ => False) :=
    seg0.thenNoWr seg1 |>.thenNoWr seg2 |>.thenNoWr seg3 |>.thenNoWr seg4
      |>.thenNoWr seg5 |>.thenNoWr seg6 |>.thenNoWr seg7 |>.thenNoWr seg8
      |>.thenNoWr seg9 |>.thenNoWr seg10 |>.thenNoWr seg11 |>.thenNoWr seg12
      |>.thenNoWr seg13 |>.thenNoWr seg14 |>.thenNoWr seg15 |>.thenNoWr seg16
      |>.thenNoWr seg17 |>.thenNoWr seg18 |>.thenNoWr seg19
  -- Loop state sequence `S : ℕ → TState Reg`
  let aWord (k : ℕ) : UInt64 := (SigabaNeo.Hardware.readU64LE aView (8 * k)).getD 0
  let u0Word (k : ℕ) : UInt64 := aWord k * pow2s
  let u1Word (k : ℕ) : UInt64 := UInt64.ofNat ((aWord k).toNat * pow2s.toNat / 2 ^ 64)
  let resWord (k : ℕ) : UInt64 := remU128NormLimb (u1Word k) (u0Word k) sParam dParam vParam
  have hResEq : ∀ k, resWord k = remWord64 pow2s sParam dParam vParam (aWord k) := fun k => by
    unfold resWord remWord64 u0Word u1Word
    have hu0 : aWord k * pow2s = UInt64.ofNat ((aWord k).toNat * pow2s.toNat) := by
      rw [UInt64.ofNat_mul, UInt64.ofNat_toNat, UInt64.ofNat_toNat]
    rw [hu0]
  let S : ℕ → TState Reg := fun k =>
    Nat.rec s20 (fun j st =>
      let st1 := (st.set 19 (aWord j).toNat).adv
      let st2 := (st1.set 20 (u0Word j).toNat).adv
      let st3 := (st2.set 21 (u1Word j).toNat).adv
      let st4 := baseLiftRemRegs.endState (u1Word j) (u0Word j) sParam dParam vParam st3
      let st5 := st4.adv
      let st6 := (st5.set 16 (L.outAddrs ⟨0, by decide⟩ + 8 * (j + 1))).adv
      let st7 := (st6.set 17 (L.inAddrs ⟨0, by decide⟩ + 8 * (j + 1))).adv
      let st8 := (st7.set 7 (j + 1)).adv
      let st9 := (st8.set 49 (if j + 1 < p.N then 1 else 0)).adv
      if j + 1 < p.N then { st9 with pc := 20 } else st9.adv) k
  have hSInv : ∀ k ≤ p.N,
      (S k).fault = false ∧
      (S k).pc = (if k < p.N then 20 else 56) ∧
      (S k).regs 4 = some p.N ∧
      (S k).regs 6 = some pow2s.toNat ∧
      (S k).regs 7 = some k ∧
      (S k).regs 8 = some dParam.toNat ∧
      (S k).regs 9 = some vParam.toNat ∧
      (S k).regs 16 = some (L.outAddrs ⟨0, by decide⟩ + 8 * k) ∧
      (S k).regs 17 = some (L.inAddrs ⟨0, by decide⟩ + 8 * k) ∧
      (S k).regs 18 = some (sParam &&& 63).toNat := by
    intro k hk
    induction k with
    | zero =>
      simp only [S, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4,
        Nat.mul_zero, Nat.add_zero, show 0 < p.N by omega, ↓reduceIte]
      exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    | succ j ih =>
      obtain ⟨hflt, hpcPrev, hr4, hr6, _, hr8, hr9, _, _, hr18⟩ := ih (by omega)
      have hRemPres : ∀ (st : TState Reg) (r : Reg), r ∉ baseLiftRemRegs.written →
          (baseLiftRemRegs.endState (u1Word j) (u0Word j) sParam dParam vParam st).regs r = st.regs r :=
        fun st r hnot => RemPtxRegs.endState_reg_other _ _ _ _ _ _ st hnot
      have hRemFlt : ∀ (st : TState Reg),
          (baseLiftRemRegs.endState (u1Word j) (u0Word j) sParam dParam vParam st).fault = st.fault :=
        fun st => RemPtxRegs.endState_fault _ _ _ _ _ _ st
      have hRemPc : ∀ (st : TState Reg),
          (baseLiftRemRegs.endState (u1Word j) (u0Word j) sParam dParam vParam st).pc = st.pc + 27 :=
        fun st => RemPtxRegs.endState_pc _ _ _ _ _ _ st
      let st1 := ((S j).set 19 (aWord j).toNat).adv
      let st2 := (st1.set 20 (u0Word j).toNat).adv
      let st3 := (st2.set 21 (u1Word j).toNat).adv
      let st4 := baseLiftRemRegs.endState (u1Word j) (u0Word j) sParam dParam vParam st3
      let st5 := st4.adv
      let st6 := (st5.set 16 (L.outAddrs ⟨0, by decide⟩ + 8 * (j + 1))).adv
      let st7 := (st6.set 17 (L.inAddrs ⟨0, by decide⟩ + 8 * (j + 1))).adv
      let st8 := (st7.set 7 (j + 1)).adv
      let st9 := (st8.set 49 (if j + 1 < p.N then 1 else 0)).adv
      have hSstep : S (j + 1) = if j + 1 < p.N then { st9 with pc := 20 } else st9.adv := rfl
      have hset_flt : ∀ (st : TState Reg) r v, (st.set r v).fault = st.fault := fun _ _ _ => rfl
      have hadv_flt : ∀ (st : TState Reg), st.adv.fault = st.fault := fun _ => rfl
      have hset_pc : ∀ (st : TState Reg) r v, (st.set r v).pc = st.pc := fun _ _ _ => rfl
      have hadv_pc : ∀ (st : TState Reg), st.adv.pc = st.pc + 1 := fun _ => rfl
      have hst3_pres : ∀ r : Reg, r ≠ 19 → r ≠ 20 → r ≠ 21 → st3.regs r = (S j).regs r := fun r h1 h2 h3 => by
        simp only [st3, st2, st1, TState.adv]
        rw [tstate_set_regs_ne _ h3, tstate_set_regs_ne _ h2, tstate_set_regs_ne _ h1]
      have hst9_pres : ∀ r : Reg, r ≠ 49 → r ≠ 7 → r ≠ 17 → r ≠ 16 → r ∉ baseLiftRemRegs.written →
          r ≠ 19 → r ≠ 20 → r ≠ 21 → st9.regs r = (S j).regs r := fun r h49 h7 h17 h16 hrem h19 h20 h21 => by
        have hA : st9.regs r = st4.regs r := by
          simp only [st9, st8, st7, st6, st5, TState.adv]
          rw [tstate_set_regs_ne _ h49, tstate_set_regs_ne _ h7, tstate_set_regs_ne _ h17,
            tstate_set_regs_ne _ h16]
        exact hA.trans ((hRemPres st3 r hrem).trans (hst3_pres r h19 h20 h21))
      have hst9_flt : st9.fault = false := by
        have hA : st9.fault = st4.fault := by
          simp only [st9, st8, st7, st6, st5, hadv_flt, hset_flt]
        have hB : st3.fault = (S j).fault := by
          simp only [st3, st2, st1, hadv_flt, hset_flt]
        exact hA.trans ((hRemFlt st3).trans (hB.trans hflt))
      have hst9_r7 : st9.regs 7 = some (j + 1) := by
        simp only [st9, st8, TState.adv]
        rw [tstate_set_regs_ne _ (by decide), tstate_set_regs_eq]
      have hst9_r16 : st9.regs 16 = some (L.outAddrs ⟨0, by decide⟩ + 8 * (j + 1)) := by
        simp only [st9, st8, st7, st6, TState.adv]
        rw [tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide),
          tstate_set_regs_ne _ (by decide), tstate_set_regs_eq]
      have hst9_r17 : st9.regs 17 = some (L.inAddrs ⟨0, by decide⟩ + 8 * (j + 1)) := by
        simp only [st9, st8, st7, TState.adv]
        rw [tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), tstate_set_regs_eq]
      rw [hSstep]
      by_cases hlt1 : j + 1 < p.N
      · rw [ite_eq_left hlt1, ite_eq_left hlt1]
        exact ⟨hst9_flt, rfl,
          (hst9_pres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr4,
          (hst9_pres 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr6,
          hst9_r7,
          (hst9_pres 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr8,
          (hst9_pres 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr9,
          hst9_r16, hst9_r17,
          (hst9_pres 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr18⟩
      · rw [ite_eq_right hlt1, ite_eq_right hlt1]
        have hpcj : (S j).pc = 20 := by rw [ite_eq_left (by omega)] at hpcPrev; exact hpcPrev
        have hst9_pc : st9.adv.pc = 56 := by
          have hA : st9.adv.pc = st4.pc + 6 := by
            simp only [st9, st8, st7, st6, st5, hadv_pc, hset_pc]
          have hB : st3.pc = (S j).pc + 3 := by
            simp only [st3, st2, st1, hadv_pc, hset_pc]
          have hC : st4.pc = st3.pc + 27 := hRemPc st3
          omega
        exact ⟨hst9_flt, hst9_pc,
          (hst9_pres 4 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr4,
          (hst9_pres 6 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr6,
          hst9_r7,
          (hst9_pres 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr8,
          (hst9_pres 9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr9,
          hst9_r16, hst9_r17,
          (hst9_pres 18 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hr18⟩
  -- Loop body segment for iteration `k < p.N`
  let W : ℕ → Loc → Prop := fun k l => ∃ j < 8, l = .heap 6 (8 * k + j)
  have hLoopStep : ∀ k < p.N,
      Σ' (seg : PtxSeg P 1 writeLocs (S k) (S (k + 1)) (W k)),
        ∀ j < 8, HasWrite seg.tr 6 (8 * k + j)
          (((resWord k >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) := fun k hk => by
    obtain ⟨hflt, hpc, hr4, hr6, hr7, hr8, hr9, hr16, hr17, hr18⟩ := hSInv k (le_of_lt hk)
    rw [ite_eq_left hk] at hpc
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
        (by decide) (by omega) (by rw [hA6Base]; omega) (by rw [hA6Base, hA6Sz]; simp only [outSizes]; omega)
      simpa [hA6Base, Nat.add_sub_cancel_left] using h
    have hRdA : SigabaNeo.Hardware.readU64LE aView (8 * k) = some (aWord k) := by
      have hlen : 8 * k + 8 ≤ aView.data.size := by change 8 * k + 8 ≤ aView.size; rw [hsz0]; omega
      unfold aWord SigabaNeo.Hardware.readU64LE; rw [dite_eq_left hlen]; rfl
    -- 20: ld.global.u64 19, [17+0]
    let t1 := ((S k).set 19 (aWord k).toNat).adv
    have g20 : PtxSeg P 1 writeLocs (S k) t1 (fun _ => False) :=
      PtxSeg.ldHeap 8 hflt (by rw [hCodeEq, hBody, hpc]; rfl)
        (by simp [hr17]; simpa using ofInt_add_nat_u64 (L.inAddrs ⟨0, by decide⟩ + 8 * k) 0 (by omega))
        hElSrc (fun j _ => hNoWrHeap 7 (by decide) _) (aWord k).toNat_lt
        (fun j hj => by
          have hb := (readU64LE_byte_bits hRdA j hj).2
          have hinit : P.init (.heap 7 (8 * k + j)) = .num (aView.data[8 * k + j]'(by change 8 * k + j < aView.size; rw [hsz0]; omega)).toNat := by
            simpa only [Fin.val_mk, Nat.add_zero] using hA7Init (8 * k + j) (by rw [hsz0]; omega)
          exact hinit.trans (congrArg Val.num hb))
    -- 21: mul.lo.s64 20, 19, 6
    let t2 := (t1.set 20 (u0Word k).toNat).adv
    have ht1_flt : t1.fault = false := hflt
    have ht1_pc : t1.pc = 21 := by simp only [t1, TState.adv, TState.set, hpc]
    have ht1_r19 : t1.regs 19 = some (aWord k).toNat := by simp only [t1, TState.adv, tstate_set_regs_eq]
    have ht1_r6 : t1.regs 6 = some pow2s.toNat := by simp only [t1, TState.adv]; rw [tstate_set_regs_ne _ (by decide), hr6]
    have g21 : PtxSeg P 1 writeLocs t1 t2 (fun _ => False) :=
      PtxSeg.alu ht1_flt (by rw [hCodeEq, hBody, ht1_pc]; rfl) rfl
        (by simp [tstate_val_reg, ht1_r19, ht1_r6]; rfl) rfl
        (by simpa [u0Word] using alu_mulLo_u64 (aWord k) pow2s)
    -- 22: mul.hi.u64 21, 19, 6
    let t3 := (t2.set 21 (u1Word k).toNat).adv
    have ht2_flt : t2.fault = false := ht1_flt
    have ht2_pc : t2.pc = 22 := by simp only [t2, TState.adv, TState.set, ht1_pc]
    have ht2_r19 : t2.regs 19 = some (aWord k).toNat := by simp only [t2, TState.adv]; rw [tstate_set_regs_ne _ (by decide), ht1_r19]
    have ht2_r6 : t2.regs 6 = some pow2s.toNat := by simp only [t2, TState.adv]; rw [tstate_set_regs_ne _ (by decide), ht1_r6]
    have ht2_r20 : t2.regs 20 = some (u0Word k).toNat := by simp only [t2, TState.adv, tstate_set_regs_eq]
    have g22 : PtxSeg P 1 writeLocs t2 t3 (fun _ => False) :=
      PtxSeg.alu ht2_flt (by rw [hCodeEq, hBody, ht2_pc]; rfl) rfl
        (by simp [tstate_val_reg, ht2_r19, ht2_r6]; rfl) rfl
        (by
          have h := alu_mulHi_u64 (aWord k) pow2s
          have hlt : (aWord k).toNat * pow2s.toNat / 2 ^ 64 < 2 ^ 64 :=
            Nat.div_lt_of_lt_mul (by have := (aWord k).toNat_lt; have := pow2s.toNat_lt; nlinarith)
          change (AluOp.mulHi 64 false).apply [(aWord k).toNat, pow2s.toNat] = (UInt64.ofNat ((aWord k).toNat * pow2s.toNat / 2 ^ 64)).toNat
          rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt hlt]; exact h)
    -- 23..49: PtxSeg.remU128Norm (27 instructions in ONE call!)
    let t4 := baseLiftRemRegs.endState (u1Word k) (u0Word k) sParam dParam vParam t3
    have ht3_flt : t3.fault = false := ht2_flt
    have ht3_pc : t3.pc = 23 := by simp only [t3, TState.adv, TState.set, ht2_pc]
    have ht3_r20 : t3.regs 20 = some (u0Word k).toNat := by simp only [t3, TState.adv]; rw [tstate_set_regs_ne _ (by decide), ht2_r20]
    have ht3_r21 : t3.regs 21 = some (u1Word k).toNat := by simp only [t3, TState.adv, tstate_set_regs_eq]
    have ht3_r8 : t3.regs 8 = some dParam.toNat := by
      simp only [t3, t2, t1, TState.adv]; rw [tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), hr8]
    have ht3_r9 : t3.regs 9 = some vParam.toNat := by
      simp only [t3, t2, t1, TState.adv]; rw [tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), hr9]
    have ht3_r18 : t3.regs 18 = some (sParam &&& 63).toNat := by
      simp only [t3, t2, t1, TState.adv]; rw [tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), tstate_set_regs_ne _ (by decide), hr18]
    have gRem : PtxSeg P 1 writeLocs t3 t4 (fun _ => False) :=
      PtxSeg.remU128Norm (pc0 := 23) baseLiftRemRegs baseLiftRemRegs_valid
        (fun j hj => by rw [hCodeEq, hBody]; exact baseLiftRemRegs_body j hj)
        ht3_flt ht3_pc ht3_r20 ht3_r21 ht3_r8 ht3_r9 ht3_r18
    have ht4_flt : t4.fault = false := by rw [RemPtxRegs.endState_fault]; exact ht3_flt
    have ht4_pc : t4.pc = 50 := by rw [RemPtxRegs.endState_pc, ht3_pc]
    have ht4_res : t4.regs 48 = some (resWord k).toNat :=
      RemPtxRegs.endState_out baseLiftRemRegs (u1Word k) (u0Word k) sParam dParam vParam t3
    have ht4_pres : ∀ r : Reg, r ∉ baseLiftRemRegs.written → t4.regs r = t3.regs r :=
      fun r hnot => RemPtxRegs.endState_reg_other _ _ _ _ _ _ t3 hnot
    -- 50: st.global.u64 [16+0], 48
    let t5 := t4.adv
    have h50code : (P.env default).code[t4.pc]? = some (none, .st .weak (.sp .global) 8 (.disp 16 64 0) [.reg 48]) := by
      rw [hCodeEq, hBody, ht4_pc]; rfl
    have h50addr : t4.val (P.env default) (.disp 16 64 0) = some (L.outAddrs ⟨0, by decide⟩ + 8 * k) := by
      simp [ht4_pres 16 (by decide), t3, t2, t1, hr16]
      simpa using ofInt_add_nat_u64 (L.outAddrs ⟨0, by decide⟩ + 8 * k) 0 (by omega)
    have h50val : t4.val (P.env default) (.reg 48) = some (resWord k).toNat := ht4_res
    let g50 : PtxSeg P 1 writeLocs t4 t5 (W k) :=
      PtxSeg.stHeap64 ht4_flt h50code h50addr h50val hElDst (by decide) (fun j hj => ⟨8 * k + j, by omega, rfl⟩)
    have hW50 : ∀ j < 8, HasWrite g50.tr 6 (8 * k + j)
        (((resWord k >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) := fun j hj => by
      simpa [g50, UInt64.ofNat_toNat] using PtxSeg.stHeap64_hasWrite (P := P) (numOut := 1) (writeLocs := writeLocs)
        (resWord k).toNat_lt ht4_flt h50code h50addr h50val hElDst (by decide) (fun j hj => ⟨8 * k + j, by omega, rfl⟩) j hj
    -- 51: add.s64 16, 16, 8
    let t6 := (t5.set 16 (L.outAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    have hOutHi0 : L.outAddrs 0 + 8 * p.N < 2 ^ 48 := hOutHi
    have hIn0Hi0 : L.inAddrs 0 + 8 * p.N < 2 ^ 48 := hIn0Hi
    have g51 : PtxSeg P 1 writeLocs t5 t6 (fun _ => False) :=
      PtxSeg.alu (by simp [t5, ht4_flt]) (by rw [hCodeEq, hBody, show t5.pc = 51 by simp [t5, ht4_pc]]; rfl) rfl
        (by simp [t5, ht4_pres 16 (by decide), t3, t2, t1, hr16]; try rfl) rfl
        (by rw [alu_add_nat_lt (by omega)]; change L.outAddrs 0 + 8 * k + 8 = L.outAddrs 0 + 8 * (k + 1); omega)
    -- 52: add.s64 17, 17, 8
    let t7 := (t6.set 17 (L.inAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    have g52 : PtxSeg P 1 writeLocs t6 t7 (fun _ => False) :=
      PtxSeg.alu (by simp [t6, t5, ht4_flt]) (by rw [hCodeEq, hBody, show t6.pc = 52 by simp [t6, t5, ht4_pc]]; rfl) rfl
        (by simp [t6, t5, ht4_pres 17 (by decide), t3, t2, t1, hr17]; try rfl) rfl
        (by rw [alu_add_nat_lt (by omega)]; change L.inAddrs 0 + 8 * k + 8 = L.inAddrs 0 + 8 * (k + 1); omega)
    -- 53: add.s64 7, 7, 1
    let t8 := (t7.set 7 (k + 1)).adv
    have g53 : PtxSeg P 1 writeLocs t7 t8 (fun _ => False) :=
      PtxSeg.alu (by simp [t7, t6, t5, ht4_flt]) (by rw [hCodeEq, hBody, show t7.pc = 53 by simp [t7, t6, t5, ht4_pc]]; rfl) rfl
        (by simp [t7, t6, t5, ht4_pres 7 (by decide), t3, t2, t1, hr7]) rfl
        (alu_add_nat_lt (by omega))
    -- 54: setp.lt.u64 49, 7, 4
    let t9 := (t8.set 49 (if k + 1 < p.N then 1 else 0)).adv
    have hLtRes : AluOp.apply (.setp .lt 64 false) [k + 1, p.N] = if k + 1 < p.N then 1 else 0 := by
      have h := alu_setp_lt_u64 (UInt64.ofNat (k + 1)) (UInt64.ofNat p.N)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hNTo] at h; exact h
    have g54 : PtxSeg P 1 writeLocs t8 t9 (fun _ => False) :=
      PtxSeg.alu (by simp [t8, t7, t6, t5, ht4_flt]) (by rw [hCodeEq, hBody, show t8.pc = 54 by simp [t8, t7, t6, t5, ht4_pc]]; rfl) rfl
        (by simp [t8, t7, t6, t5, ht4_pres 4 (by decide), t3, t2, t1, hr4]) rfl hLtRes
    -- 55: @49 bra 20
    have g55 : PtxSeg P 1 writeLocs t9 (S (k + 1)) (fun _ => False) := by
      change PtxSeg P 1 writeLocs t9 (if k + 1 < p.N then { t9 with pc := 20 } else t9.adv) (fun _ => False)
      by_cases hlt1 : k + 1 < p.N
      · rw [ite_eq_left hlt1]
        exact PtxSeg.braTaken (by simp [t9, t8, t7, t6, t5, ht4_flt])
          (by rw [hCodeEq, hBody, show t9.pc = 55 by simp [t9, t8, t7, t6, t5, ht4_pc]]; rfl)
          (by simpa [hlt1] using guard_eval_pred (P.env default) t9 49 (k + 1 < p.N) (by simp [t9]))
      · rw [ite_eq_right hlt1]
        exact PtxSeg.braFall (by simp [t9, t8, t7, t6, t5, ht4_flt])
          (by rw [hCodeEq, hBody, show t9.pc = 55 by simp [t9, t8, t7, t6, t5, ht4_pc]]; rfl)
          (by simpa [hlt1] using guard_eval_pred (P.env default) t9 49 (k + 1 < p.N) (by simp [t9]))
    let head := g20.thenNoWr g21 |>.thenNoWr g22 |>.thenNoWr gRem
    let tail := g51.thenNoWr g52 |>.thenNoWr g53 |>.thenNoWr g54 |>.thenNoWr g55
    let body := ((head.trans g50 (fun _ h => h.elim)).trans tail (fun _ _ h => h.elim)).weakenWritten
      (fun _ h => h.elim (fun h1 => h1.elim False.elim id) False.elim)
    exact ⟨body, fun j hj => HasWrite.append_left (HasWrite.append_right (hW50 j hj))⟩
  -- Stitch full loop `0 .. p.N`
  have hWDisj : ∀ k₁ k₂, k₁ < p.N → k₂ < p.N → k₁ ≠ k₂ → ∀ l, W k₁ l → ¬ W k₂ l := by
    intro k₁ k₂ _ _ hne l ⟨j₁, hj₁, h1⟩ ⟨j₂, hj₂, h2⟩
    rw [h2] at h1; injection h1 with _ hoff; omega
  let segLoop := PtxSeg.loop S W (fun k hk => (hLoopStep k hk).1) hWDisj p.N (le_refl _)
  -- Final exit step at pc = 56
  obtain ⟨hfltEnd, hpcEnd, _, _, _, _, _, _, _, _⟩ := hSInv p.N (le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl p.N)] at hpcEnd
  have segExit : PtxSeg P 1 writeLocs (S p.N) { S p.N with pc := (P.env default).code.length } (fun _ => False) :=
    PtxSeg.exit hfltEnd (by rw [hCodeEq, hBody, hpcEnd]; rfl)
  let segAll := (segPrologue.trans segLoop (fun _ h => h.elim)).trans segExit (fun _ _ h => h.elim)
  -- Convert `segAll` into `SingleThreadPtxSpec` and conclude via `to_exec_bundle`
  have hOutBaSz : outBa.size = 8 * p.N := rawBaseLiftOut_size p.N pow2s sParam dParam vParam aView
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
          simp only [outBa, rawBaseLiftOut, ofWords, Array.getElem_ofFn, aWord, k, b]
        have hwLoop := PtxSeg.loop_hasWrite S W (fun k hk => (hLoopStep k hk).1) hWDisj
          (le_refl p.N) hk ((hLoopStep k hk).2 b hb)
        rw [hoffEq, hByteEq] at hwLoop
        exact HasWrite.append_left (HasWrite.append_right hwLoop))
      (prog_init_ok prog.decoded ℓ)
      (prog_space_ok prog.decoded ℓ)
  exact ⟨hAdm, spec.to_exec_bundle⟩

set_option maxRecDepth 4096 in
theorem rnsBaseLift_ptx_terminates (p : RnsConvParam) (hfits : rnsBaseLiftFits p)
    (inViews : Fin 1 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 8 * p.N) :
    ptxSemantics.Terminates rnsBaseLift_prog (some singleThreadPtxConfig)
      [UInt64.ofNat p.N, (modNormParams p.qDst).pow2s, (modNormParams p.qDst).s,
       (modNormParams p.qDst).d, (modNormParams p.qDst).v] 1 1
      inViews (fun _ => 8) ByteArray.empty (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0
      (fun _ => rawBaseLiftOut p.N (modNormParams p.qDst).pow2s (modNormParams p.qDst).s
        (modNormParams p.qDst).d (modNormParams p.qDst).v (inViews ⟨0, by decide⟩)) := by
  obtain ⟨prog, hDec, hExt, hDirs, hPeers, hParams, hLen, hSimple, hOnlyP, hPNames,
    hLoc0, hLoc0B, hLoc1, hLoc1B, hLoc2, hLoc2B, hBody⟩ := rnsBaseLift_ptx_decode
  rw [rnsBaseLift_ptx_decoded] at hDec
  cases Option.some.inj hDec
  exact rnsBaseLift_exec p hfits inViews hsz0 hExt hDirs hPeers hParams hLen hSimple
    hOnlyP hPNames hLoc0 hLoc0B hLoc1 hLoc1B hLoc2 hLoc2B hBody

end SigabaNeo.Lattices.GPU
