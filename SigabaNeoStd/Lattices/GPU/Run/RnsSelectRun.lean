import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.Lattices.GPU.Decode.RnsSelect
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

namespace SigabaNeo.Lattices.GPU

open PtxSym SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! ## 1. Decoded Lachesis kernel properties for `bgv_rns_select` -/

private theorem rnsSelect_ptx_decode :
    ∃ p : PtxProgram, decodePtx rnsSelectArt = some p ∧
      p.decoded.ext = none ∧
      p.decoded.dirs = [] ∧
      p.decoded.peers = false ∧
      (p.decoded.params.length = 6 ∧ ∀ v ∈ p.decoded.params, v.size = 8) ∧
      p.decoded.body.length = 29 ∧
      bodyIsSimple p.decoded.body = true ∧
      (∀ v ∈ p.decoded.V.vars, v.space = .param) ∧
      (p.decoded.params.map (·.name) = [
        "bgv_rns_select_param_0", "bgv_rns_select_param_1", "bgv_rns_select_param_2",
        "bgv_rns_select_param_3", "bgv_rns_select_param_4", "bgv_rns_select_param_5"]) ∧
      (p.decoded.V.locate 0 0 .param 8 262144 = some (.byte "bgv_rns_select_param_0" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (262144 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_select_param_0" none j)) ∧
      (p.decoded.V.locate 0 0 .param 8 524288 = some (.byte "bgv_rns_select_param_1" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (524288 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_select_param_1" none j)) ∧
      (p.decoded.V.locate 0 0 .param 8 786432 = some (.byte "bgv_rns_select_param_2" none 0)) ∧
      ((List.range 8).mapM (fun j => p.decoded.V.locate 0 0 .param 1 (786432 + j)) =
        some ((List.range 8).map fun j => .byte "bgv_rns_select_param_2" none j)) ∧
      p.decoded.body = [
        (none, .ld .weak (.sp .param) 8 [0] (.imm 262144)),
        (none, .ld .weak (.sp .param) 8 [1] (.imm 524288)),
        (none, .ld .weak (.sp .param) 8 [2] (.imm 786432)),
        (none, .alu .mov 3 [.reg 0]),
        (none, .ld .weak (.sp .global) 8 [4] (.disp 3 64 0)),
        (none, .alu (.setp .eq 64 true) 5 [.reg 4, .imm 0]),
        (some (5, true), .bra 27),
        (none, .alu .mov 6 [.reg 1]),
        (none, .ld .weak (.sp .global) 8 [7] (.disp 6 64 0)),
        (none, .alu .mov 8 [.imm 0]),
        (none, .alu .mov 9 [.reg 2]),
        (none, .ld .weak (.sp .global) 8 [10] (.disp 9 64 0)),
        (none, .alu .mov 11 [.reg 7]),
        (none, .ld .weak (.sp .global) 1 [12] (.disp 11 64 0)),
        (none, .ld .weak (.sp .global) 8 [13] (.disp 6 64 32)),
        (none, .ld .weak (.sp .global) 8 [14] (.disp 6 64 16)),
        (none, .alu (.setp .eq 16 true) 15 [.reg 12, .imm 0]),
        (none, .alu .selp 16 [.reg 13, .reg 14, .reg 15]),
        (none, .alu .mov 17 [.reg 16]),
        (none, .alu .mov 18 [.reg 10]),
        (none, .ld .weak (.sp .global) 8 [19] (.disp 17 64 0)),
        (none, .st .weak (.sp .global) 8 (.disp 18 64 0) [.reg 19]),
        (none, .alu (.add 64) 17 [.reg 17, .imm 8]),
        (none, .alu (.add 64) 18 [.reg 18, .imm 8]),
        (none, .alu (.add 64) 8 [.reg 8, .imm 1]),
        (none, .alu (.setp .lt 64 false) 20 [.reg 8, .reg 4]),
        (some (20, true), .bra 20),
        (none, .exit),
        (none, .exit)
      ] := by
  refine ⟨rnsSelect_prog, rnsSelect_ptx_decoded, rfl, rfl, rfl, ⟨rfl, by decide⟩, rfl, by decide, ?_, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, rfl⟩
  intro v hv
  simp [rnsSelect_prog, rnsSelect_kernel, abiV1Vars, abiV1Param] at hv
  rcases hv with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-! ## 2. Complete `ptxSemantics.Terminates` proof for `bgv_rns_select` -/

private theorem rnsSelect_exec (p : RnsLimbParam) (hfits : rnsLimbFits p)
    (inViews : Fin 3 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 1)
    (hsz1 : (inViews ⟨1, by decide⟩).size = 8 * p.N)
    (hsz2 : (inViews ⟨2, by decide⟩).size = 8 * p.N)
    {prog : PtxProgram}
    (hExt : prog.decoded.ext = none)
    (hDirs : prog.decoded.dirs = [])
    (hPeers : prog.decoded.peers = false)
    (hParams : prog.decoded.params.length = 6 ∧ ∀ v ∈ prog.decoded.params, v.size = 8)
    (_hLen : prog.decoded.body.length = 29)
    (hSimple : bodyIsSimple prog.decoded.body = true)
    (hOnlyP : ∀ v ∈ prog.decoded.V.vars, v.space = .param)
    (hPNames : prog.decoded.params.map (·.name) = [
      "bgv_rns_select_param_0", "bgv_rns_select_param_1", "bgv_rns_select_param_2",
      "bgv_rns_select_param_3", "bgv_rns_select_param_4", "bgv_rns_select_param_5"])
    (hLoc0 : prog.decoded.V.locate 0 0 .param 8 262144 = some (.byte "bgv_rns_select_param_0" none 0))
    (hLoc0B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (262144 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_select_param_0" none j))
    (hLoc1 : prog.decoded.V.locate 0 0 .param 8 524288 = some (.byte "bgv_rns_select_param_1" none 0))
    (hLoc1B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (524288 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_select_param_1" none j))
    (hLoc2 : prog.decoded.V.locate 0 0 .param 8 786432 = some (.byte "bgv_rns_select_param_2" none 0))
    (hLoc2B : (List.range 8).mapM (fun j => prog.decoded.V.locate 0 0 .param 1 (786432 + j)) =
      some ((List.range 8).map fun j => .byte "bgv_rns_select_param_2" none j))
    (hBody : prog.decoded.body = [
      (none, .ld .weak (.sp .param) 8 [0] (.imm 262144)),
      (none, .ld .weak (.sp .param) 8 [1] (.imm 524288)),
      (none, .ld .weak (.sp .param) 8 [2] (.imm 786432)),
      (none, .alu .mov 3 [.reg 0]),
      (none, .ld .weak (.sp .global) 8 [4] (.disp 3 64 0)),
      (none, .alu (.setp .eq 64 true) 5 [.reg 4, .imm 0]),
      (some (5, true), .bra 27),
      (none, .alu .mov 6 [.reg 1]),
      (none, .ld .weak (.sp .global) 8 [7] (.disp 6 64 0)),
      (none, .alu .mov 8 [.imm 0]),
      (none, .alu .mov 9 [.reg 2]),
      (none, .ld .weak (.sp .global) 8 [10] (.disp 9 64 0)),
      (none, .alu .mov 11 [.reg 7]),
      (none, .ld .weak (.sp .global) 1 [12] (.disp 11 64 0)),
      (none, .ld .weak (.sp .global) 8 [13] (.disp 6 64 32)),
      (none, .ld .weak (.sp .global) 8 [14] (.disp 6 64 16)),
      (none, .alu (.setp .eq 16 true) 15 [.reg 12, .imm 0]),
      (none, .alu .selp 16 [.reg 13, .reg 14, .reg 15]),
      (none, .alu .mov 17 [.reg 16]),
      (none, .alu .mov 18 [.reg 10]),
      (none, .ld .weak (.sp .global) 8 [19] (.disp 17 64 0)),
      (none, .st .weak (.sp .global) 8 (.disp 18 64 0) [.reg 19]),
      (none, .alu (.add 64) 17 [.reg 17, .imm 8]),
      (none, .alu (.add 64) 18 [.reg 18, .imm 8]),
      (none, .alu (.add 64) 8 [.reg 8, .imm 1]),
      (none, .alu (.setp .lt 64 false) 20 [.reg 8, .reg 4]),
      (some (20, true), .bra 20),
      (none, .exit),
      (none, .exit)
    ]) :
    let flByte := (inViews ⟨0, by decide⟩).data[0]'(by change 0 < (inViews ⟨0, by decide⟩).size; omega)
    let outView := if flByte == 0 then inViews ⟨2, by decide⟩ else inViews ⟨1, by decide⟩
    ptxSemantics.Terminates prog (some singleThreadPtxConfig) [UInt64.ofNat p.N] 3 1
      inViews (fun _ => 8) ByteArray.empty
      (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0 (fun _ => outView) := by
  rcases hfits with ⟨hN1, hNle, hq3, h2q, hw64⟩
  intro flByte outView
  refine ⟨singleThreadPtxConfig, rfl, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro L hL initScratch initOut
  set params : List UInt64 := [UInt64.ofNat p.N]
  set inAligns : Fin 3 → ℕ := fun _ => 8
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
  obtain ⟨A8, hA8, hA8Base, hA8Sz, hA8Init⟩ :=
    abiLaunch_alloc_in (d := prog.decoded) params inViews ByteArray.empty outSizes inAligns outAligns 0 L hL initScratch initOut ⟨1, by decide⟩
  obtain ⟨A9, hA9, hA9Base, hA9Sz, hA9Init⟩ :=
    abiLaunch_alloc_in (d := prog.decoded) params inViews ByteArray.empty outSizes inAligns outAligns 0 L hL initScratch initOut ⟨2, by decide⟩
  -- Parameter initial values
  obtain ⟨hInitP0, hInitP1, hInitP2, _, _⟩ :=
    prog_init_params_six (d := prog.decoded) (ℓ := ℓ) hPNames rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  -- Address bounds & alignments
  have hParamsLt : L.paramsAddr < 2 ^ 64 := by have := hL.params_bounds.2.1; omega
  have hInDescHi : L.inViewsDescAddr + 48 < 2 ^ 48 := hL.inDesc_bounds.2.1
  have hInDescLt : L.inViewsDescAddr < 2 ^ 64 := by omega
  have hOutDescLt : L.outViewsDescAddr < 2 ^ 64 := by have := hL.outDesc_bounds.2.1; omega
  have hIn0Lt : L.inAddrs ⟨0, by decide⟩ < 2 ^ 64 := by have := (hL.in_bounds ⟨0, by decide⟩).2.1; omega
  have hIn1Hi : L.inAddrs ⟨1, by decide⟩ + 8 * p.N < 2 ^ 48 := by have := (hL.in_bounds ⟨1, by decide⟩).2.1; rw [hsz1] at this; exact this
  have hIn2Hi : L.inAddrs ⟨2, by decide⟩ + 8 * p.N < 2 ^ 48 := by have := (hL.in_bounds ⟨2, by decide⟩).2.1; rw [hsz2] at this; exact this
  have hOutHi : L.outAddrs ⟨0, by decide⟩ + 8 * p.N < 2 ^ 48 := (hL.out_bounds ⟨0, by decide⟩).2.1
  have hParamsAl : L.paramsAddr % 8 = 0 := hL.params_bounds.2.2
  have hInDescAl : L.inViewsDescAddr % 8 = 0 := hL.inDesc_bounds.2.2
  have hOutDescAl : L.outViewsDescAddr % 8 = 0 := hL.outDesc_bounds.2.2
  have hIn1Al : L.inAddrs ⟨1, by decide⟩ % 8 = 0 := (hL.in_bounds ⟨1, by decide⟩).2.2
  have hIn2Al : L.inAddrs ⟨2, by decide⟩ % 8 = 0 := (hL.in_bounds ⟨2, by decide⟩).2.2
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
      some [(List.range 8).map fun j => .byte "bgv_rns_select_param_0" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc0, hLoc0B]
  have hElP1 : (P.env default).elems (.sp .param) 8 1 524288 =
      some [(List.range 8).map fun j => .byte "bgv_rns_select_param_1" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc1, hLoc1B]
  have hElP2 : (P.env default).elems (.sp .param) 8 1 786432 =
      some [(List.range 8).map fun j => .byte "bgv_rns_select_param_2" none j] := by
    rw [hEnvEq, env_elems_param_eq hExt]; dsimp only; rw [hLoc2, hLoc2B]
  -- Prologue: steps 0 .. 19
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
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl
      (by simp [s3, s2, s1, s0]; rfl) rfl rfl
  let s4 := (s3.set 3 L.paramsAddr).adv
  have hElA0 : (P.env default).elems (.sp .global) 8 1 L.paramsAddr =
      some [(List.range 8).map fun j => .heap 0 (0 + j)] := by
    rw [hEnvEq]
    simpa [hA0Base] using env_elems_global_alloc hOnlyP hExt hAdm hA0 (width := 8) (addr := L.paramsAddr)
      (by decide) hParamsAl (by omega) (by rw [hA0Base, hA0Sz]; simp [params])
  have seg4 : PtxSeg P 1 writeLocs s4 (s4.set 4 p.N).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s4]; simpa using ofInt_add_nat_u64 L.paramsAddr 0 (by omega))
      hElA0 (fun j _ => hNoWrHeap 0 (by decide) _) hNLt
      (fun j hj => by simpa [params, hNTo] using hA0Init 0 (by simp [params]) j hj)
  let s5 := (s4.set 4 p.N).adv
  have hEq0 : AluOp.apply (.setp .eq 64 true) [p.N, 0] = 0 := by
    have := alu_setp_eq_u64 (UInt64.ofNat p.N) 0
    rw [hNTo] at this; simpa [show p.N ≠ 0 by omega] using this
  have seg5 : PtxSeg P 1 writeLocs s5 (s5.set 5 0).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s5]) rfl hEq0
  let s6 := (s5.set 5 0).adv
  have seg6 : PtxSeg P 1 writeLocs s6 s6.adv (fun _ => False) :=
    PtxSeg.braFall rfl (by rw [hCodeEq, hBody]; rfl) (by simp [Guard.eval, TState.val, s6])
  let s7 := s6.adv
  have seg7 : PtxSeg P 1 writeLocs s7 (s7.set 6 L.inViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s7, s6, s5, s4, s3, s2]; rfl) rfl rfl
  let s8 := (s7.set 6 L.inViewsDescAddr).adv
  have hElInD : ∀ i : Fin 3, (P.env default).elems (.sp .global) 8 1 (L.inViewsDescAddr + 16 * i.val) =
      some [(List.range 8).map fun j => .heap 1 (16 * i.val + j)] := fun i => by
    rw [hEnvEq]
    have h := env_elems_global_alloc hOnlyP hExt hAdm hA1 (width := 8) (addr := L.inViewsDescAddr + 16 * i.val)
      (by decide) (by omega) (by omega) (by rw [hA1Base, hA1Sz]; omega)
    simpa [hA1Base, Nat.add_sub_cancel_left] using h
  have seg8 : PtxSeg P 1 writeLocs s8 (s8.set 7 (L.inAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s8]; simpa using ofInt_add_nat_u64 L.inViewsDescAddr 0 (by omega))
      (by simpa only [Nat.mul_zero, Nat.add_zero] using hElInD ⟨0, by decide⟩) (fun j _ => hNoWrHeap 1 (by decide) _) hIn0Lt
      (fun j hj => by simpa using hA1Init ⟨0, by decide⟩ j hj)
  let s9 := (s8.set 7 (L.inAddrs ⟨0, by decide⟩)).adv
  have seg9 : PtxSeg P 1 writeLocs s9 (s9.set 8 0).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s9]; rfl) rfl rfl
  let s10 := (s9.set 8 0).adv
  have seg10 : PtxSeg P 1 writeLocs s10 (s10.set 9 L.outViewsDescAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s10, s9, s8, s7, s6, s5, s4, s3]; rfl) rfl rfl
  let s11 := (s10.set 9 L.outViewsDescAddr).adv
  have hElOutD : (P.env default).elems (.sp .global) 8 1 L.outViewsDescAddr =
      some [(List.range 8).map fun j => .heap 2 (0 + j)] := by
    rw [hEnvEq]
    simpa [hA2Base] using env_elems_global_alloc hOnlyP hExt hAdm hA2 (width := 8) (addr := L.outViewsDescAddr)
      (by decide) hOutDescAl (by omega) (by rw [hA2Base, hA2Sz]; omega)
  have seg11 : PtxSeg P 1 writeLocs s11 (s11.set 10 (L.outAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s11]; simpa using ofInt_add_nat_u64 L.outViewsDescAddr 0 (by omega))
      hElOutD (fun j _ => hNoWrHeap 2 (by decide) _) (by omega)
      (fun j hj => by simpa using hA2Init ⟨0, by decide⟩ j hj)
  let s12 := (s11.set 10 (L.outAddrs ⟨0, by decide⟩)).adv
  have seg12 : PtxSeg P 1 writeLocs s12 (s12.set 11 (L.inAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s12, s11, s10, s9]; rfl) rfl rfl
  let s13 := (s12.set 11 (L.inAddrs ⟨0, by decide⟩)).adv
  have hElIn0 : (P.env default).elems (.sp .global) 1 1 (L.inAddrs ⟨0, by decide⟩) =
      some [(List.range 1).map fun j => .heap 7 (0 + j)] := by
    rw [hEnvEq]
    simpa [hA7Base] using env_elems_global_alloc hOnlyP hExt hAdm hA7 (width := 1) (addr := L.inAddrs ⟨0, by decide⟩)
      (by decide) (Nat.mod_one _) (by omega) (by rw [hA7Base, hA7Sz, hsz0])
  have seg13 : PtxSeg P 1 writeLocs s13 (s13.set 12 flByte.toNat).adv (fun _ => False) :=
    PtxSeg.ldHeap8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s13]; simpa using ofInt_add_nat_u64 (L.inAddrs ⟨0, by decide⟩) 0 (by omega))
      hElIn0 (hNoWrHeap 7 (by decide) _) (hA7Init 0 (by rw [hsz0]; decide))
  let s14 := (s13.set 12 flByte.toNat).adv
  have seg14 : PtxSeg P 1 writeLocs s14 (s14.set 13 (L.inAddrs ⟨2, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s14, s13, s12, s11, s10, s9, s8]; exact ofInt_add_nat_u64 L.inViewsDescAddr 32 (by omega))
      (by simpa only [show (16 : ℕ) * 2 = 32 from rfl] using hElInD ⟨2, by decide⟩) (fun j _ => hNoWrHeap 1 (by decide) _) (by omega)
      (fun j hj => by simpa using hA1Init ⟨2, by decide⟩ j hj)
  let s15 := (s14.set 13 (L.inAddrs ⟨2, by decide⟩)).adv
  have seg15 : PtxSeg P 1 writeLocs s15 (s15.set 14 (L.inAddrs ⟨1, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.ldHeap 8 rfl (by rw [hCodeEq, hBody]; rfl)
      (by simp [s15, s14, s13, s12, s11, s10, s9, s8]; exact ofInt_add_nat_u64 L.inViewsDescAddr 16 (by omega))
      (by simpa only [Nat.mul_one] using hElInD ⟨1, by decide⟩) (fun j _ => hNoWrHeap 1 (by decide) _) (by omega)
      (fun j hj => by simpa using hA1Init ⟨1, by decide⟩ j hj)
  let s16 := (s15.set 14 (L.inAddrs ⟨1, by decide⟩)).adv
  have seg16 : PtxSeg P 1 writeLocs s16 (s16.set 15 (if flByte.toNat = 0 then 1 else 0)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl
      (by simp [s16, s15, s14]) rfl (alu_setp_eq_s16_byte flByte)
  let s17 := (s16.set 15 (if flByte.toNat = 0 then 1 else 0)).adv
  set srcAddr := if flByte.toNat = 0 then L.inAddrs ⟨2, by decide⟩ else L.inAddrs ⟨1, by decide⟩
  have seg17 : PtxSeg P 1 writeLocs s17 (s17.set 16 srcAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl
      (by simp [s17, s16, s15]) rfl (alu_selp_prop _ _ (flByte.toNat = 0))
  let s18 := (s17.set 16 srcAddr).adv
  have seg18 : PtxSeg P 1 writeLocs s18 (s18.set 17 srcAddr).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl (by simp [s18]; rfl) rfl rfl
  let s19 := (s18.set 17 srcAddr).adv
  have seg19 : PtxSeg P 1 writeLocs s19 (s19.set 18 (L.outAddrs ⟨0, by decide⟩)).adv (fun _ => False) :=
    PtxSeg.alu rfl (by rw [hCodeEq, hBody]; rfl) rfl
      (by simp [s19, s18, s17, s16, s15, s14, s13, s12]; rfl) rfl rfl
  let s20 := (s19.set 18 (L.outAddrs ⟨0, by decide⟩)).adv
  have segPrologue : PtxSeg P 1 writeLocs s0 s20 (fun _ => False) :=
    seg0.thenNoWr seg1 |>.thenNoWr seg2 |>.thenNoWr seg3 |>.thenNoWr seg4
      |>.thenNoWr seg5 |>.thenNoWr seg6 |>.thenNoWr seg7 |>.thenNoWr seg8
      |>.thenNoWr seg9 |>.thenNoWr seg10 |>.thenNoWr seg11 |>.thenNoWr seg12
      |>.thenNoWr seg13 |>.thenNoWr seg14 |>.thenNoWr seg15 |>.thenNoWr seg16
      |>.thenNoWr seg17 |>.thenNoWr seg18 |>.thenNoWr seg19
  -- Selected source buffer metadata
  have hFlIff : (flByte == 0) = true ↔ flByte.toNat = 0 := by
    rw [beq_iff_eq]; exact ⟨fun h => by rw [h]; rfl, fun h => UInt8.toNat_inj.mp h⟩
  have hOutViewSz : outView.size = 8 * p.N := by
    dsimp only [outView]; split_ifs <;> assumption
  have hSrcHi : srcAddr + 8 * p.N < 2 ^ 48 := by
    dsimp only [srcAddr]; split_ifs <;> assumption
  have hSrcAl : srcAddr % 8 = 0 := by
    dsimp only [srcAddr]; split_ifs <;> assumption
  let srcAllocIdx : ℕ := if flByte.toNat = 0 then 9 else 8
  have hSrcNe6 : srcAllocIdx ≠ 6 := by dsimp only [srcAllocIdx]; split_ifs <;> decide
  have hSrcAlloc : ∃ A, ℓ.allocs[srcAllocIdx]? = some A ∧ A.base = srcAddr ∧ A.size = 8 * p.N ∧
      ∀ off (hoff : off < 8 * p.N),
        P.init (.heap srcAllocIdx off) = .num (outView.data[off]'(by change off < outView.size; omega)).toNat := by
    by_cases h0 : flByte.toNat = 0
    · have hbeq : (flByte == 0) = true := hFlIff.mpr h0
      refine ⟨A9, by simp only [srcAllocIdx, h0, ↓reduceIte]; exact hA9, by simp [srcAddr, h0, hA9Base],
        by rw [hA9Sz, hsz2], fun off hoff => ?_⟩
      have := hA9Init off (by rw [hsz2]; exact hoff)
      simpa [srcAllocIdx, outView, h0, hbeq] using this
    · have hbeq : (flByte == 0) = false := by
        cases hc : (flByte == 0)
        · rfl
        · exact absurd (hFlIff.mp hc) h0
      refine ⟨A8, by simp only [srcAllocIdx, h0, ↓reduceIte]; exact hA8, by simp [srcAddr, h0, hA8Base],
        by rw [hA8Sz, hsz1], fun off hoff => ?_⟩
      have := hA8Init off (by rw [hsz1]; exact hoff)
      simpa [srcAllocIdx, outView, h0, hbeq] using this
  obtain ⟨ASrc, hASrc, hASrcBase, hASrcSz, hASrcInit⟩ := hSrcAlloc
  -- Loop state sequence `S : ℕ → TState Reg` (defined recursively so zero `funext` is needed!)
  let wordAt (k : ℕ) : UInt64 := (readU64LE outView (8 * k)).getD 0
  let stepState (k : ℕ) (sk : TState Reg) : TState Reg :=
    let t1 := (sk.set 19 (wordAt k).toNat).adv
    let t2 := t1.adv
    let t3 := (t2.set 17 (srcAddr + 8 * (k + 1))).adv
    let t4 := (t3.set 18 (L.outAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    let t5 := (t4.set 8 (k + 1)).adv
    let t6 := (t5.set 20 (if k + 1 < p.N then 1 else 0)).adv
    if k + 1 < p.N then { t6 with pc := 20 } else t6.adv
  let S : ℕ → TState Reg := Nat.rec s20 stepState
  have hSInv : ∀ k ≤ p.N,
      (S k).fault = false ∧
      (S k).pc = (if k < p.N then 20 else 27) ∧
      (S k).regs 4 = some p.N ∧
      (S k).regs 8 = some k ∧
      (S k).regs 17 = some (srcAddr + 8 * k) ∧
      (S k).regs 18 = some (L.outAddrs ⟨0, by decide⟩ + 8 * k) := by
    intro k hk
    induction k with
    | zero =>
      refine ⟨rfl, by simp [S, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5, s4, s3, s2, s1, s0, hs0_pc, show 0 < p.N by omega],
        by simp [S, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10, s9, s8, s7, s6, s5],
        by simp [S, s20, s19, s18, s17, s16, s15, s14, s13, s12, s11, s10],
        by simp [S, s20, s19],
        by simp [S, s20]⟩
    | succ k ih =>
      obtain ⟨hflt, hpc, hr4, hr8, hr17, hr18⟩ := ih (Nat.le_of_succ_le hk)
      rw [ite_eq_left (by omega : k < p.N)] at hpc
      have hStep : S (k + 1) = stepState k (S k) := rfl
      rw [hStep]
      by_cases hlt1 : k + 1 < p.N
      · refine ⟨by simp [stepState, hlt1, hflt], by simp [stepState, hlt1],
          by simp [stepState, hlt1, hr4], by simp [stepState, hlt1],
          by simp [stepState, hlt1], by simp [stepState, hlt1]⟩
      · refine ⟨by simp [stepState, hlt1, hflt], by simp [stepState, hlt1, hpc],
          by simp [stepState, hlt1, hr4], by simp [stepState, hlt1],
          by simp [stepState, hlt1], by simp [stepState, hlt1]⟩
  -- Loop body segment for iteration `k < p.N`
  let W (k : ℕ) (l : Loc) : Prop := ∃ j < 8, l = .heap 6 (8 * k + j)
  have hLoopStep : ∀ k, k < p.N →
      { seg : PtxSeg P 1 writeLocs (S k) (S (k + 1)) (W k) //
        ∀ j < 8, HasWrite seg.tr 6 (8 * k + j)
          (((wordAt k >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) } := fun k hk => by
    obtain ⟨hflt, hpc, hr4, hr8, hr17, hr18⟩ := hSInv k (Nat.le_of_lt hk)
    rw [ite_eq_left hk] at hpc
    have hRdWord : readU64LE outView (8 * k) = some (wordAt k) := by
      unfold wordAt readU64LE
      have hle : 8 * k + 8 ≤ outView.data.size := by change 8 * k + 8 ≤ outView.size; omega
      rw [dite_eq_left hle]; rfl
    have hElSrc : (P.env default).elems (.sp .global) 8 1 (srcAddr + 8 * k) =
        some [(List.range 8).map fun j => .heap srcAllocIdx (8 * k + j)] := by
      rw [hEnvEq]
      have h := env_elems_global_alloc hOnlyP hExt hAdm hASrc (width := 8) (addr := srcAddr + 8 * k)
        (by decide) (by omega) (by rw [hASrcBase]; omega) (by rw [hASrcBase, hASrcSz]; omega)
      simpa [hASrcBase, Nat.add_sub_cancel_left] using h
    have hElDst : (P.env default).elems (.sp .global) 8 1 (L.outAddrs ⟨0, by decide⟩ + 8 * k) =
        some [(List.range 8).map fun j => .heap 6 (8 * k + j)] := by
      rw [hEnvEq]
      have h := env_elems_global_alloc hOnlyP hExt hAdm hA6 (width := 8) (addr := L.outAddrs ⟨0, by decide⟩ + 8 * k)
        (by decide) (by omega) (by rw [hA6Base]; omega) (by rw [hA6Base, hA6Sz]; simp [outSizes]; omega)
      simpa [hA6Base, Nat.add_sub_cancel_left] using h
    -- Step 20: ld.global.u64 19, [17+0]
    let t1 := ((S k).set 19 (wordAt k).toNat).adv
    have g20 : PtxSeg P 1 writeLocs (S k) t1 (fun _ => False) :=
      PtxSeg.ldHeap 8 hflt (by rw [hCodeEq, hBody, hpc]; rfl)
        (by simp [hr17]; simpa using ofInt_add_nat_u64 (srcAddr + 8 * k) 0 (by omega))
        hElSrc (fun j _ => hNoWrHeap srcAllocIdx hSrcNe6 _) (wordAt k).toNat_lt
        (fun j hj => by
          have hb := (readU64LE_byte_bits hRdWord j hj).2
          rw [hASrcInit (8 * k + j) (by omega), hb])
    -- Step 21: st.global.u64 [18+0], 19
    let t2 := t1.adv
    have hOutHi0 : L.outAddrs 0 + 8 * p.N < 2 ^ 48 := hOutHi
    have h21flt : t1.fault = false := by simp [t1, hflt]
    have h21code : (P.env default).code[t1.pc]? = some (none, .st .weak (.sp .global) 8 (.disp 18 64 0) [.reg 19]) := by
      rw [hCodeEq, hBody, show t1.pc = 21 by simp [t1, hpc]]; rfl
    have h21addr : t1.val (P.env default) (.disp 18 64 0) = some (L.outAddrs ⟨0, by decide⟩ + 8 * k) := by
      simp [t1, hr18]; simpa using ofInt_add_nat_u64 (L.outAddrs ⟨0, by decide⟩ + 8 * k) 0 (by omega)
    have h21val : t1.val (P.env default) (.reg 19) = some (wordAt k).toNat := by simp [t1]
    let g21 : PtxSeg P 1 writeLocs t1 t2 (W k) :=
      PtxSeg.stHeap64 h21flt h21code h21addr h21val hElDst (by decide) (fun j hj => ⟨8 * k + j, by omega, rfl⟩)
    have hW21 : ∀ j < 8, HasWrite g21.tr 6 (8 * k + j)
        (((wordAt k >>> UInt64.ofNat (8 * j)) &&& 0xFF).toUInt8) := fun j hj => by
      simpa [g21, UInt64.ofNat_toNat] using PtxSeg.stHeap64_hasWrite (P := P) (numOut := 1) (writeLocs := writeLocs)
        (wordAt k).toNat_lt h21flt h21code h21addr h21val hElDst (by decide) (fun j hj => ⟨8 * k + j, by omega, rfl⟩) j hj
    -- Step 22: add.u64 17, 17, 8
    let t3 := (t2.set 17 (srcAddr + 8 * (k + 1))).adv
    have g22 : PtxSeg P 1 writeLocs t2 t3 (fun _ => False) :=
      PtxSeg.alu (by simp [t2, t1, hflt]) (by rw [hCodeEq, hBody, show t2.pc = 22 by simp [t2, t1, hpc]]; rfl) rfl
        (by simp [t2, t1, hr17]; try rfl) rfl (by rw [alu_add_nat_lt (by omega)]; omega)
    -- Step 23: add.u64 18, 18, 8
    let t4 := (t3.set 18 (L.outAddrs ⟨0, by decide⟩ + 8 * (k + 1))).adv
    have g23 : PtxSeg P 1 writeLocs t3 t4 (fun _ => False) :=
      PtxSeg.alu (by simp [t3, t2, t1, hflt]) (by rw [hCodeEq, hBody, show t3.pc = 23 by simp [t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t3, t2, t1, hr18]; try rfl) rfl
        (by rw [alu_add_nat_lt (by omega)]; change L.outAddrs 0 + 8 * k + 8 = L.outAddrs 0 + 8 * (k + 1); omega)
    -- Step 24: add.u64 8, 8, 1
    let t5 := (t4.set 8 (k + 1)).adv
    have g24 : PtxSeg P 1 writeLocs t4 t5 (fun _ => False) :=
      PtxSeg.alu (by simp [t4, t3, t2, t1, hflt]) (by rw [hCodeEq, hBody, show t4.pc = 24 by simp [t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t4, t3, t2, t1, hr8]) rfl (alu_add_nat_lt (by omega))
    -- Step 25: setp.lt.u64 20, 8, 4
    let t6 := (t5.set 20 (if k + 1 < p.N then 1 else 0)).adv
    have hLtRes : AluOp.apply (.setp .lt 64 false) [k + 1, p.N] = if k + 1 < p.N then 1 else 0 := by
      have h := alu_setp_lt_u64 (UInt64.ofNat (k + 1)) (UInt64.ofNat p.N)
      rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), hNTo] at h; exact h
    have g25 : PtxSeg P 1 writeLocs t5 t6 (fun _ => False) :=
      PtxSeg.alu (by simp [t5, t4, t3, t2, t1, hflt]) (by rw [hCodeEq, hBody, show t5.pc = 25 by simp [t5, t4, t3, t2, t1, hpc]]; rfl) rfl
        (by simp [t5, t4, t3, t2, t1, hr4]) rfl hLtRes
    -- Step 26: @20 bra 20
    have g26 : PtxSeg P 1 writeLocs t6 (S (k + 1)) (fun _ => False) := by
      change PtxSeg P 1 writeLocs t6 (if k + 1 < p.N then { t6 with pc := 20 } else t6.adv) (fun _ => False)
      by_cases hlt1 : k + 1 < p.N
      · rw [ite_eq_left hlt1]
        exact PtxSeg.braTaken (by simp [t6, t5, t4, t3, t2, t1, hflt])
          (by rw [hCodeEq, hBody, show t6.pc = 26 by simp [t6, t5, t4, t3, t2, t1, hpc]]; rfl)
          (by simpa [hlt1] using guard_eval_pred (P.env default) t6 20 (k + 1 < p.N) (by simp [t6]))
      · rw [ite_eq_right hlt1]
        exact PtxSeg.braFall (by simp [t6, t5, t4, t3, t2, t1, hflt])
          (by rw [hCodeEq, hBody, show t6.pc = 26 by simp [t6, t5, t4, t3, t2, t1, hpc]]; rfl)
          (by simpa [hlt1] using guard_eval_pred (P.env default) t6 20 (k + 1 < p.N) (by simp [t6]))
    let tail := g22.thenNoWr g23 |>.thenNoWr g24 |>.thenNoWr g25 |>.thenNoWr g26
    let body := ((g20.trans g21 (fun _ h => h.elim)).trans tail (fun _ _ h => h.elim)).weakenWritten
      (fun _ h => h.elim (fun h1 => h1.elim False.elim id) False.elim)
    exact ⟨body, fun j hj => HasWrite.append_left (HasWrite.append_right (hW21 j hj))⟩
  -- Stitch full loop `0 .. p.N`
  have hWDisj : ∀ k₁ k₂, k₁ < p.N → k₂ < p.N → k₁ ≠ k₂ → ∀ l, W k₁ l → ¬ W k₂ l := by
    intro k₁ k₂ _ _ hne l ⟨j₁, hj₁, h1⟩ ⟨j₂, hj₂, h2⟩
    rw [h2] at h1; injection h1 with _ hoff; omega
  let segLoop := PtxSeg.loop S W (fun k hk => (hLoopStep k hk).1) hWDisj p.N (le_refl _)
  -- Final exit step at pc = 27
  obtain ⟨hfltEnd, hpcEnd, _, _, _, _⟩ := hSInv p.N (le_refl _)
  rw [ite_eq_right (Nat.lt_irrefl p.N)] at hpcEnd
  have segExit : PtxSeg P 1 writeLocs (S p.N) { S p.N with pc := (P.env default).code.length } (fun _ => False) :=
    PtxSeg.exit hfltEnd (by rw [hCodeEq, hBody, hpcEnd]; rfl)
  let segAll := (segPrologue.trans segLoop (fun _ h => h.elim)).trans segExit (fun _ _ h => h.elim)
  -- Convert `segAll` into `SingleThreadPtxSpec` and conclude via `to_exec_bundle`!
  have spec : SingleThreadPtxSpec P 1 outSizes 0 (fun _ => outView) :=
    segAll.toSpec (by rw [hCodeEq]; exact hSimple) rfl
      (fun k => Or.inr ⟨hNoWrHeap 5 (by decide) _, by
        have h0 : ((0 : UInt32) >>> UInt32.ofNat (8 * k.val) &&& 255).toUInt8.toNat = 0 := by
          have hk4 := k.isLt; interval_cases k.val <;> decide
        rw [h0]; exact hA5Init k.val k.isLt⟩)
      (fun ⟨j, hj⟩ => by
        have hj0 : j = 0 := by omega
        subst hj0
        refine ⟨hOutViewSz, fun off hoff => Or.inl ?_⟩
        have hoffN : off < 8 * p.N := hoff
        set k := off / 8
        set b := off % 8
        have hk : k < p.N := by omega
        have hb : b < 8 := by omega
        have hoffEq : 8 * k + b = off := by omega
        have hRdWord : readU64LE outView (8 * k) = some (wordAt k) := by
          unfold wordAt readU64LE
          have hle : 8 * k + 8 ≤ outView.data.size := by change 8 * k + 8 ≤ outView.size; omega
          rw [dite_eq_left hle]; rfl
        have hByteEq : (((wordAt k >>> UInt64.ofNat (8 * b)) &&& 0xFF).toUInt8) =
            outView.data[off]'(by change off < outView.size; omega) := by
          apply UInt8.toNat_inj.mp
          have h1 := u64_byte_extract_toNat (wordAt k) b hb
          rw [UInt8.toNat_toUInt64] at h1
          have h2 := (readU64LE_byte_bits hRdWord b hb).2
          rw [h1]; unfold bits at h2
          have hidx : (outView.data[8 * k + b]'(by change 8 * k + b < outView.size; omega)).toNat =
              (outView.data[off]'(by change off < outView.size; omega)).toNat := by simp only [hoffEq]
          rw [← hidx, h2]; rfl
        have hwLoop := PtxSeg.loop_hasWrite S W (fun k hk => (hLoopStep k hk).1) hWDisj
          (le_refl p.N) hk ((hLoopStep k hk).2 b hb)
        rw [hoffEq, hByteEq] at hwLoop
        exact HasWrite.append_left (HasWrite.append_right hwLoop))
      (prog_init_ok prog.decoded ℓ)
      (prog_space_ok prog.decoded ℓ)
  exact ⟨hAdm, spec.to_exec_bundle⟩

set_option maxRecDepth 4096 in
theorem rnsSelect_ptx_terminates (p : RnsLimbParam) (hfits : rnsLimbFits p)
    (inViews : Fin 3 → ByteArray)
    (hsz0 : (inViews ⟨0, by decide⟩).size = 1)
    (hsz1 : (inViews ⟨1, by decide⟩).size = 8 * p.N)
    (hsz2 : (inViews ⟨2, by decide⟩).size = 8 * p.N) :
    let flByte := (inViews ⟨0, by decide⟩).data[0]'(by change 0 < (inViews ⟨0, by decide⟩).size; omega)
    let outView := if flByte == 0 then inViews ⟨2, by decide⟩ else inViews ⟨1, by decide⟩
    ptxSemantics.Terminates rnsSelect_prog (some singleThreadPtxConfig) [UInt64.ofNat p.N] 3 1
      inViews (fun _ => 8) ByteArray.empty
      (fun _ => 8 * p.N) (fun _ => 8) 0 [] 0 (fun _ => outView) := by
  obtain ⟨prog, hDec, hExt, hDirs, hPeers, hParams, hLen, hSimple, hOnlyP, hPNames,
    hLoc0, hLoc0B, hLoc1, hLoc1B, hLoc2, hLoc2B, hBody⟩ := rnsSelect_ptx_decode
  rw [rnsSelect_ptx_decoded] at hDec
  cases Option.some.inj hDec
  exact rnsSelect_exec p hfits inViews hsz0 hsz1 hsz2 hExt hDirs hPeers hParams hLen hSimple
    hOnlyP hPNames hLoc0 hLoc0B hLoc1 hLoc1B hLoc2 hLoc2B hBody

end SigabaNeo.Lattices.GPU
