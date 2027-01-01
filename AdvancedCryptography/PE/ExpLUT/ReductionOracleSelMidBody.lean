import PE.ExpLUT.ReductionOracleSelIface
import PE.ExpLUT.RunEncSteps

/-!
# The middle of `sel`: its nodes and its buffers of ring elements

`selMid_eq`: the 22 nodes of the middle of the own algorithm `sel` (`selMidBody`), by `rfl`.
`SB`: the own buffers of ring elements that the middle reads or writes, with their lengths in ring
elements (`SB.len`, `ownL_sb`) and widths (`ownW_sb`). `oe_*`: the named sizes at the dimensions.
-/

set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Cslib Arch Dim Arch.EncRun

/-! ### Offsets of the programming rows -/

/-- The offsets of the rows `R₀`, `R^in`, `R^aut` among the programming rows, and their number. -/
abbrev oR0 (D : Dims) (κ : ℕ) : ℕ := κ * C2 D
abbrev oIn (D : Dims) (κ : ℕ) : ℕ := oR0 D κ + C2 D
abbrev oAu (D : Dims) (κ : ℕ) : ℕ := oIn D κ + κ * CD D
abbrev nP (D : Dims) (κ : ℕ) : ℕ := oAu D κ + D.b * CD D

/-! ### The buffers of ring elements -/

/-- The own buffers of ring elements of the middle of `sel`. -/
inductive SB | mpk2 | ct2 | Z2 | hh2 | hs0 | hs1 | hbz | r1 | g2 | g3 | x1 | cb | Cm | Gc | VA
  | big | big2 | iaB | ivB | iad | ivd | iaH | ivH | e10 | e01 | g0 | g1
  deriving DecidableEq

/-- The name of a buffer. -/
def SB.name : SB → String
  | .mpk2 => "r.mpk2" | .ct2 => "r.ct2" | .Z2 => "r.Z2" | .hh2 => "r.hh2" | .hs0 => "r.hs0"
  | .hs1 => "r.hs1" | .hbz => "r.hbz" | .r1 => "r.r1" | .g2 => "r.g2" | .g3 => "r.g3"
  | .x1 => "r.x1" | .cb => "r.cb" | .Cm => "r.Cm" | .Gc => "r.Gc" | .VA => "r.VA"
  | .big => "r.big" | .big2 => "r.big2" | .iaB => "r.iaB" | .ivB => "r.ivB" | .iad => "r.iad"
  | .ivd => "r.ivd" | .iaH => "r.iaH" | .ivH => "r.ivH" | .e10 => "r.e10" | .e01 => "r.e01"
  | .g0 => "r.g0" | .g1 => "r.g1"

/-- The number of ring elements of a buffer. -/
def SB.len (D : Dims) (κ : ℕ) : SB → ℕ
  | .mpk2 => P D κ | .ct2 => Cc D κ | .Z2 => nP D κ * D.mb | .hh2 => J2 D * C2 D
  | .hs0 => nP D κ | .hs1 => nP D κ | .hbz => nP D κ | .r1 => 1 | .g2 => C2 D | .g3 => C2 D
  | .x1 => C2 D | .cb => C2 D | .Cm => M4 D | .Gc => M4 D | .VA => G4 D | .big => CD D
  | .big2 => CD D | .iaB => BC D | .ivB => BC D | .iad => 1 | .ivd => 1 | .iaH => J2 D * C2 D
  | .ivH => J2 D * C2 D | .e10 => 2 | .e01 => 2 | .g0 => C2 D | .g1 => C2 D

theorem SB.name_inj {a b : SB} (h : a.name = b.name) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [SB.name] at h)

variable (C : Consts)

/-! ### The named sizes at the dimensions -/

theorem oe_K : C.oenv "K" = C.D.K := oenv_K_eq C
theorem oe_N : C.oenv "N" = C.D.N := oenv_N_eq C
theorem oe_b : C.oenv "b" = C.D.b := oenv_b_eq C
theorem oe_mb : C.oenv "mb" = C.D.mb := oenv_mb_eq C
theorem oe_kk : C.oenv "kk" = C.κ := oenv_kk C
theorem oe_C2 : C.oenv "C2" = C2 C.D := by rw [oenv_C2, oe_K]
theorem oe_M4 : C.oenv "M4" = M4 C.D := by rw [oenv_M4, oe_K]
theorem oe_G4 : C.oenv "G4" = G4 C.D := by rw [oenv_G4, oe_K]
theorem oe_CD : C.oenv "CD" = CD C.D := by rw [oenv_CD, oe_K]
theorem oe_AD : C.oenv "AD" = AD C.D := by rw [oenv_AD, oe_K]
theorem oe_J2 : C.oenv "J2" = J2 C.D := by rw [oenv_J2, oe_b]
theorem oe_BC : C.oenv "BC" = BC C.D := by rw [oenv_BC, oe_mb, oe_K, BC]
theorem oe_oH : C.oenv "oH" = oH C.D := by rw [oenv_oH, oe_BC]
theorem oe_oa : C.oenv "oa" = oa C.D := by rw [oenv_oa, oe_oH, oe_J2, oe_M4]
theorem oe_oA0 : C.oenv "oA0" = oA0 C.D C.κ := by rw [oenv_oA0, oe_oa, oe_C2]
theorem oe_oAin : C.oenv "oAin" = oAin C.D C.κ := by rw [oenv_oAin, oe_oA0, oe_M4]
theorem oe_oAaut : C.oenv "oAaut" = oAaut C.D C.κ := by rw [oenv_oAaut, oe_oAin, oe_AD]
theorem oe_od : C.oenv "od" = od C.D C.κ := by rw [oenv_od, oe_oAaut, oe_b, oe_AD]
theorem oe_P : C.oenv "P" = P C.D C.κ := by rw [oenv_P, oe_od]
theorem oe_ch : C.oenv "ch" = ch C.D := by rw [oenv_ch, oe_BC]
theorem oe_cca : C.oenv "cca" = cca C.D := by rw [oenv_cca, oe_ch, oe_J2, oe_C2]
theorem oe_ccb : C.oenv "ccb" = ccb C.D := by rw [oenv_ccb, oe_cca, oe_b, oe_CD]
theorem oe_cci : C.oenv "cci" = cci C.D C.κ := by rw [oenv_cci, oe_ccb, oe_C2]
theorem oe_cc0 : C.oenv "cc0" = cc0 C.D C.κ := by rw [oenv_cc0, oe_cci, oe_CD]
theorem oe_ccm : C.oenv "ccm" = ccm C.D C.κ := by rw [oenv_ccm, oe_cc0, oe_C2]
theorem oe_Cc : C.oenv "Cc" = Cc C.D C.κ := by rw [oenv_Cc, oe_ccm]
theorem oe_oR0 : C.oenv "oR0" = oR0 C.D C.κ := by rw [oenv_oR0, oe_C2]
theorem oe_oIn : C.oenv "oIn" = oIn C.D C.κ := by rw [oenv_oIn, oe_oR0, oe_C2]
theorem oe_oAu : C.oenv "oAu" = oAu C.D C.κ := by rw [oenv_oAu, oe_oIn, oe_CD]
theorem oe_nP : C.oenv "nP" = nP C.D C.κ := by rw [oenv_nP, oe_oAu, oe_b, oe_CD]
theorem oe_W : C.oenv "W" = 2 ^ C.D.b := oenv_W_eq C
theorem oe_fl : C.oenv "fl" = floodBits C.S C.κ := oenv_fl_eq C

/-! ### Lengths and widths -/

/-- The declared length of a buffer in the own code. -/
def SB.raw : SB → Size
  | .mpk2 => .mul "P" "N" | .ct2 => .mul "Cc" "N" | .Z2 => .mul (.mul "nP" "mb") "N"
  | .hh2 => .mul (.mul "J2" "C2") "N" | .hs0 => .mul "nP" "N" | .hs1 => .mul "nP" "N"
  | .hbz => .mul "nP" "N" | .r1 => "N" | .g2 => .mul "C2" "N" | .g3 => .mul "C2" "N"
  | .x1 => .mul "C2" "N" | .cb => .mul "C2" "N" | .Cm => .mul "M4" "N" | .Gc => .mul "M4" "N"
  | .VA => .mul "G4" "N" | .big => .mul "CD" "N" | .big2 => .mul "CD" "N"
  | .iaB => .mul "BC" "N" | .ivB => .mul "BC" "N" | .iad => "N" | .ivd => "N"
  | .iaH => .mul (.mul "J2" "C2") "N" | .ivH => .mul (.mul "J2" "C2") "N"
  | .e10 => .mul 2 "N" | .e01 => .mul 2 "N" | .g0 => .mul "C2" "N" | .g1 => .mul "C2" "N"

theorem ownL_raw (b : SB) : ownL C b.name = b.raw.eval C.κ C.oenv := by
  cases b <;> rfl

theorem ownW_sb (b : SB) : ownW C b.name = C.D.K := by
  cases b <;> exact (show ownW C _ = C.oenv "K" from rfl).trans (oe_K C)

theorem ownL_sb (b : SB) : ownL C b.name = b.len C.D C.κ * C.D.N := by
  rw [ownL_raw]
  cases b <;> simp only [SB.raw, SB.len, Size.eval, oe_N, oe_P, oe_Cc, oe_nP, oe_mb, oe_J2, oe_C2,
    oe_M4, oe_G4, oe_CD, oe_BC] <;> try ring
  all_goals simp [Size.eval]

theorem mem_sb (b : SB) : b.name ∈ ownNames C := by
  rw [ownNames_eq]; cases b <;> decide +kernel

theorem mem_xb2 : "r.xb2" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem ownL_xb2 : ownL C "r.xb2" = C.κ :=
  (show ownL C "r.xb2" = C.oenv "kk" from rfl).trans (oe_kk C)

theorem ownW_xb2 : ownW C "r.xb2" = 8 := rfl

/-! ### The nodes -/

/-- A named size. -/
abbrev oc (x : String) : Size := .const (C.oenv x)

/-- A reference at the start of a buffer. -/
abbrev rf (b : SB) : Ref := { buf := b.name }

/-- A reference at a constant offset. -/
abbrev ri (b : SB) (o : Size) : Ref := { buf := b.name, idx := { base := o } }

/-- A reference at a constant offset plus a multiple of a loop variable. -/
abbrev rt (b : SB) (o : Size) (v : String) (c : Size) : Ref :=
  { buf := b.name, idx := { base := o, terms := [(v, c)] } }

/-- The nodes of the middle of `sel`. -/
def selMidBody : List Node := [
  .call ⟨SampleU, SampleU.tm⟩ [oc C "BC", oc C "N", oc C "K"] []
    [ri .mpk2 (.mul (oc C "BC") (oc C "N"))],
  .call ⟨SampleU, SampleU.tm⟩ [.mul (oc C "J2") (oc C "C2"), oc C "N", oc C "K"] [] [rf .hh2],
  .call ⟨SampleU, SampleU.tm⟩ [.const 1, oc C "N", oc C "K"] []
    [ri .mpk2 (.mul (.add (oc C "od") (.const 1)) (oc C "N"))],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [.mul (oc C "b") (oc C "CD"), oc C "N", oc C "K", oc C "fl"] []
    [ri .ct2 (.mul (oc C "cca") (oc C "N"))],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [.mul (oc C "kk") (oc C "C2"), oc C "N", oc C "K", oc C "fl"] []
    [ri .ct2 (.mul (oc C "ccb") (oc C "N"))],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [.mul (oc C "kk") (oc C "CD"), oc C "N", oc C "K", oc C "fl"] []
    [ri .ct2 (.mul (oc C "cci") (oc C "N"))],
  .call ⟨SampleFlood, SampleFlood.tm⟩ [oc C "C2", oc C "N", oc C "K", oc C "fl"] []
    [ri .ct2 (.mul (oc C "cc0") (oc C "N"))],
  .call ⟨SampleBit, SampleBit.tm⟩ [.mul (oc C "nP") (oc C "mb"), oc C "N", oc C "K"] [] [rf .Z2],
  .copy (ri .mpk2 (.const 0)) (ri .iaB (.const 0)) (.mul (oc C "BC") (oc C "N")),
  .loop "k" (oc C "J2") (.seq [
    .copy (rt .mpk2 (.mul (oc C "oH") (oc C "N")) "k" (.mul (oc C "M4") (oc C "N")))
      (rt .iaH (.const 0) "k" (.mul (oc C "C2") (oc C "N"))) (.mul (oc C "C2") (oc C "N")),
    .copy (rt .mpk2 (.mul (.add (oc C "oH") (oc C "C2")) (oc C "N")) "k" (.mul (oc C "M4") (oc C "N")))
      (rt .hh2 (.const 0) "k" (.mul (oc C "C2") (oc C "N"))) (.mul (oc C "C2") (oc C "N"))]),
  .copy (ri .mpk2 (.mul (oc C "od") (oc C "N"))) (ri .iad (.const 0)) (oc C "N"),
  .call ⟨RAdd, RAdd.tm⟩ [oc C "BC", oc C "N", oc C "K"]
    [rf .ivB, ri .mpk2 (.mul (oc C "BC") (oc C "N"))] [rf .ct2],
  .loop "k" (oc C "J2") (.seq [
    .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
      [rt .ivH (.const 0) "k" (.mul (oc C "C2") (oc C "N")), rf .g1] [rf .x1],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
      [rf .x1, rt .hh2 (.const 0) "k" (.mul (oc C "C2") (oc C "N"))]
      [rt .ct2 (.mul (oc C "ch") (oc C "N")) "k" (.mul (oc C "C2") (oc C "N"))]]),
  .call ⟨RAdd, RAdd.tm⟩ [.const 1, oc C "N", oc C "K"]
    [rf .ivd, ri .mpk2 (.mul (.add (oc C "od") (.const 1)) (oc C "N"))]
    [ri .ct2 (.mul (oc C "ccm") (oc C "N"))],
  .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"]
    [rf .mpk2, rf .Z2] [rf .hs0],
  .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"]
    [ri .mpk2 (.mul (oc C "BC") (oc C "N")), rf .Z2] [rf .hs1],
  .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"]
    [rf .ct2, rf .Z2] [rf .hbz],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [ri .hs0 (.mul (oc C "oR0") (oc C "N")), rf .g0] [ri .mpk2 (.mul (oc C "oA0") (oc C "N"))],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [ri .hs1 (.mul (oc C "oR0") (oc C "N")), rf .g1]
    [ri .mpk2 (.mul (.add (oc C "oA0") (oc C "C2")) (oc C "N"))],
  .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
    [ri .hbz (.mul (oc C "oR0") (oc C "N")), ri .ct2 (.mul (oc C "cc0") (oc C "N"))]
    [ri .ct2 (.mul (oc C "cc0") (oc C "N"))],
  .loop "t" (oc C "kk") (.seq [
    .call ⟨MonoMul, MonoMul.tm⟩ [oc C "N", oc C "K", .const 8, oc C "S"]
      [{ buf := "r.xb2", idx := { base := .const 0, terms := [("t", .const 1)] } }] [rf .r1],
    .call ⟨ScaleG, ScaleG.tm⟩ [.const 1, oc C "N", oc C "K"] [rf .r1, rf .e10] [rf .g2],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
      [rt .hs0 (.const 0) "t" (.mul (oc C "C2") (oc C "N")), rf .g2]
      [rt .mpk2 (.mul (oc C "oa") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N"))],
    .call ⟨ScaleG, ScaleG.tm⟩ [.const 1, oc C "N", oc C "K"] [rf .r1, rf .e01] [rf .g3],
    .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
      [rt .hs1 (.const 0) "t" (.mul (oc C "C2") (oc C "N")),
        rt .hbz (.const 0) "t" (.mul (oc C "C2") (oc C "N"))] [rf .cb],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
      [rf .cb, rt .ct2 (.mul (oc C "ccb") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N"))] [rf .cb],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"] [rf .cb, rf .g3]
      [rt .ct2 (.mul (oc C "ccb") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N"))],
    .copy (ri .Cm (.const 0)) (rt .mpk2 (.mul (oc C "oa") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N")))
      (.mul (oc C "C2") (oc C "N")),
    .copy (ri .Cm (.mul (oc C "C2") (oc C "N")))
      (rt .ct2 (.mul (oc C "ccb") (oc C "N")) "t" (.mul (oc C "C2") (oc C "N")))
      (.mul (oc C "C2") (oc C "N")),
    .call ⟨GInvT, GInvT.tm⟩ [oc C "C2", oc C "N", oc C "K"] [rf .Cm] [rf .VA],
    .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e10] [rf .big2],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
      [rt .hs0 (.mul (oc C "oIn") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N")), rf .big2]
      [rt .mpk2 (.mul (oc C "oAin") (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
    .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e01] [rf .big2],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
      [rt .hs1 (.mul (oc C "oIn") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N")), rf .big2]
      [rt .mpk2 (.mul (.add (oc C "oAin") (oc C "CD")) (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
      [rt .hbz (.mul (oc C "oIn") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N")),
        rt .ct2 (.mul (oc C "cci") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]
      [rt .ct2 (.mul (oc C "cci") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]]),
  .loop "t" (oc C "b") (.seq [
    .call ⟨Aut, Aut.tm⟩ [oc C "M4", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
      [rt .mpk2 (.mul (.add (oc C "oH") (oc C "M4")) (oc C "N")) "t"
        (.mul (.mul (.const 2) (oc C "M4")) (oc C "N"))] [rf .Gc],
    .call ⟨Aut, Aut.tm⟩ [oc C "C2", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
      [rt .ct2 (.mul (.add (oc C "ch") (oc C "C2")) (oc C "N")) "t"
        (.mul (.mul (.const 2) (oc C "C2")) (oc C "N"))] [rf .g2],
    .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
      [ri .Gc (.mul (oc C "C2") (oc C "N")), rf .g2] [ri .Gc (.mul (oc C "C2") (oc C "N"))],
    .call ⟨GInvT, GInvT.tm⟩ [oc C "C2", oc C "N", oc C "K"] [rf .Gc] [rf .VA],
    .call ⟨Aut, Aut.tm⟩ [oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
      [rt .hs0 (.mul (oc C "oAu") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))] [rf .big],
    .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e10] [rf .big2],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"] [rf .big, rf .big2]
      [rt .mpk2 (.mul (oc C "oAaut") (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
    .call ⟨Aut, Aut.tm⟩ [oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
      [rt .hs1 (.mul (oc C "oAu") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))] [rf .big],
    .call ⟨ScaleG, ScaleG.tm⟩ [oc C "G4", oc C "N", oc C "K"] [rf .VA, rf .e01] [rf .big2],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"] [rf .big, rf .big2]
      [rt .mpk2 (.mul (.add (oc C "oAaut") (oc C "CD")) (oc C "N")) "t" (.mul (oc C "AD") (oc C "N"))],
    .call ⟨Aut, Aut.tm⟩ [oc C "CD", oc C "N", oc C "K", oc C "W", .pow2 (.var "t"), .const 0]
      [rt .hbz (.mul (oc C "oAu") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))] [rf .big],
    .call ⟨RAdd, RAdd.tm⟩ [oc C "CD", oc C "N", oc C "K"]
      [rf .big, rt .ct2 (.mul (oc C "cca") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]
      [rt .ct2 (.mul (oc C "cca") (oc C "N")) "t" (.mul (oc C "CD") (oc C "N"))]])]

theorem selMid_eq : selMid C = selMidBody C := rfl

end AdvancedCryptography.ExpLUT.Red.Oracle

end
