import PE.ExpLUT.ReductionSetupBase

/-!
# The setup of the attribute-hiding reduction: the own algorithm `init`

`ownNode C "init"` is the node `initNode C` (`ownNode_init`, by `rfl`): `ParseInst` parses the
instance word of `r.x`, `MonoMul` writes `1`, two copies write `e₁₀`, `e₀₁`, two `ScaleG` calls
write the gadget rows and four `Const` calls the lengths. `run_init`: run on the initial store, it
writes exactly the values `ownVal` gives these buffers, provided the instance word fits the input
region (`(Bridge.enc C.D inst).length ≤ C.Nx`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Dim Arch
open SigabaNeo.Circuit.Ports (byName setAt)

namespace Stp

variable (C : Consts)

/-- A named size of the own code, as `ownNode` writes it. -/
abbrev oc (x : String) : Size := .const (C.oenv x)

/-- The body of `init` in the reduction's circuit. -/
def initNode : Node := .seq [
  .call ⟨ParseInst, ParseInst.tm⟩ [oc C "S", oc C "kk", oc C "Nx", oc C "Wq",
    .mul (oc C "BC") (oc C "N"), .mul (.mul (oc C "J2") (oc C "C2")) (oc C "N"), oc C "N", oc C "K"]
    [fr "r.x", fr "r.xl"] [fr "r.iaB", fr "r.ivB", fr "r.iad", fr "r.ivd", fr "r.iaH", fr "r.ivH"],
  .call ⟨MonoMul, MonoMul.tm⟩ [oc C "N", oc C "K", 1, 0] [fr "r.zbit"] [fr "r.one"],
  .copy { buf := "r.e10", idx := { base := 0 } } { buf := "r.one", idx := { base := 0 } } (oc C "N"),
  .copy { buf := "r.e01", idx := { base := oc C "N" } } { buf := "r.one", idx := { base := 0 } }
    (oc C "N"),
  .call ⟨ScaleG, ScaleG.tm⟩ [1, oc C "N", oc C "K"] [fr "r.one", fr "r.e10"] [fr "r.g0"],
  .call ⟨ScaleG, ScaleG.tm⟩ [1, oc C "N", oc C "K"] [fr "r.one", fr "r.e01"] [fr "r.g1"],
  .call oConst [oc C "Wq", oc C "Lmpk"] [] [fr "r.Mn"],
  .call oConst [oc C "Wq", oc C "Lct"] [] [fr "r.Cn"],
  .call oConst [oc C "Wq", oc C "Lsk"] [] [fr "r.Kn"],
  .call oConst [oc C "Wq", 1] [] [fr "r.oneW"]]

set_option maxRecDepth 100000 in
theorem ownNode_init : ownNode C "init" = initNode C := rfl

/-! ### Shapes of the buffers `init` touches -/

section Shapes

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem len_x : ownLen C "r.x" = C.oenv "Nx" := rfl
theorem len_xl : ownLen C "r.xl" = 1 := rfl
theorem len_iaB : ownLen C "r.iaB" = C.oenv "BC" * C.oenv "N" := rfl
theorem len_ivB : ownLen C "r.ivB" = C.oenv "BC" * C.oenv "N" := rfl
theorem len_iad : ownLen C "r.iad" = C.oenv "N" := rfl
theorem len_ivd : ownLen C "r.ivd" = C.oenv "N" := rfl
theorem len_iaH : ownLen C "r.iaH" = C.oenv "J2" * C.oenv "C2" * C.oenv "N" := rfl
theorem len_ivH : ownLen C "r.ivH" = C.oenv "J2" * C.oenv "C2" * C.oenv "N" := rfl
theorem len_one : ownLen C "r.one" = C.oenv "N" := rfl
theorem len_e10 : ownLen C "r.e10" = 2 * C.oenv "N" := rfl
theorem len_e01 : ownLen C "r.e01" = 2 * C.oenv "N" := rfl
theorem len_g0 : ownLen C "r.g0" = C.oenv "C2" * C.oenv "N" := rfl
theorem len_g1 : ownLen C "r.g1" = C.oenv "C2" * C.oenv "N" := rfl
theorem len_zbit : ownLen C "r.zbit" = 1 := rfl
theorem len_Mn : ownLen C "r.Mn" = 1 := rfl
theorem len_Cn : ownLen C "r.Cn" = 1 := rfl
theorem len_Kn : ownLen C "r.Kn" = 1 := rfl
theorem len_oneW : ownLen C "r.oneW" = 1 := rfl
theorem len_one1 : ownLen C "r.one1" = 1 := rfl
theorem len_inl : ownLen C "r.inl" = 1 := rfl
theorem len_il : ownLen C "r.il" = 1 := rfl
theorem len_in : ownLen C "r.in" = C.inpLen := rfl
theorem len_sel : ownLen C "r.sel" = 1 := rfl
theorem len_used : ownLen C "r.used" = 1 := rfl

theorem wid_x : ownWidth C "r.x" = 1 := rfl
theorem wid_xl : ownWidth C "r.xl" = C.oenv "Wq" := rfl
theorem wid_iaB : ownWidth C "r.iaB" = C.oenv "K" := rfl
theorem wid_ivB : ownWidth C "r.ivB" = C.oenv "K" := rfl
theorem wid_iad : ownWidth C "r.iad" = C.oenv "K" := rfl
theorem wid_ivd : ownWidth C "r.ivd" = C.oenv "K" := rfl
theorem wid_iaH : ownWidth C "r.iaH" = C.oenv "K" := rfl
theorem wid_ivH : ownWidth C "r.ivH" = C.oenv "K" := rfl
theorem wid_one : ownWidth C "r.one" = C.oenv "K" := rfl
theorem wid_e10 : ownWidth C "r.e10" = C.oenv "K" := rfl
theorem wid_e01 : ownWidth C "r.e01" = C.oenv "K" := rfl
theorem wid_g0 : ownWidth C "r.g0" = C.oenv "K" := rfl
theorem wid_g1 : ownWidth C "r.g1" = C.oenv "K" := rfl
theorem wid_zbit : ownWidth C "r.zbit" = 1 := rfl
theorem wid_Mn : ownWidth C "r.Mn" = C.oenv "Wq" := rfl
theorem wid_Cn : ownWidth C "r.Cn" = C.oenv "Wq" := rfl
theorem wid_Kn : ownWidth C "r.Kn" = C.oenv "Wq" := rfl
theorem wid_oneW : ownWidth C "r.oneW" = C.oenv "Wq" := rfl
theorem wid_one1 : ownWidth C "r.one1" = 1 := rfl
theorem wid_inl : ownWidth C "r.inl" = C.W := rfl
theorem wid_il : ownWidth C "r.il" = C.W := rfl
theorem wid_in : ownWidth C "r.in" = 1 := rfl

end Shapes

end Stp

end AdvancedCryptography.ExpLUT.Red

end
