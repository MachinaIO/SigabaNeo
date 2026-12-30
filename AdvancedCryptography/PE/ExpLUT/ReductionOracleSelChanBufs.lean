import PE.ExpLUT.ReductionOracleLens

/-!
# The selection channel: the buffers it touches

The declarations of the own buffers that the selection reads and writes (by `rfl`), and their
lengths and widths at the constants.
-/

set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo (Size)
open SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf

theorem raw_s_x : ownRaw.buffers.find? (·.name == "x") = some ⟨"x", .var "Nx", .const 1⟩ := by rfl
theorem raw_s_xl : ownRaw.buffers.find? (·.name == "xl") = some ⟨"xl", .const 1, .var "Wq"⟩ := by rfl
theorem raw_s_iaB : ownRaw.buffers.find? (·.name == "iaB") = some ⟨"iaB", .mul (.var "BC") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_ivB : ownRaw.buffers.find? (·.name == "ivB") = some ⟨"ivB", .mul (.var "BC") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_iad : ownRaw.buffers.find? (·.name == "iad") = some ⟨"iad", .var "N", .var "K"⟩ := by rfl
theorem raw_s_ivd : ownRaw.buffers.find? (·.name == "ivd") = some ⟨"ivd", .var "N", .var "K"⟩ := by rfl
theorem raw_s_iaH : ownRaw.buffers.find? (·.name == "iaH") = some ⟨"iaH", .mul (.mul (.var "J2") (.var "C2")) (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_ivH : ownRaw.buffers.find? (·.name == "ivH") = some ⟨"ivH", .mul (.mul (.var "J2") (.var "C2")) (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_one : ownRaw.buffers.find? (·.name == "one") = some ⟨"one", .var "N", .var "K"⟩ := by rfl
theorem raw_s_e10 : ownRaw.buffers.find? (·.name == "e10") = some ⟨"e10", .mul (.const 2) (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_e01 : ownRaw.buffers.find? (·.name == "e01") = some ⟨"e01", .mul (.const 2) (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_g0 : ownRaw.buffers.find? (·.name == "g0") = some ⟨"g0", .mul (.var "C2") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_g1 : ownRaw.buffers.find? (·.name == "g1") = some ⟨"g1", .mul (.var "C2") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_zw : ownRaw.buffers.find? (·.name == "zw") = some ⟨"zw", .const 1, .var "Wq"⟩ := by rfl
theorem raw_s_Mn : ownRaw.buffers.find? (·.name == "Mn") = some ⟨"Mn", .const 1, .var "Wq"⟩ := by rfl
theorem raw_s_Cn : ownRaw.buffers.find? (·.name == "Cn") = some ⟨"Cn", .const 1, .var "Wq"⟩ := by rfl
theorem raw_s_Kn : ownRaw.buffers.find? (·.name == "Kn") = some ⟨"Kn", .const 1, .var "Wq"⟩ := by rfl
theorem raw_s_oneW : ownRaw.buffers.find? (·.name == "oneW") = some ⟨"oneW", .const 1, .var "Wq"⟩ := by rfl
theorem raw_s_sel : ownRaw.buffers.find? (·.name == "sel") = some ⟨"sel", .const 1, .const 1⟩ := by rfl
theorem raw_s_used : ownRaw.buffers.find? (·.name == "used") = some ⟨"used", .const 1, .const 1⟩ := by rfl
theorem raw_s_xb : ownRaw.buffers.find? (·.name == "xb") = some ⟨"xb", .var "kk", .const 8⟩ := by rfl
theorem raw_s_mpk : ownRaw.buffers.find? (·.name == "mpk") = some ⟨"mpk", .mul (.var "P") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_ct : ownRaw.buffers.find? (·.name == "ct") = some ⟨"ct", .mul (.var "Cc") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_Zm : ownRaw.buffers.find? (·.name == "Zm") = some ⟨"Zm", .mul (.mul (.var "nP") (.var "mb")) (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_ok : ownRaw.buffers.find? (·.name == "ok") = some ⟨"ok", .const 1, .const 1⟩ := by rfl
theorem raw_s_go : ownRaw.buffers.find? (·.name == "go") = some ⟨"go", .const 1, .const 1⟩ := by rfl
theorem raw_s_xb2 : ownRaw.buffers.find? (·.name == "xb2") = some ⟨"xb2", .var "kk", .const 8⟩ := by rfl
theorem raw_s_mpk2 : ownRaw.buffers.find? (·.name == "mpk2") = some ⟨"mpk2", .mul (.var "P") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_ct2 : ownRaw.buffers.find? (·.name == "ct2") = some ⟨"ct2", .mul (.var "Cc") (.var "N"), .var "K"⟩ := by rfl
theorem raw_s_Z2 : ownRaw.buffers.find? (·.name == "Z2") = some ⟨"Z2", .mul (.mul (.var "nP") (.var "mb")) (.var "N"), .var "K"⟩ := by rfl

variable (C : Consts)

theorem sL_x : ownL C "r.x" = Size.eval C.κ C.oenv (.var "Nx") := by
  rw [show "r.x" = rp ++ "x" from rfl, (own_of_raw C raw_s_x).1]
theorem sW_x : ownW C "r.x" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.x" = rp ++ "x" from rfl, (own_of_raw C raw_s_x).2]
theorem sL_xl : ownL C "r.xl" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.xl" = rp ++ "xl" from rfl, (own_of_raw C raw_s_xl).1]
theorem sW_xl : ownW C "r.xl" = Size.eval C.κ C.oenv (.var "Wq") := by
  rw [show "r.xl" = rp ++ "xl" from rfl, (own_of_raw C raw_s_xl).2]
theorem sL_iaB : ownL C "r.iaB" = Size.eval C.κ C.oenv (.mul (.var "BC") (.var "N")) := by
  rw [show "r.iaB" = rp ++ "iaB" from rfl, (own_of_raw C raw_s_iaB).1]
theorem sW_iaB : ownW C "r.iaB" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.iaB" = rp ++ "iaB" from rfl, (own_of_raw C raw_s_iaB).2]
theorem sL_ivB : ownL C "r.ivB" = Size.eval C.κ C.oenv (.mul (.var "BC") (.var "N")) := by
  rw [show "r.ivB" = rp ++ "ivB" from rfl, (own_of_raw C raw_s_ivB).1]
theorem sW_ivB : ownW C "r.ivB" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.ivB" = rp ++ "ivB" from rfl, (own_of_raw C raw_s_ivB).2]
theorem sL_iad : ownL C "r.iad" = Size.eval C.κ C.oenv (.var "N") := by
  rw [show "r.iad" = rp ++ "iad" from rfl, (own_of_raw C raw_s_iad).1]
theorem sW_iad : ownW C "r.iad" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.iad" = rp ++ "iad" from rfl, (own_of_raw C raw_s_iad).2]
theorem sL_ivd : ownL C "r.ivd" = Size.eval C.κ C.oenv (.var "N") := by
  rw [show "r.ivd" = rp ++ "ivd" from rfl, (own_of_raw C raw_s_ivd).1]
theorem sW_ivd : ownW C "r.ivd" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.ivd" = rp ++ "ivd" from rfl, (own_of_raw C raw_s_ivd).2]
theorem sL_iaH : ownL C "r.iaH" = Size.eval C.κ C.oenv (.mul (.mul (.var "J2") (.var "C2")) (.var "N")) := by
  rw [show "r.iaH" = rp ++ "iaH" from rfl, (own_of_raw C raw_s_iaH).1]
theorem sW_iaH : ownW C "r.iaH" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.iaH" = rp ++ "iaH" from rfl, (own_of_raw C raw_s_iaH).2]
theorem sL_ivH : ownL C "r.ivH" = Size.eval C.κ C.oenv (.mul (.mul (.var "J2") (.var "C2")) (.var "N")) := by
  rw [show "r.ivH" = rp ++ "ivH" from rfl, (own_of_raw C raw_s_ivH).1]
theorem sW_ivH : ownW C "r.ivH" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.ivH" = rp ++ "ivH" from rfl, (own_of_raw C raw_s_ivH).2]
theorem sL_one : ownL C "r.one" = Size.eval C.κ C.oenv (.var "N") := by
  rw [show "r.one" = rp ++ "one" from rfl, (own_of_raw C raw_s_one).1]
theorem sW_one : ownW C "r.one" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.one" = rp ++ "one" from rfl, (own_of_raw C raw_s_one).2]
theorem sL_e10 : ownL C "r.e10" = Size.eval C.κ C.oenv (.mul (.const 2) (.var "N")) := by
  rw [show "r.e10" = rp ++ "e10" from rfl, (own_of_raw C raw_s_e10).1]
theorem sW_e10 : ownW C "r.e10" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.e10" = rp ++ "e10" from rfl, (own_of_raw C raw_s_e10).2]
theorem sL_e01 : ownL C "r.e01" = Size.eval C.κ C.oenv (.mul (.const 2) (.var "N")) := by
  rw [show "r.e01" = rp ++ "e01" from rfl, (own_of_raw C raw_s_e01).1]
theorem sW_e01 : ownW C "r.e01" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.e01" = rp ++ "e01" from rfl, (own_of_raw C raw_s_e01).2]
theorem sL_g0 : ownL C "r.g0" = Size.eval C.κ C.oenv (.mul (.var "C2") (.var "N")) := by
  rw [show "r.g0" = rp ++ "g0" from rfl, (own_of_raw C raw_s_g0).1]
theorem sW_g0 : ownW C "r.g0" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.g0" = rp ++ "g0" from rfl, (own_of_raw C raw_s_g0).2]
theorem sL_g1 : ownL C "r.g1" = Size.eval C.κ C.oenv (.mul (.var "C2") (.var "N")) := by
  rw [show "r.g1" = rp ++ "g1" from rfl, (own_of_raw C raw_s_g1).1]
theorem sW_g1 : ownW C "r.g1" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.g1" = rp ++ "g1" from rfl, (own_of_raw C raw_s_g1).2]
theorem sL_zw : ownL C "r.zw" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.zw" = rp ++ "zw" from rfl, (own_of_raw C raw_s_zw).1]
theorem sW_zw : ownW C "r.zw" = Size.eval C.κ C.oenv (.var "Wq") := by
  rw [show "r.zw" = rp ++ "zw" from rfl, (own_of_raw C raw_s_zw).2]
theorem sL_Mn : ownL C "r.Mn" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.Mn" = rp ++ "Mn" from rfl, (own_of_raw C raw_s_Mn).1]
theorem sW_Mn : ownW C "r.Mn" = Size.eval C.κ C.oenv (.var "Wq") := by
  rw [show "r.Mn" = rp ++ "Mn" from rfl, (own_of_raw C raw_s_Mn).2]
theorem sL_Cn : ownL C "r.Cn" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.Cn" = rp ++ "Cn" from rfl, (own_of_raw C raw_s_Cn).1]
theorem sW_Cn : ownW C "r.Cn" = Size.eval C.κ C.oenv (.var "Wq") := by
  rw [show "r.Cn" = rp ++ "Cn" from rfl, (own_of_raw C raw_s_Cn).2]
theorem sL_Kn : ownL C "r.Kn" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.Kn" = rp ++ "Kn" from rfl, (own_of_raw C raw_s_Kn).1]
theorem sW_Kn : ownW C "r.Kn" = Size.eval C.κ C.oenv (.var "Wq") := by
  rw [show "r.Kn" = rp ++ "Kn" from rfl, (own_of_raw C raw_s_Kn).2]
theorem sL_oneW : ownL C "r.oneW" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.oneW" = rp ++ "oneW" from rfl, (own_of_raw C raw_s_oneW).1]
theorem sW_oneW : ownW C "r.oneW" = Size.eval C.κ C.oenv (.var "Wq") := by
  rw [show "r.oneW" = rp ++ "oneW" from rfl, (own_of_raw C raw_s_oneW).2]
theorem sL_sel : ownL C "r.sel" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.sel" = rp ++ "sel" from rfl, (own_of_raw C raw_s_sel).1]
theorem sW_sel : ownW C "r.sel" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.sel" = rp ++ "sel" from rfl, (own_of_raw C raw_s_sel).2]
theorem sL_used : ownL C "r.used" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.used" = rp ++ "used" from rfl, (own_of_raw C raw_s_used).1]
theorem sW_used : ownW C "r.used" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.used" = rp ++ "used" from rfl, (own_of_raw C raw_s_used).2]
theorem sL_xb : ownL C "r.xb" = Size.eval C.κ C.oenv (.var "kk") := by
  rw [show "r.xb" = rp ++ "xb" from rfl, (own_of_raw C raw_s_xb).1]
theorem sW_xb : ownW C "r.xb" = Size.eval C.κ C.oenv (.const 8) := by
  rw [show "r.xb" = rp ++ "xb" from rfl, (own_of_raw C raw_s_xb).2]
theorem sL_mpk : ownL C "r.mpk" = Size.eval C.κ C.oenv (.mul (.var "P") (.var "N")) := by
  rw [show "r.mpk" = rp ++ "mpk" from rfl, (own_of_raw C raw_s_mpk).1]
theorem sW_mpk : ownW C "r.mpk" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.mpk" = rp ++ "mpk" from rfl, (own_of_raw C raw_s_mpk).2]
theorem sL_ct : ownL C "r.ct" = Size.eval C.κ C.oenv (.mul (.var "Cc") (.var "N")) := by
  rw [show "r.ct" = rp ++ "ct" from rfl, (own_of_raw C raw_s_ct).1]
theorem sW_ct : ownW C "r.ct" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.ct" = rp ++ "ct" from rfl, (own_of_raw C raw_s_ct).2]
theorem sL_Zm : ownL C "r.Zm" = Size.eval C.κ C.oenv (.mul (.mul (.var "nP") (.var "mb")) (.var "N")) := by
  rw [show "r.Zm" = rp ++ "Zm" from rfl, (own_of_raw C raw_s_Zm).1]
theorem sW_Zm : ownW C "r.Zm" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.Zm" = rp ++ "Zm" from rfl, (own_of_raw C raw_s_Zm).2]
theorem sL_ok : ownL C "r.ok" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.ok" = rp ++ "ok" from rfl, (own_of_raw C raw_s_ok).1]
theorem sW_ok : ownW C "r.ok" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.ok" = rp ++ "ok" from rfl, (own_of_raw C raw_s_ok).2]
theorem sL_go : ownL C "r.go" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.go" = rp ++ "go" from rfl, (own_of_raw C raw_s_go).1]
theorem sW_go : ownW C "r.go" = Size.eval C.κ C.oenv (.const 1) := by
  rw [show "r.go" = rp ++ "go" from rfl, (own_of_raw C raw_s_go).2]
theorem sL_xb2 : ownL C "r.xb2" = Size.eval C.κ C.oenv (.var "kk") := by
  rw [show "r.xb2" = rp ++ "xb2" from rfl, (own_of_raw C raw_s_xb2).1]
theorem sW_xb2 : ownW C "r.xb2" = Size.eval C.κ C.oenv (.const 8) := by
  rw [show "r.xb2" = rp ++ "xb2" from rfl, (own_of_raw C raw_s_xb2).2]
theorem sL_mpk2 : ownL C "r.mpk2" = Size.eval C.κ C.oenv (.mul (.var "P") (.var "N")) := by
  rw [show "r.mpk2" = rp ++ "mpk2" from rfl, (own_of_raw C raw_s_mpk2).1]
theorem sW_mpk2 : ownW C "r.mpk2" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.mpk2" = rp ++ "mpk2" from rfl, (own_of_raw C raw_s_mpk2).2]
theorem sL_ct2 : ownL C "r.ct2" = Size.eval C.κ C.oenv (.mul (.var "Cc") (.var "N")) := by
  rw [show "r.ct2" = rp ++ "ct2" from rfl, (own_of_raw C raw_s_ct2).1]
theorem sW_ct2 : ownW C "r.ct2" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.ct2" = rp ++ "ct2" from rfl, (own_of_raw C raw_s_ct2).2]
theorem sL_Z2 : ownL C "r.Z2" = Size.eval C.κ C.oenv (.mul (.mul (.var "nP") (.var "mb")) (.var "N")) := by
  rw [show "r.Z2" = rp ++ "Z2" from rfl, (own_of_raw C raw_s_Z2).1]
theorem sW_Z2 : ownW C "r.Z2" = Size.eval C.κ C.oenv (.var "K") := by
  rw [show "r.Z2" = rp ++ "Z2" from rfl, (own_of_raw C raw_s_Z2).2]

end AdvancedCryptography.ExpLUT.Red.Oracle
