import PE.ExpLUT.ReductionOracleLens

/-! # Lengths and widths of the own buffers of the challenge channel -/

set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Red.Oracle.Chal

open SigabaNeo (Size)
open SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf

variable (C : Consts)

theorem rawc_ok : ownRaw.buffers.find? (·.name == "ok") = some ⟨"ok", .const 1, .const 1⟩ := by
  rfl
theorem ownL_ok : ownL C "r.ok" = 1 := by
  rw [show "r.ok" = rp ++ "ok" from rfl, (own_of_raw C (rawc_ok)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_ok : ownW C "r.ok" = 1 := by
  rw [show "r.ok" = rp ++ "ok" from rfl, (own_of_raw C (rawc_ok)).2]; simp [Size.eval, oenv_Wq]
theorem mem_ok : "r.ok" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_mu1 : ownRaw.buffers.find? (·.name == "mu1") = some ⟨"mu1", .const 1, .const 1⟩ := by
  rfl
theorem ownL_mu1 : ownL C "r.mu1" = 1 := by
  rw [show "r.mu1" = rp ++ "mu1" from rfl, (own_of_raw C (rawc_mu1)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_mu1 : ownW C "r.mu1" = 1 := by
  rw [show "r.mu1" = rp ++ "mu1" from rfl, (own_of_raw C (rawc_mu1)).2]; simp [Size.eval, oenv_Wq]
theorem mem_mu1 : "r.mu1" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_tt : ownRaw.buffers.find? (·.name == "tt") = some ⟨"tt", .const 1, .const 1⟩ := by
  rfl
theorem ownL_tt : ownL C "r.tt" = 1 := by
  rw [show "r.tt" = rp ++ "tt" from rfl, (own_of_raw C (rawc_tt)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_tt : ownW C "r.tt" = 1 := by
  rw [show "r.tt" = rp ++ "tt" from rfl, (own_of_raw C (rawc_tt)).2]; simp [Size.eval, oenv_Wq]
theorem mem_tt : "r.tt" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_go : ownRaw.buffers.find? (·.name == "go") = some ⟨"go", .const 1, .const 1⟩ := by
  rfl
theorem ownL_go : ownL C "r.go" = 1 := by
  rw [show "r.go" = rp ++ "go" from rfl, (own_of_raw C (rawc_go)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_go : ownW C "r.go" = 1 := by
  rw [show "r.go" = rp ++ "go" from rfl, (own_of_raw C (rawc_go)).2]; simp [Size.eval, oenv_Wq]
theorem mem_go : "r.go" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_sel : ownRaw.buffers.find? (·.name == "sel") = some ⟨"sel", .const 1, .const 1⟩ := by
  rfl
theorem ownL_sel : ownL C "r.sel" = 1 := by
  rw [show "r.sel" = rp ++ "sel" from rfl, (own_of_raw C (rawc_sel)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_sel : ownW C "r.sel" = 1 := by
  rw [show "r.sel" = rp ++ "sel" from rfl, (own_of_raw C (rawc_sel)).2]; simp [Size.eval, oenv_Wq]
theorem mem_sel : "r.sel" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_used : ownRaw.buffers.find? (·.name == "used") = some ⟨"used", .const 1, .const 1⟩ := by
  rfl
theorem ownL_used : ownL C "r.used" = 1 := by
  rw [show "r.used" = rp ++ "used" from rfl, (own_of_raw C (rawc_used)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_used : ownW C "r.used" = 1 := by
  rw [show "r.used" = rp ++ "used" from rfl, (own_of_raw C (rawc_used)).2]; simp [Size.eval, oenv_Wq]
theorem mem_used : "r.used" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_acc : ownRaw.buffers.find? (·.name == "acc") = some ⟨"acc", .var "N", .var "K"⟩ := by
  rfl
theorem ownL_acc : ownL C "r.acc" = C.oenv "N" := by
  rw [show "r.acc" = rp ++ "acc" from rfl, (own_of_raw C (rawc_acc)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_acc : ownW C "r.acc" = C.oenv "K" := by
  rw [show "r.acc" = rp ++ "acc" from rfl, (own_of_raw C (rawc_acc)).2]; simp [Size.eval, oenv_Wq]
theorem mem_acc : "r.acc" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_ct : ownRaw.buffers.find? (·.name == "ct") = some ⟨"ct", .mul (.var "Cc") (.var "N"), .var "K"⟩ := by
  rfl
theorem ownL_ct : ownL C "r.ct" = C.oenv "Cc" * C.oenv "N" := by
  rw [show "r.ct" = rp ++ "ct" from rfl, (own_of_raw C (rawc_ct)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_ct : ownW C "r.ct" = C.oenv "K" := by
  rw [show "r.ct" = rp ++ "ct" from rfl, (own_of_raw C (rawc_ct)).2]; simp [Size.eval, oenv_Wq]
theorem mem_ct : "r.ct" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_ct2 : ownRaw.buffers.find? (·.name == "ct2") = some ⟨"ct2", .mul (.var "Cc") (.var "N"), .var "K"⟩ := by
  rfl
theorem ownL_ct2 : ownL C "r.ct2" = C.oenv "Cc" * C.oenv "N" := by
  rw [show "r.ct2" = rp ++ "ct2" from rfl, (own_of_raw C (rawc_ct2)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_ct2 : ownW C "r.ct2" = C.oenv "K" := by
  rw [show "r.ct2" = rp ++ "ct2" from rfl, (own_of_raw C (rawc_ct2)).2]; simp [Size.eval, oenv_Wq]
theorem mem_ct2 : "r.ct2" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_oneW : ownRaw.buffers.find? (·.name == "oneW") = some ⟨"oneW", .const 1, .var "Wq"⟩ := by
  rfl
theorem ownL_oneW : ownL C "r.oneW" = 1 := by
  rw [show "r.oneW" = rp ++ "oneW" from rfl, (own_of_raw C (rawc_oneW)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_oneW : ownW C "r.oneW" = C.W := by
  rw [show "r.oneW" = rp ++ "oneW" from rfl, (own_of_raw C (rawc_oneW)).2]; simp [Size.eval, oenv_Wq]
theorem mem_oneW : "r.oneW" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_Cn : ownRaw.buffers.find? (·.name == "Cn") = some ⟨"Cn", .const 1, .var "Wq"⟩ := by
  rfl
theorem ownL_Cn : ownL C "r.Cn" = 1 := by
  rw [show "r.Cn" = rp ++ "Cn" from rfl, (own_of_raw C (rawc_Cn)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_Cn : ownW C "r.Cn" = C.W := by
  rw [show "r.Cn" = rp ++ "Cn" from rfl, (own_of_raw C (rawc_Cn)).2]; simp [Size.eval, oenv_Wq]
theorem mem_Cn : "r.Cn" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

theorem rawc_zw : ownRaw.buffers.find? (·.name == "zw") = some ⟨"zw", .const 1, .var "Wq"⟩ := by
  rfl
theorem ownL_zw : ownL C "r.zw" = 1 := by
  rw [show "r.zw" = rp ++ "zw" from rfl, (own_of_raw C (rawc_zw)).1]; simp [Size.eval, oenv_Wq]
theorem ownW_zw : ownW C "r.zw" = C.W := by
  rw [show "r.zw" = rp ++ "zw" from rfl, (own_of_raw C (rawc_zw)).2]; simp [Size.eval, oenv_Wq]
theorem mem_zw : "r.zw" ∈ ownNames C := by rw [ownNames_eq]; decide +kernel

end AdvancedCryptography.ExpLUT.Red.Oracle.Chal
