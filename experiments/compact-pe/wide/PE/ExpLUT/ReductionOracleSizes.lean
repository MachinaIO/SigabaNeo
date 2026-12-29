import PE.ExpLUT.ReductionOracleChan
import PE.ExpLUT.RunSizes

/-!
# The named sizes of the own code at the reduction's constants

`C.oenv x`, the value of the named size `x` of the own code (`Red.ownRaw`) at the constants `C`,
one equation per size (`oenv_X`), and the basic ones in terms of the dimensions `C.D`
(`oenv_N_eq`, …).
-/

set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo.Circuit Arch Dim

variable (C : Consts)

theorem envOK_own_aux : ∀ (seen : List String) (l : List (String × Size)),
    envOK seen (l.map fun d =>
      if d.1 = "S" then (d.1, .const C.S) else if d.1 = "L" then (d.1, .const C.L)
      else if d.1 = "Wq" then (d.1, .const C.W) else if d.1 = "Nx" then (d.1, .const C.Nx) else d) =
    envOK seen (l.map fun d =>
      if d.1 = "S" then (d.1, .const 0) else if d.1 = "L" then (d.1, .const 0)
      else if d.1 = "Wq" then (d.1, .const 0) else if d.1 = "Nx" then (d.1, .const 0) else d) := by
  intro seen l
  induction l generalizing seen with
  | nil => rfl
  | cons p l ih =>
    obtain ⟨x, e⟩ := p
    simp only [List.map_cons]
    split_ifs <;> simp only [envOK, Size.vars, ih]

/-- The sizes of the own code are defined in order, each once. -/
theorem envOK_own : envOK [] ({ ownRaw with sizes := C.ownSizes } : Implementation).sizes = true := by
  show envOK [] C.ownSizes = true
  unfold Consts.ownSizes
  rw [envOK_own_aux]
  decide +kernel

theorem oenv_S : C.oenv "S" = C.S :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "S") rfl).trans rfl

theorem oenv_L : C.oenv "L" = C.L :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "L") rfl).trans rfl

theorem oenv_Wq : C.oenv "Wq" = C.W :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Wq") rfl).trans rfl

theorem oenv_Nx : C.oenv "Nx" = C.Nx :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Nx") rfl).trans rfl

theorem oenv_kk : C.oenv "kk" = C.κ :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "kk") rfl).trans rfl

theorem oenv_b : C.oenv "b" = Nat.clog 2 (C.oenv "S" * 256) :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "b") rfl).trans rfl

theorem oenv_W : C.oenv "W" = 2 ^ C.oenv "b" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "W") rfl).trans rfl

theorem oenv_u : C.oenv "u" = (C.oenv "b" + 16) * (C.κ + 1) :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "u") rfl).trans rfl

theorem oenv_e : C.oenv "e" = C.oenv "b" + 1 + 2 * Nat.clog 2 (C.κ + 1) + Nat.clog 2 (Nat.clog 2 (C.κ + 1) + 1) :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "e") rfl).trans rfl

theorem oenv_N : C.oenv "N" = 2 ^ C.oenv "e" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "N") rfl).trans rfl

theorem oenv_K : C.oenv "K" = 8 * (C.oenv "u" * (C.oenv "b" + 16 + 4 * Nat.clog 2 (C.κ + 1))) :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "K") rfl).trans rfl

theorem oenv_mb : C.oenv "mb" = 3 * (C.oenv "N" * C.oenv "K") + 408 * C.oenv "u" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "mb") rfl).trans rfl

theorem oenv_fl : C.oenv "fl" = 16 * C.oenv "u" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "fl") rfl).trans rfl

theorem oenv_shB : C.oenv "shB" = 3 * (C.oenv "u" * (C.oenv "b" + 16 + 4 * Nat.clog 2 (C.κ + 1))) :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "shB") rfl).trans rfl

theorem oenv_bxB : C.oenv "bxB" = 4 * (C.oenv "u" * (C.oenv "b" + 16 + 4 * Nat.clog 2 (C.κ + 1))) :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "bxB") rfl).trans rfl

theorem oenv_C2 : C.oenv "C2" = 2 * C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "C2") rfl).trans rfl

theorem oenv_M4 : C.oenv "M4" = 4 * C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "M4") rfl).trans rfl

theorem oenv_G4 : C.oenv "G4" = 4 * C.oenv "K" * C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "G4") rfl).trans rfl

theorem oenv_AD : C.oenv "AD" = 16 * C.oenv "K" * C.oenv "K" * C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "AD") rfl).trans rfl

theorem oenv_CD : C.oenv "CD" = 8 * C.oenv "K" * C.oenv "K" * C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "CD") rfl).trans rfl

theorem oenv_J2 : C.oenv "J2" = 2 * C.oenv "b" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "J2") rfl).trans rfl

theorem oenv_BC : C.oenv "BC" = C.oenv "mb" + C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "BC") rfl).trans rfl

theorem oenv_oH : C.oenv "oH" = 2 * C.oenv "BC" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oH") rfl).trans rfl

theorem oenv_oa : C.oenv "oa" = C.oenv "oH" + C.oenv "J2" * C.oenv "M4" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oa") rfl).trans rfl

theorem oenv_oA0 : C.oenv "oA0" = C.oenv "oa" + C.κ * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oA0") rfl).trans rfl

theorem oenv_oAin : C.oenv "oAin" = C.oenv "oA0" + C.oenv "M4" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oAin") rfl).trans rfl

theorem oenv_oAaut : C.oenv "oAaut" = C.oenv "oAin" + C.κ * C.oenv "AD" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oAaut") rfl).trans rfl

theorem oenv_od : C.oenv "od" = C.oenv "oAaut" + C.oenv "b" * C.oenv "AD" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "od") rfl).trans rfl

theorem oenv_P : C.oenv "P" = C.oenv "od" + 2 :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "P") rfl).trans rfl

theorem oenv_ch : C.oenv "ch" = C.oenv "BC" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "ch") rfl).trans rfl

theorem oenv_cca : C.oenv "cca" = C.oenv "ch" + C.oenv "J2" * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "cca") rfl).trans rfl

theorem oenv_ccb : C.oenv "ccb" = C.oenv "cca" + C.oenv "b" * C.oenv "CD" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "ccb") rfl).trans rfl

theorem oenv_cci : C.oenv "cci" = C.oenv "ccb" + C.κ * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "cci") rfl).trans rfl

theorem oenv_cc0 : C.oenv "cc0" = C.oenv "cci" + C.κ * C.oenv "CD" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "cc0") rfl).trans rfl

theorem oenv_ccm : C.oenv "ccm" = C.oenv "cc0" + C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "ccm") rfl).trans rfl

theorem oenv_Cc : C.oenv "Cc" = C.oenv "ccm" + 1 :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Cc") rfl).trans rfl

theorem oenv_kE : C.oenv "kE" = C.oenv "W" * C.oenv "BC" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "kE") rfl).trans rfl

theorem oenv_kL : C.oenv "kL" = C.oenv "kE" + C.oenv "W" * C.oenv "J2" * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "kL") rfl).trans rfl

theorem oenv_KC : C.oenv "KC" = C.oenv "kL" + C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "KC") rfl).trans rfl

theorem oenv_RB : C.oenv "RB" = C.oenv "N" * C.oenv "K" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "RB") rfl).trans rfl

theorem oenv_Lmpk : C.oenv "Lmpk" = C.oenv "P" * C.oenv "RB" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Lmpk") rfl).trans rfl

theorem oenv_Lct : C.oenv "Lct" = C.oenv "Cc" * C.oenv "RB" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Lct") rfl).trans rfl

theorem oenv_Lsk : C.oenv "Lsk" = C.oenv "Lmpk" + C.oenv "KC" * C.oenv "RB" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Lsk") rfl).trans rfl

theorem oenv_Lans : C.oenv "Lans" = C.oenv "Lsk" + C.oenv "Lct" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "Lans") rfl).trans rfl

theorem oenv_oR0 : C.oenv "oR0" = C.κ * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oR0") rfl).trans rfl

theorem oenv_oIn : C.oenv "oIn" = C.oenv "oR0" + C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oIn") rfl).trans rfl

theorem oenv_oAu : C.oenv "oAu" = C.oenv "oIn" + C.κ * C.oenv "CD" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "oAu") rfl).trans rfl

theorem oenv_nP : C.oenv "nP" = C.oenv "oAu" + C.oenv "b" * C.oenv "CD" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "nP") rfl).trans rfl

theorem oenv_nL : C.oenv "nL" = C.oenv "W" * C.oenv "mb" + C.oenv "W" * C.oenv "J2" * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "nL") rfl).trans rfl

theorem oenv_nLp : C.oenv "nLp" = C.oenv "nL" + C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "nLp") rfl).trans rfl

theorem oenv_nR : C.oenv "nR" = C.oenv "nL" * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "nR") rfl).trans rfl

theorem oenv_nV : C.oenv "nV" = C.oenv "nLp" * C.oenv "C2" :=
  (sizeEnv_of_lookup (envOK_own C) C.κ (x := "nV") rfl).trans rfl

/-! ### In terms of the dimensions -/

theorem oenv_b_eq : C.oenv "b" = C.D.b := by rw [oenv_b, oenv_S]; rfl
theorem oenv_u_eq : C.oenv "u" = unit C.S C.κ := by rw [oenv_u, oenv_b_eq]; rfl
theorem oenv_e_eq : C.oenv "e" = C.D.e := by rw [oenv_e, oenv_b_eq]; rfl
theorem oenv_N_eq : C.oenv "N" = C.D.N := by rw [oenv_N, oenv_e_eq]
theorem oenv_K_eq : C.oenv "K" = C.D.K := by
  rw [oenv_K, oenv_u_eq, oenv_b_eq]; rfl
theorem oenv_mb_eq : C.oenv "mb" = C.D.mb := by
  rw [oenv_mb, oenv_N_eq, oenv_K_eq, oenv_u_eq]; rfl
theorem oenv_W_eq : C.oenv "W" = 2 ^ C.D.b := by rw [oenv_W, oenv_b_eq]
theorem oenv_fl_eq : C.oenv "fl" = floodBits C.S C.κ := by rw [oenv_fl, oenv_u_eq]; rfl

end AdvancedCryptography.ExpLUT.Red.Oracle
