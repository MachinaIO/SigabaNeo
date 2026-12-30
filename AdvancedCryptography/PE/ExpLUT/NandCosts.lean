import PE.ExpLUT.NandCosts.Encryption
import PE.ExpLUT.NandCosts.Parameters
import PE.ExpLUT.NandCosts.Sampling
import PE.ExpLUT.NandCosts.Table
import SigabaNeoStd.Circuit.Asymptotic

/-!
# NAND cost certificate for the submitted ExpLUT network

The proof relates the closed public dimensions to the circuit size environment,
then uses the five schedule identities at every positive index and width.
-/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open Direct.Compiler

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 650000
open Dim

def symbolic : String → Size :=
  dimensions Size.kappa "b" (.var "rotations" + 1) "N" (.var "Kpred" + 1) "Wl"

private def names : List String :=
  ["b", "W", "N", "K", "mb", "fl", "bxB", "C2", "M4", "G4", "AD", "CD", "J2", "BC", "Tn",
   "KC", "Lmpk", "Lmsk", "Lct", "Lsk", "Lx", "Lt", "Ein", "Kin", "Din", "Wl"]

private def publicDims (s k : ℕ) :=
  dimensions k (addr s) (2 ^ addr s) (2 ^ ringExp s k) (modBits s k) (lengthBits s k)

private theorem symbolic_eval (s k : ℕ) (x : String) (hx : x ∈ names) :
    (symbolic x).eval k (coordinates s k) = publicDims s k x := by
  have hp : modBits s k - 1 + 1 = modBits s k := by have := two_le_modBits s k; omega
  have hw : 2 ^ addr s - 1 + 1 = 2 ^ addr s := Nat.sub_add_cancel (Nat.two_pow_pos _)
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hx
  repeat' rcases hx with rfl | hx
  all_goals
    simp only [symbolic, publicDims, dimensions, Size.eval, coordinates, hp, hw]

private theorem input_lengths (s k : ℕ) :
    envG s k "Ein" = publicDims s k "Ein" ∧
    envG s k "Kin" = publicDims s k "Kin" ∧
    envG s k "Din" = publicDims s k "Din" := by
  simp only [env_Ein, env_Kin, env_Din, env_Lg, env_Lx, env_Lt, env_Lsk, env_Lkey,
    env_Lct, env_Lmsk, env_LT, env_Lmpk, env_RB, env_KC, env_kL, env_kE,
    env_Cc, env_ccm, env_cc0, env_cci, env_ccb, env_cca, env_ch, env_Tn, env_P,
    env_od, env_oAaut, env_oAin, env_oA0, env_oa, env_oH, env_BC, env_J2, env_CD, env_AD,
    env_M4, env_C2, env_mb, env_u, envD_W, envD_N, envD_K, envD_b]
  exact ⟨rfl, rfl, rfl⟩

private theorem length_eq (s k : ℕ) : envG s k "Wl" = lengthBits s k := by
  obtain ⟨he, hk, hd⟩ := input_lengths s k
  rw [env_Wl, he, hk, hd]
  rfl

private theorem symbolic_exact (s k : ℕ) (x : String) (hx : x ∈ names) :
    (symbolic x).eval k (coordinates s k) = envG s k x := by
  refine (symbolic_eval s k x hx).trans (Eq.symm ?_)
  obtain ⟨he, hk, hd⟩ := input_lengths s k
  simp only [names, List.mem_cons, List.not_mem_nil, or_false] at hx
  repeat' rcases hx with rfl | hx
  all_goals
    simp only [he, hk, hd, length_eq, env_Lx, env_Lt, env_Lsk, env_Lkey, env_Lct, env_Lmsk,
      env_LT, env_Lmpk, env_RB, env_KC, env_kL, env_kE, env_Cc, env_ccm, env_cc0,
      env_cci, env_ccb, env_cca, env_ch, env_Tn, env_P, env_od, env_oAaut, env_oAin,
      env_oA0, env_oa, env_oH, env_BC, env_J2, env_CD, env_AD, env_G4, env_M4, env_C2,
      env_bxB, env_fl, env_mb, env_u, envD_W, envD_N, envD_K, envD_b]
  all_goals rfl

private theorem eval_setup (k : ℕ) (e : String → Size) (f : WiringEnv) :
    (setupCost Size.kappa e "Kpred").eval k f =
      setupCost k (fun x => (e x).eval k f) (f "Kpred") := rfl

private theorem eval_enc (k : ℕ) (e : String → Size) (f : WiringEnv) :
    (encCost Size.kappa e "Kpred").eval k f =
      encCost k (fun x => (e x).eval k f) (f "Kpred") := rfl

private theorem eval_key (k : ℕ) (e : String → Size) (f : WiringEnv) :
    (keyCost Size.kappa e "Kpred" "layers" "rotations").eval k f =
      keyCost k (fun x => (e x).eval k f) (f "Kpred") (f "layers") (f "rotations") := rfl

private theorem eval_dec (k : ℕ) (e : String → Size) (f : WiringEnv) :
    (decCost Size.kappa e "Kpred" "layers" "rotations").eval k f =
      decCost k (fun x => (e x).eval k f) (f "Kpred") (f "layers") (f "rotations") := rfl

private theorem eval_sim (k : ℕ) (e : String → Size) (f : WiringEnv) :
    (simCost Size.kappa e).eval k f = simCost k (fun x => (e x).eval k f) := rfl

private theorem gateCosts_at (k : ℕ) (e f : WiringEnv)
    (hd : ∀ x ∈ names, (symbolic x).eval k f = e x)
    (hp : f "Kpred" = e "K" - 1) (hw : f "rotations" = e "W" - 1) (hl : f "layers" = k - 1) :
    (setupCost Size.kappa symbolic "Kpred").eval k f = setupCost k e (e "K" - 1) ∧
    (encCost Size.kappa symbolic "Kpred").eval k f = encCost k e (e "K" - 1) ∧
    (keyCost Size.kappa symbolic "Kpred" "layers" "rotations").eval k f =
      keyCost k e (e "K" - 1) (k - 1) (e "W" - 1) ∧
    (decCost Size.kappa symbolic "Kpred" "layers" "rotations").eval k f =
      decCost k e (e "K" - 1) (k - 1) (e "W" - 1) ∧
    (simCost Size.kappa symbolic).eval k f = simCost k e := by
  simp only [eval_setup, eval_enc, eval_key, eval_dec, eval_sim, hp, hw, hl]
  simp (disch := decide) only [setupCost, encCost, keyCost, decCost, stepCost, simCost, hd,
    and_self]

/-- Every certified formula counts the installed NANDs at every positive width and index. -/
theorem gateCosts_for_pos {s k : ℕ} (hs : 0 < s) (hk : 0 < k) :
    (standard (explutCircuit s) k "setup").work =
      (setupCost Size.kappa symbolic "Kpred").eval k (coordinates s k) ∧
    (standard (explutCircuit s) k "enc").work =
      (encCost Size.kappa symbolic "Kpred").eval k (coordinates s k) ∧
    (standard (explutCircuit s) k "keyGen").work =
      (keyCost Size.kappa symbolic "Kpred" "layers" "rotations").eval k (coordinates s k) ∧
    (standard (explutCircuit s) k "dec").work =
      (decCost Size.kappa symbolic "Kpred" "layers" "rotations").eval k (coordinates s k) ∧
    (standard (explutCircuit s) k "Sim").work =
      (simCost Size.kappa symbolic).eval k (coordinates s k) := by
  have hK : coordinates s k "Kpred" = envG s k "K" - 1 := by rw [envD_K]; rfl
  have hW : coordinates s k "rotations" = envG s k "W" - 1 := by rw [envD_W]; rfl
  obtain ⟨hsetup, henc, hkey, hdec, hsim⟩ :=
    gateCosts_at k (envG s k) (coordinates s k) (symbolic_exact s k) hK hW rfl
  exact ⟨(setup_work s k).trans hsetup.symm, (enc_work hs hk).trans henc.symm,
    (key_work hs hk).trans hkey.symm, (dec_work hs hk).trans hdec.symm,
    (sim_work s k).trans hsim.symm⟩

open Filter

theorem setup_exact {s : ℕ} (hs : 0 < s) :
    ∀ᶠ k in atTop, (standard (explutCircuit s) k "setup").work =
      (setupCost Size.kappa symbolic "Kpred").eval k (coordinates s k) :=
  (eventually_gt_atTop 0).mono fun _ hk ↦ (gateCosts_for_pos hs hk).1

theorem enc_exact {s : ℕ} (hs : 0 < s) :
    ∀ᶠ k in atTop, (standard (explutCircuit s) k "enc").work =
      (encCost Size.kappa symbolic "Kpred").eval k (coordinates s k) :=
  (eventually_gt_atTop 0).mono fun _ hk ↦ (gateCosts_for_pos hs hk).2.1

theorem key_exact {s : ℕ} (hs : 0 < s) :
    ∀ᶠ k in atTop, (standard (explutCircuit s) k "keyGen").work =
      (keyCost Size.kappa symbolic "Kpred" "layers" "rotations").eval k (coordinates s k) :=
  (eventually_gt_atTop 0).mono fun _ hk ↦ (gateCosts_for_pos hs hk).2.2.1

theorem dec_exact {s : ℕ} (hs : 0 < s) :
    ∀ᶠ k in atTop, (standard (explutCircuit s) k "dec").work =
      (decCost Size.kappa symbolic "Kpred" "layers" "rotations").eval k (coordinates s k) :=
  (eventually_gt_atTop 0).mono fun _ hk ↦ (gateCosts_for_pos hs hk).2.2.2.1

theorem sim_exact {s : ℕ} (hs : 0 < s) :
    ∀ᶠ k in atTop, (standard (explutCircuit s) k "Sim").work =
      (simCost Size.kappa symbolic).eval k (coordinates s k) :=
  (eventually_gt_atTop 0).mono fun _ hk ↦ (gateCosts_for_pos hs hk).2.2.2.2

end AdvancedCryptography.ExpLUT.Arch.NAND
